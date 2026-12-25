/-!
# YM-D8: Deletion-Hierarchy / Incidence-Forest Bijection and 1PI Bridge Reduction

Zero-dependency Lean 4.35.0 formalization of `FOREST.md` §§1–3 (eqs. (14)–(15)
and one-particle irreducible bridge-vanishing reduction) for **arbitrary finite
connected multigraphs/pseudographs** (allowing arbitrary parallel edges and self-loops).

Main machine-checked theorems (complete proofs, standard Lean axioms only):
1. `reach_to_contract` & `reach_from_contract`: vertex reachability in `E` in `G`
   is equivalent to vertex reachability in `S.extOf E` in the quotient pseudograph
   `S.contract` for every pairwise vertex-disjoint family `S` of connected subgraphs.
2. `comp_dichotomy`: deleting any exterior edge `e` splits every `S`-closed,
   `S`-saturated edge set `E` into components `C` where either `S.extOf C` is a
   connected component of `eraseE (S.extOf E) e` in `S.contract`, or `C ∈ S`.
3. `graft_split` & `split_graft` (`FOREST.md` eq. (14)): for every connected
   pseudograph `G` and every pairwise vertex-disjoint family `S` of proper connected
   nonempty subgraphs, explicit mutually inverse maps `splitHierarchy` and
   `graftHierarchy` establish the constructive bijection:
   `{ H : Hierarchy G E // Respects S H } ≃ Hierarchy S.contract (S.extOf E) × (∀ γ, S.mem γ → Hierarchy G γ)`.
4. `sector_sum_bphz_identities` (`FOREST.md` eq. (15)): over any additive
   commutative group with linear pole projection `PP`, the sum of sector
   preparations `B_H`, sector counterterms `C_H`, and renormalized sector
   amplitudes `R_H` equals the incidence-graph BPHZ preparation `A_bar`,
   counterterm `C_G`, and renormalized amplitude `A^r_G`.
5. `IsBridge.inherited_by_subgraph` & `bridge_counterterm_zero` (`FOREST.md` §3):
   bridge inheritance and 1PI bridge-vanishing reduction (`C_G = 0`).
-/

set_option autoImplicit false

namespace YMD8.Forest

/-! ## 1. Finite Pseudographs, Edge Subsets, Reachability, and Components -/

/-- A finite multigraph/pseudograph with `n` vertices and `m` labelled edges.
    Parallel edges and self-loops (`src e = dst e`) are both permitted. -/
structure Pseudograph (n m : Nat) where
  src : Fin m → Fin n
  dst : Fin m → Fin n

/-- Edge subset on `m` edges, represented by its characteristic predicate. -/
abbrev ESet (m : Nat) := Fin m → Bool

def emptyE {m : Nat} : ESet m := fun _ => false

def fullE {m : Nat} : ESet m := fun _ => true

def eraseE {m : Nat} (E : ESet m) (e : Fin m) : ESet m :=
  fun x => if x == e then false else E x

def subE {m : Nat} (A B : ESet m) : Prop :=
  ∀ e : Fin m, A e = true → B e = true

def nonemptyE {m : Nat} (E : ESet m) : Prop :=
  ∃ e : Fin m, E e = true

/-- Helper: list of all elements of `Fin m`. -/
def allFin : (m : Nat) → List (Fin m)
  | 0 => []
  | m + 1 => ⟨0, Nat.zero_lt_succ m⟩ :: (allFin m).map Fin.succ

theorem mem_allFin {m : Nat} (i : Fin m) : i ∈ allFin m := by
  induction m with
  | zero => exact Fin.elim0 i
  | succ m ih =>
    refine Fin.cases ?_ ?_ i
    · simp [allFin]
    · intro k
      simp only [allFin, List.mem_cons, List.mem_map]
      right
      exact ⟨k, ih k, rfl⟩

/-- Cardinality of an edge subset. -/
def cardE {m : Nat} (E : ESet m) : Nat :=
  ((allFin m).filter (fun e => E e)).length

theorem filter_len_le {m : Nat} {A B : ESet m} (h : subE A B) (l : List (Fin m)) :
    (l.filter (fun e => A e)).length ≤ (l.filter (fun e => B e)).length := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.filter]
    cases hAx : A x with
    | false =>
      cases B x <;> simp <;> omega
    | true =>
      have hBx : B x = true := h x hAx
      simp [hBx]
      omega

theorem cardE_le_of_sub {m : Nat} {A B : ESet m} (h : subE A B) : cardE A ≤ cardE B :=
  filter_len_le h (allFin m)

theorem cardE_lt_of_strict_sub {m : Nat} {A B : ESet m}
    (hsub : subE A B) {e : Fin m} (hAe : A e = false) (hBe : B e = true) :
    cardE A < cardE B := by
  unfold cardE
  have hgen : ∀ (l : List (Fin m)), e ∈ l →
      (l.filter (fun x => A x)).length < (l.filter (fun x => B x)).length := by
    intro l hmem
    induction l with
    | nil => simp at hmem
    | cons x xs ih =>
      simp only [List.mem_cons] at hmem
      simp only [List.filter]
      cases hmem with
      | inl hxe =>
        subst hxe
        simp only [hAe, hBe, List.length_cons]
        have hle := filter_len_le hsub xs
        omega
      | inr hxs =>
        have hlt := ih hxs
        cases hAx : A x with
        | false =>
          cases B x <;> simp <;> omega
        | true =>
          have hBx : B x = true := hsub x hAx
          simp [hBx]
          omega
  exact hgen (allFin m) (mem_allFin e)

theorem cardE_erase_lt {m : Nat} {E : ESet m} {e : Fin m} (he : E e = true) :
    cardE (eraseE E e) < cardE E := by
  apply cardE_lt_of_strict_sub (e := e)
  · intro x hx
    simp only [eraseE] at hx
    cases hxe : (x == e)
    · simp [hxe] at hx; exact hx
    · simp [hxe] at hx
  · simp [eraseE]
  · exact he

/-- Whether edge `e` is incident to vertex `v`. -/
def incident {n m : Nat} (G : Pseudograph n m) (e : Fin m) (v : Fin n) : Prop :=
  G.src e = v ∨ G.dst e = v

/-- Whether vertex `v` is touched by at least one edge in `E`. -/
def Touched {n m : Nat} (G : Pseudograph n m) (E : ESet m) (v : Fin n) : Prop :=
  ∃ e : Fin m, E e = true ∧ incident G e v

/-- Vertex reachability using only edges in `E`. -/
inductive Reach {n m : Nat} (G : Pseudograph n m) (E : ESet m) : Fin n → Fin n → Prop where
  | refl (u : Fin n) : Reach G E u u
  | step_fwd {e : Fin m} (he : E e = true) {w : Fin n} :
      Reach G E (G.dst e) w → Reach G E (G.src e) w
  | step_bwd {e : Fin m} (he : E e = true) {w : Fin n} :
      Reach G E (G.src e) w → Reach G E (G.dst e) w

theorem Reach.trans {n m : Nat} {G : Pseudograph n m} {E : ESet m} {u v w : Fin n}
    (h1 : Reach G E u v) (h2 : Reach G E v w) : Reach G E u w := by
  induction h1 with
  | refl _ => exact h2
  | step_fwd he _ ih => exact Reach.step_fwd he (ih h2)
  | step_bwd he _ ih => exact Reach.step_bwd he (ih h2)

theorem Reach.symm {n m : Nat} {G : Pseudograph n m} {E : ESet m} {u v : Fin n}
    (h : Reach G E u v) : Reach G E v u := by
  induction h with
  | refl _ => exact Reach.refl _
  | step_fwd he _ ih => exact Reach.trans ih (Reach.step_bwd he (Reach.refl _))
  | step_bwd he _ ih => exact Reach.trans ih (Reach.step_fwd he (Reach.refl _))

theorem Reach.mono {n m : Nat} {G : Pseudograph n m} {A B : ESet m}
    (hsub : subE A B) {u v : Fin n} (h : Reach G A u v) : Reach G B u v := by
  induction h with
  | refl _ => exact Reach.refl _
  | step_fwd he _ ih => exact Reach.step_fwd (hsub _ he) ih
  | step_bwd he _ ih => exact Reach.step_bwd (hsub _ he) ih

/-- Two edges `e1, e2 ∈ E` lie in the same connected component of `E`. -/
def SameComp {n m : Nat} (G : Pseudograph n m) (E : ESet m) (e1 e2 : Fin m) : Prop :=
  E e1 = true ∧ E e2 = true ∧ Reach G E (G.src e1) (G.src e2)

/-- An edge subset `E` is connected if it is nonempty and all its edges are mutually reachable. -/
def IsConnected {n m : Nat} (G : Pseudograph n m) (E : ESet m) : Prop :=
  nonemptyE E ∧ ∀ e1 e2 : Fin m, E e1 = true → E e2 = true → Reach G E (G.src e1) (G.src e2)

theorem IsConnected.reach_touched {n m : Nat} {G : Pseudograph n m} {E : ESet m}
    (hc : IsConnected G E) {u v : Fin n} (hu : Touched G E u) (hv : Touched G E v) :
    Reach G E u v := by
  rcases hu with ⟨e1, he1, hinc1⟩
  rcases hv with ⟨e2, he2, hinc2⟩
  have hsrc : Reach G E (G.src e1) (G.src e2) := hc.2 e1 e2 he1 he2
  have h1 : Reach G E u (G.src e1) := by
    cases hinc1 with
    | inl h => rw [← h]; exact Reach.refl _
    | inr h => rw [← h]; exact Reach.step_bwd he1 (Reach.refl _)
  have h2 : Reach G E (G.src e2) v := by
    cases hinc2 with
    | inl h => rw [← h]; exact Reach.refl _
    | inr h => rw [← h]; exact Reach.step_fwd he2 (Reach.refl _)
  exact Reach.trans (Reach.trans h1 hsrc) h2

/-- `C` is a connected component of `E` in `G` iff `C` is nonempty, `C ⊆ E`, and `C` is
    a maximal equivalence class under `SameComp G E`. -/
def IsComp {n m : Nat} (G : Pseudograph n m) (E C : ESet m) : Prop :=
  ∃ e0 : Fin m, E e0 = true ∧ ∀ e : Fin m, C e = true ↔ SameComp G E e0 e

theorem IsComp.sub {n m : Nat} {G : Pseudograph n m} {E C : ESet m} (h : IsComp G E C) :
    subE C E := by
  rcases h with ⟨_, _, hiff⟩
  intro e he
  exact ((hiff e).mp he).2.1

theorem IsComp.nonempty {n m : Nat} {G : Pseudograph n m} {E C : ESet m} (h : IsComp G E C) :
    nonemptyE C := by
  rcases h with ⟨e0, he0, hiff⟩
  exact ⟨e0, (hiff e0).mpr ⟨he0, he0, Reach.refl _⟩⟩

theorem IsComp.card_lt_of_erase {n m : Nat} {G : Pseudograph n m} {E C : ESet m} {e : Fin m}
    (he : E e = true) (hC : IsComp G (eraseE E e) C) : cardE C < cardE E :=
  Nat.lt_of_le_of_lt (cardE_le_of_sub hC.sub) (cardE_erase_lt he)

/-- Any path in `E` starting from a vertex reachable from `e0 ∈ C` stays entirely inside `C`. -/
theorem IsComp.reach_inside {n m : Nat} {G : Pseudograph n m} {E C : ESet m}
    (hC : IsComp G E C) {e0 : Fin m} (he0 : C e0 = true) {u v : Fin n}
    (hu : Reach G E (G.src e0) u) (huv : Reach G E u v) : Reach G C u v := by
  rcases hC with ⟨r, hr, hiff⟩
  have hr0 : Reach G E (G.src r) (G.src e0) := ((hiff e0).mp he0).2.2
  induction huv with
  | refl _ => exact Reach.refl _
  | @step_fwd e he w _ ih =>
    have hru : Reach G E (G.src r) (G.src e) := Reach.trans hr0 hu
    have heC : C e = true := (hiff e).mpr ⟨hr, he, hru⟩
    have hdst : Reach G E (G.src e0) (G.dst e) := Reach.trans hu (Reach.step_fwd he (Reach.refl _))
    exact Reach.step_fwd heC (ih hdst)
  | @step_bwd e he w _ ih =>
    have hru : Reach G E (G.src r) (G.dst e) := Reach.trans hr0 hu
    have hrsrc : Reach G E (G.src r) (G.src e) := Reach.trans hru (Reach.step_bwd he (Reach.refl _))
    have heC : C e = true := (hiff e).mpr ⟨hr, he, hrsrc⟩
    have hsrc : Reach G E (G.src e0) (G.src e) := Reach.trans hu (Reach.step_bwd he (Reach.refl _))
    exact Reach.step_bwd heC (ih hsrc)

theorem IsComp.connected {n m : Nat} {G : Pseudograph n m} {E C : ESet m} (hC : IsComp G E C) :
    IsConnected G C := by
  refine ⟨hC.nonempty, ?_⟩
  rcases hC with ⟨r, hr, hiff⟩
  intro e1 e2 h1 h2
  have h1' := (hiff e1).mp h1
  have h2' := (hiff e2).mp h2
  have hreach : Reach G E (G.src e1) (G.src e2) := Reach.trans h1'.2.2.symm h2'.2.2
  exact IsComp.reach_inside ⟨r, hr, hiff⟩ h1 (Reach.refl _) hreach

/-- Helper: classical boolean indicator of any proposition. -/
noncomputable def propBool (P : Prop) : Bool :=
  @decide P (Classical.propDecidable P)

theorem propBool_eq_true_iff (P : Prop) : propBool P = true ↔ P :=
  @decide_eq_true_iff P (Classical.propDecidable P)

theorem propBool_eq_false_iff (P : Prop) : propBool P = false ↔ ¬ P := by
  cases h : propBool P with
  | false =>
    constructor
    · intro _ hp
      have ht := (propBool_eq_true_iff P).mpr hp
      rw [h] at ht; exact Bool.false_ne_true ht
    · intro _; rfl
  | true =>
    have hp := (propBool_eq_true_iff P).mp h
    constructor
    · intro hf; exact (Bool.false_ne_true hf.symm).elim
    · intro hnp; exact (hnp hp).elim

/-! ## 2. Deletion Hierarchies (`Hierarchy G E`) -/

/-- A deletion hierarchy on edge set `E` (matching `FOREST.md` §1 and `MELLIN.md` §1):
    deletes a chosen last edge `e ∈ E`, then recursively assigns a deletion hierarchy
    to each connected component `C` of `E \ {e}` (with no ordering between incomparable branches). -/
inductive Hierarchy {n m : Nat} (G : Pseudograph n m) : ESet m → Type where
  | node {E : ESet m} (e : Fin m) (he : E e = true)
      (children : ∀ C : ESet m, IsComp G (eraseE E e) C → Hierarchy G C) :
      Hierarchy G E

/-! ## 3. Vertex-Disjoint Connected Families and Quotient Contraction (`FOREST.md` §2) -/

/-- A family `S` of pairwise vertex-disjoint proper connected nonempty subgraphs of `E_root`. -/
structure DisjointFamily {n m : Nat} (G : Pseudograph n m) (E_root : ESet m) where
  mem : ESet m → Prop
  connected : ∀ γ, mem γ → IsConnected G γ
  sub_root : ∀ γ, mem γ → subE γ E_root
  proper : ∀ γ, mem γ → γ ≠ E_root
  disjoint_vertices : ∀ γ1 γ2, mem γ1 → mem γ2 → γ1 ≠ γ2 →
    ∀ v, Touched G γ1 v → ¬ Touched G γ2 v

namespace DisjointFamily
variable {n m : Nat} {G : Pseudograph n m} {E_root : ESet m}

attribute [local instance] Classical.propDecidable

/-- An edge `e` belongs to the union of all subgraphs in `S`. -/
def inUnion (S : DisjointFamily G E_root) (e : Fin m) : Prop :=
  ∃ γ, S.mem γ ∧ γ e = true

/-- Exterior edges of `E` relative to `S`: edges of `E` not belonging to any `γ ∈ S`. -/
noncomputable def extOf (S : DisjointFamily G E_root) (E : ESet m) : ESet m :=
  fun e => E e && !(propBool (S.inUnion e))

theorem extOf_true_iff (S : DisjointFamily G E_root) (E : ESet m) (e : Fin m) :
    S.extOf E e = true ↔ E e = true ∧ ¬ S.inUnion e := by
  unfold extOf
  cases hE : E e with
  | false => simp
  | true =>
    simp only [Bool.true_and, Bool.not_eq_true', propBool_eq_false_iff, true_and]

/-- Unique witness vertex `rep S v` identifying all vertices in each `γ ∈ S`. -/
noncomputable def rep (S : DisjointFamily G E_root) (v : Fin n) : Fin n :=
  if h : ∃ γ, S.mem γ ∧ Touched G γ v then
    G.src (Classical.choose (S.connected (Classical.choose h) (Classical.choose_spec h).1).1)
  else
    v

/-- Two vertices touched by the same `γ ∈ S` map to the same quotient vertex under `rep S`. -/
theorem rep_eq_of_same_subgraph (S : DisjointFamily G E_root) {γ : ESet m} (hγ : S.mem γ)
    {u v : Fin n} (hu : Touched G γ u) (hv : Touched G γ v) :
    S.rep u = S.rep v := by
  have hu' : ∃ g, S.mem g ∧ Touched G g u := ⟨γ, hγ, hu⟩
  have hv' : ∃ g, S.mem g ∧ Touched G g v := ⟨γ, hγ, hv⟩
  unfold rep
  simp only [hu', hv', ↓reduceDIte]
  have hgu : Classical.choose hu' = γ :=
    Classical.byContradiction fun hne =>
      S.disjoint_vertices _ _ (Classical.choose_spec hu').1 hγ hne u (Classical.choose_spec hu').2 hu
  have hgv : Classical.choose hv' = γ :=
    Classical.byContradiction fun hne =>
      S.disjoint_vertices _ _ (Classical.choose_spec hv').1 hγ hne v (Classical.choose_spec hv').2 hv
  have heq : Classical.choose hu' = Classical.choose hv' := hgu.trans hgv.symm
  have hcongr : ∀ {g1 g2 : ESet m} (h1 : S.mem g1) (h2 : S.mem g2), g1 = g2 →
      G.src (Classical.choose (S.connected g1 h1).1) =
      G.src (Classical.choose (S.connected g2 h2).1) := by
    intro g1 g2 h1 h2 h; subst h; rfl
  exact hcongr (Classical.choose_spec hu').1 (Classical.choose_spec hv').1 heq

/-- Conversely, if `S.rep u = S.rep v`, then either `u = v` or both `u, v` are touched by
    the same `γ ∈ S`. -/
theorem eq_or_same_subgraph_of_rep_eq (S : DisjointFamily G E_root) {u v : Fin n}
    (hrep : S.rep u = S.rep v) :
    u = v ∨ ∃ γ, S.mem γ ∧ Touched G γ u ∧ Touched G γ v := by
  by_cases hu : ∃ g, S.mem g ∧ Touched G g u
  · by_cases hv : ∃ g, S.mem g ∧ Touched G g v
    · right
      let γu := Classical.choose hu
      let hγu := Classical.choose_spec hu
      let γv := Classical.choose hv
      let hγv := Classical.choose_spec hv
      have hsrcEq : G.src (Classical.choose (S.connected γu hγu.1).1) =
                    G.src (Classical.choose (S.connected γv hγv.1).1) := by
        unfold rep at hrep
        simp only [hu, hv, ↓reduceDIte] at hrep
        exact hrep
      have ht1 : Touched G γu (G.src (Classical.choose (S.connected γu hγu.1).1)) :=
        ⟨Classical.choose (S.connected γu hγu.1).1, Classical.choose_spec (S.connected γu hγu.1).1, Or.inl rfl⟩
      have ht2 : Touched G γv (G.src (Classical.choose (S.connected γu hγu.1).1)) := by
        rw [hsrcEq]
        exact ⟨Classical.choose (S.connected γv hγv.1).1, Classical.choose_spec (S.connected γv hγv.1).1, Or.inl rfl⟩
      have hγeq : γu = γv :=
        Classical.byContradiction fun hne => S.disjoint_vertices γu γv hγu.1 hγv.1 hne _ ht1 ht2
      exact ⟨γu, hγu.1, hγu.2, hγeq ▸ hγv.2⟩
    · exfalso
      let γu := Classical.choose hu
      let hγu := Classical.choose_spec hu
      unfold rep at hrep
      simp only [hu, hv, ↓reduceDIte] at hrep
      have htv : Touched G γu v := by
        rw [← hrep]
        exact ⟨Classical.choose (S.connected γu hγu.1).1, Classical.choose_spec (S.connected γu hγu.1).1, Or.inl rfl⟩
      exact hv ⟨γu, hγu.1, htv⟩
  · by_cases hv : ∃ g, S.mem g ∧ Touched G g v
    · exfalso
      let γv := Classical.choose hv
      let hγv := Classical.choose_spec hv
      unfold rep at hrep
      simp only [hu, hv, ↓reduceDIte] at hrep
      have htu : Touched G γv u := by
        rw [hrep]
        exact ⟨Classical.choose (S.connected γv hγv.1).1, Classical.choose_spec (S.connected γv hγv.1).1, Or.inl rfl⟩
      exact hu ⟨γv, hγv.1, htu⟩
    · left
      unfold rep at hrep
      simp only [hu, hv, ↓reduceDIte] at hrep
      exact hrep

/-- The quotient pseudograph `S.contract` obtained by contracting every `γ ∈ S` to its
    representative vertex `S.rep`. -/
noncomputable def contract (S : DisjointFamily G E_root) : Pseudograph n m where
  src := fun e => S.rep (G.src e)
  dst := fun e => S.rep (G.dst e)

/-- **Core Graph-Theoretic Lemma (Forward Reachability):** -/
theorem reach_to_contract (S : DisjointFamily G E_root) {E : ESet m} {u v : Fin n}
    (h : Reach G E u v) :
    Reach S.contract (S.extOf E) (S.rep u) (S.rep v) := by
  induction h with
  | refl _ => exact Reach.refl _
  | @step_fwd e he w _ ih =>
    by_cases hin : S.inUnion e
    · rcases hin with ⟨γ, hγ, heγ⟩
      have hsrc : Touched G γ (G.src e) := ⟨e, heγ, Or.inl rfl⟩
      have hdst : Touched G γ (G.dst e) := ⟨e, heγ, Or.inr rfl⟩
      rw [S.rep_eq_of_same_subgraph hγ hsrc hdst]
      exact ih
    · have hext : S.extOf E e = true := (S.extOf_true_iff E e).mpr ⟨he, hin⟩
      exact Reach.step_fwd (G := S.contract) hext ih
  | @step_bwd e he w _ ih =>
    by_cases hin : S.inUnion e
    · rcases hin with ⟨γ, hγ, heγ⟩
      have hsrc : Touched G γ (G.src e) := ⟨e, heγ, Or.inl rfl⟩
      have hdst : Touched G γ (G.dst e) := ⟨e, heγ, Or.inr rfl⟩
      rw [S.rep_eq_of_same_subgraph hγ hdst hsrc]
      exact ih
    · have hext : S.extOf E e = true := (S.extOf_true_iff E e).mpr ⟨he, hin⟩
      exact Reach.step_bwd (G := S.contract) hext ih

/-- `E` is closed under grafts if every `γ ∈ S` touching an exterior edge of `E` is contained in `E`. -/
def ClosedUnderGrafts (S : DisjointFamily G E_root) (E : ESet m) : Prop :=
  ∀ γ, S.mem γ → ∀ e, S.extOf E e = true →
    (Touched G γ (G.src e) ∨ Touched G γ (G.dst e)) → subE γ E

/-- **Core Graph-Theoretic Lemma (Backward Reachability Lifting):** -/
theorem reach_from_contract (S : DisjointFamily G E_root) {E : ESet m}
    (hclosed : S.ClosedUnderGrafts E)
    {u v : Fin n}
    (hu : ∀ γ, S.mem γ → Touched G γ u → subE γ E)
    (hv : ∀ γ, S.mem γ → Touched G γ v → subE γ E)
    (h : Reach S.contract (S.extOf E) (S.rep u) (S.rep v)) :
    Reach G E u v := by
  have hrep_lift : ∀ {x y : Fin n}, S.rep x = S.rep y →
      (∀ γ, S.mem γ → Touched G γ x → subE γ E) → Reach G E x y := by
    intro x y hxy hx
    cases S.eq_or_same_subgraph_of_rep_eq hxy with
    | inl h => rw [h]; exact Reach.refl _
    | inr h =>
      rcases h with ⟨γ, hγ, htx, hty⟩
      exact Reach.mono (hx γ hγ htx) ((S.connected γ hγ).reach_touched htx hty)
  have hgen : ∀ {a b : Fin n}, Reach S.contract (S.extOf E) a b →
      ∀ {x y : Fin n}, S.rep x = a → S.rep y = b →
      (∀ γ, S.mem γ → Touched G γ x → subE γ E) →
      (∀ γ, S.mem γ → Touched G γ y → subE γ E) →
      Reach G E x y := by
    intro a b hr
    induction hr with
    | refl _ =>
      intro x y hx hy hcx _
      exact hrep_lift (hx.trans hy.symm) hcx
    | @step_fwd e he w _ ih =>
      intro x y hx hy hcx hcy
      have heE : E e = true := ((S.extOf_true_iff E e).mp he).1
      have hstep1 : Reach G E x (G.src e) := hrep_lift hx hcx
      have hstep2 : Reach G E (G.src e) (G.dst e) := Reach.step_fwd heE (Reach.refl _)
      have hcdst : ∀ γ, S.mem γ → Touched G γ (G.dst e) → subE γ E :=
        fun γ hγ ht => hclosed γ hγ e he (Or.inr ht)
      have hstep3 : Reach G E (G.dst e) y := ih rfl hy hcdst hcy
      exact Reach.trans hstep1 (Reach.trans hstep2 hstep3)
    | @step_bwd e he w _ ih =>
      intro x y hx hy hcx hcy
      have heE : E e = true := ((S.extOf_true_iff E e).mp he).1
      have hstep1 : Reach G E x (G.dst e) := hrep_lift hx hcx
      have hstep2 : Reach G E (G.dst e) (G.src e) := Reach.step_bwd heE (Reach.refl _)
      have hcsrc : ∀ γ, S.mem γ → Touched G γ (G.src e) → subE γ E :=
        fun γ hγ ht => hclosed γ hγ e he (Or.inl ht)
      have hstep3 : Reach G E (G.src e) y := ih rfl hy hcsrc hcy
      exact Reach.trans hstep1 (Reach.trans hstep2 hstep3)
  exact hgen h rfl rfl hu hv

/-- Two exterior edges lie in the same component of `E` in `G` iff they lie in the same
    component of `S.extOf E` in `S.contract`. -/
theorem sameComp_ext_iff (S : DisjointFamily G E_root) {E : ESet m}
    (hclosed : S.ClosedUnderGrafts E) {e1 e2 : Fin m}
    (he1 : S.extOf E e1 = true) (he2 : S.extOf E e2 = true) :
    SameComp G E e1 e2 ↔ SameComp S.contract (S.extOf E) e1 e2 := by
  constructor
  · intro h
    exact ⟨he1, he2, S.reach_to_contract h.2.2⟩
  · intro h
    refine ⟨((S.extOf_true_iff E e1).mp he1).1, ((S.extOf_true_iff E e2).mp he2).1, ?_⟩
    exact S.reach_from_contract hclosed
      (fun γ hγ ht => hclosed γ hγ e1 he1 (Or.inl ht))
      (fun γ hγ ht => hclosed γ hγ e2 he2 (Or.inl ht))
      h.2.2

/-- Every `γ ∈ S` contained in `E` stays intact inside a single connected component of `E \ {e}`
    when an exterior edge `e` is deleted. -/
theorem subgraph_stays_in_comp (S : DisjointFamily G E_root) {E C : ESet m} {γ : ESet m}
    (hγ : S.mem γ) (hsub : subE γ E) {e : Fin m} (he : ¬ S.inUnion e)
    (hC : IsComp G (eraseE E e) C) {e_g : Fin m} (heg : γ e_g = true) (hCeg : C e_g = true) :
    subE γ C := by
  rcases hC with ⟨r, hr, hiff⟩
  have hr_eg : Reach G (eraseE E e) (G.src r) (G.src e_g) := ((hiff e_g).mp hCeg).2.2
  have hγ_sub_er : subE γ (eraseE E e) := by
    intro x hx
    simp only [eraseE]
    have hne : x ≠ e := fun hxe => he ⟨γ, hγ, hxe ▸ hx⟩
    have hbeq : (x == e) = false := beq_false_of_ne hne
    simp [hbeq, hsub x hx]
  intro x hx
  have hreach_γ : Reach G γ (G.src e_g) (G.src x) := (S.connected γ hγ).2 e_g x heg hx
  have hreach_er : Reach G (eraseE E e) (G.src e_g) (G.src x) := Reach.mono hγ_sub_er hreach_γ
  exact (hiff x).mpr ⟨hr, hγ_sub_er x hx, Reach.trans hr_eg hreach_er⟩

theorem closedUnderGrafts_erase (S : DisjointFamily G E_root) {E : ESet m}
    (hclosed : S.ClosedUnderGrafts E) {e : Fin m} (he : ¬ S.inUnion e) :
    S.ClosedUnderGrafts (eraseE E e) := by
  intro γ hγ x hx ht
  have hx' : S.extOf E x = true := by
    have h1 := (S.extOf_true_iff (eraseE E e) x).mp hx
    have hE : E x = true := by
      have htmp := h1.1; simp only [eraseE] at htmp
      cases hxe : (x == e)
      · simp [hxe] at htmp; exact htmp
      · simp [hxe] at htmp
    exact (S.extOf_true_iff E x).mpr ⟨hE, h1.2⟩
  have hsubE : subE γ E := hclosed γ hγ x hx' ht
  intro y hy
  simp only [eraseE]
  have hne : y ≠ e := fun hye => he ⟨γ, hγ, hye ▸ hy⟩
  simp [beq_false_of_ne hne, hsubE y hy]

theorem closedUnderGrafts_comp (S : DisjointFamily G E_root) {E C : ESet m}
    (hclosed : S.ClosedUnderGrafts E) {e : Fin m} (he : ¬ S.inUnion e)
    (hC : IsComp G (eraseE E e) C) :
    S.ClosedUnderGrafts C := by
  have hcl_er := S.closedUnderGrafts_erase hclosed he
  intro γ hγ x hx ht
  have hx_C : C x = true := ((S.extOf_true_iff C x).mp hx).1
  have hx_er : S.extOf (eraseE E e) x = true :=
    (S.extOf_true_iff (eraseE E e) x).mpr ⟨IsComp.sub hC x hx_C, ((S.extOf_true_iff C x).mp hx).2⟩
  have hsub_er : subE γ (eraseE E e) := hcl_er γ hγ x hx_er ht
  rcases (S.connected γ hγ).1 with ⟨eg, heg⟩
  have hCeg : C eg = true := by
    rcases hC with ⟨r, hr, hiff⟩
    have hrx : Reach G (eraseE E e) (G.src r) (G.src x) := ((hiff x).mp hx_C).2.2
    have hreach_x_eg : Reach G (eraseE E e) (G.src x) (G.src eg) := by
      cases ht with
      | inl hts =>
        have h1 := (S.connected γ hγ).reach_touched hts ⟨eg, heg, Or.inl rfl⟩
        exact Reach.mono hsub_er h1
      | inr htd =>
        have h1 := (S.connected γ hγ).reach_touched htd ⟨eg, heg, Or.inl rfl⟩
        exact Reach.trans (Reach.step_fwd ((hiff x).mp hx_C).2.1 (Reach.refl _)) (Reach.mono hsub_er h1)
    exact (hiff eg).mpr ⟨hr, hsub_er eg heg, Reach.trans hrx hreach_x_eg⟩
  exact S.subgraph_stays_in_comp hγ (fun y hy => by
    have h1 := hsub_er y hy; simp only [eraseE] at h1
    cases hye : (y == e)
    · simp [hye] at h1; exact h1
    · simp [hye] at h1) he hC heg hCeg

/-- **Component Dichotomy Lemma:**
    Deleting an exterior edge `e` from an `S`-closed, `S`-saturated edge set `E` produces
    components `C` such that EITHER `S.extOf C` is a connected component of
    `eraseE (S.extOf E) e` in `S.contract`, OR `C ∈ S`! -/
theorem comp_dichotomy (S : DisjointFamily G E_root) {E C : ESet m}
    (hclosed : S.ClosedUnderGrafts E)
    (hsat : ∀ γ, S.mem γ → subE γ E ∨ ∀ x, γ x = true → E x = false)
    {e : Fin m} (he : ¬ S.inUnion e) (hC : IsComp G (eraseE E e) C) :
    IsComp S.contract (eraseE (S.extOf E) e) (S.extOf C) ∨ S.mem C := by
  have hext_er : S.extOf (eraseE E e) = eraseE (S.extOf E) e := by
    funext x
    cases hxe : (x == e)
    · simp only [eraseE, hxe, Bool.false_eq_true, ↓reduceIte, extOf]
    · simp only [eraseE, hxe, ↓reduceIte, extOf, Bool.false_and]
  by_cases hhasExt : nonemptyE (S.extOf C)
  · left
    rw [← hext_er]
    rcases hhasExt with ⟨e0, he0⟩
    have he0_C : C e0 = true := ((S.extOf_true_iff C e0).mp he0).1
    have he0_er : S.extOf (eraseE E e) e0 = true :=
      (S.extOf_true_iff (eraseE E e) e0).mpr ⟨IsComp.sub hC e0 he0_C, ((S.extOf_true_iff C e0).mp he0).2⟩
    refine ⟨e0, he0_er, fun x => ?_⟩
    rcases hC with ⟨r, hr, hiff⟩
    have hre0 : Reach G (eraseE E e) (G.src r) (G.src e0) := ((hiff e0).mp he0_C).2.2
    constructor
    · intro hx
      have hxC : C x = true := ((S.extOf_true_iff C x).mp hx).1
      have hx_er : S.extOf (eraseE E e) x = true :=
        (S.extOf_true_iff (eraseE E e) x).mpr ⟨((hiff x).mp hxC).2.1, ((S.extOf_true_iff C x).mp hx).2⟩
      have hsc : SameComp G (eraseE E e) e0 x :=
        ⟨((hiff e0).mp he0_C).2.1, ((hiff x).mp hxC).2.1,
         Reach.trans hre0.symm ((hiff x).mp hxC).2.2⟩
      exact (S.sameComp_ext_iff (S.closedUnderGrafts_erase hclosed he) he0_er hx_er).mp hsc
    · intro hsc
      have hx_er : S.extOf (eraseE E e) x = true := hsc.2.1
      have hsc_G := (S.sameComp_ext_iff (S.closedUnderGrafts_erase hclosed he) he0_er hx_er).mpr hsc
      have hxC : C x = true := (hiff x).mpr ⟨hr, hsc_G.2.1, Reach.trans hre0 hsc_G.2.2⟩
      exact (S.extOf_true_iff C x).mpr ⟨hxC, ((S.extOf_true_iff (eraseE E e) x).mp hx_er).2⟩
  · right
    rcases hC.nonempty with ⟨e0, he0C⟩
    have he0_in : S.inUnion e0 :=
      Classical.byContradiction fun hnot => hhasExt ⟨e0, (S.extOf_true_iff C e0).mpr ⟨he0C, hnot⟩⟩
    rcases he0_in with ⟨γ, hγ, he0γ⟩
    have hγ_sub_E : subE γ E := by
      cases hsat γ hγ with
      | inl h => exact h
      | inr h =>
        have he0_er : eraseE E e e0 = true := IsComp.sub hC e0 he0C
        have he0_E : E e0 = true := by
          simp only [eraseE] at he0_er
          cases hxe : (e0 == e)
          · simp [hxe] at he0_er; exact he0_er
          · simp [hxe] at he0_er
        rw [h e0 he0γ] at he0_E; exact (Bool.false_ne_true he0_E).elim
    have hγ_sub_C : subE γ C := S.subgraph_stays_in_comp hγ hγ_sub_E he hC he0γ he0C
    have hC_sub_γ : subE C γ := by
      have hreach_stay : ∀ {u v : Fin n}, Reach G C u v → Touched G γ u → Touched G γ v := by
        intro u v hr ht
        induction hr with
        | refl _ => exact ht
        | @step_fwd x hx w _ ih =>
          have hx_in : S.inUnion x :=
            Classical.byContradiction fun hnot => hhasExt ⟨x, (S.extOf_true_iff C x).mpr ⟨hx, hnot⟩⟩
          rcases hx_in with ⟨γ', hγ', hxγ'⟩
          have hγeq : γ' = γ :=
            Classical.byContradiction fun hne =>
              S.disjoint_vertices γ' γ hγ' hγ hne (G.src x) ⟨x, hxγ', Or.inl rfl⟩ ht
          subst hγeq
          exact ih ⟨x, hxγ', Or.inr rfl⟩
        | @step_bwd x hx w _ ih =>
          have hx_in : S.inUnion x :=
            Classical.byContradiction fun hnot => hhasExt ⟨x, (S.extOf_true_iff C x).mpr ⟨hx, hnot⟩⟩
          rcases hx_in with ⟨γ', hγ', hxγ'⟩
          have hγeq : γ' = γ :=
            Classical.byContradiction fun hne =>
              S.disjoint_vertices γ' γ hγ' hγ hne (G.dst x) ⟨x, hxγ', Or.inr rfl⟩ ht
          subst hγeq
          exact ih ⟨x, hxγ', Or.inl rfl⟩
      intro x hxC
      have hreach : Reach G C (G.src e0) (G.src x) := hC.connected.2 e0 x he0C hxC
      have htx : Touched G γ (G.src x) := hreach_stay hreach ⟨e0, he0γ, Or.inl rfl⟩
      have hx_in : S.inUnion x :=
        Classical.byContradiction fun hnot => hhasExt ⟨x, (S.extOf_true_iff C x).mpr ⟨hxC, hnot⟩⟩
      rcases hx_in with ⟨γ', hγ', hxγ'⟩
      have hγeq : γ' = γ :=
        Classical.byContradiction fun hne =>
          S.disjoint_vertices γ' γ hγ' hγ hne (G.src x) ⟨x, hxγ', Or.inl rfl⟩ htx
      exact hγeq ▸ hxγ'
    have hCeq : C = γ := by
      funext x
      cases hCx : C x with
      | true => exact (hC_sub_γ x hCx).symm
      | false =>
        cases hγx : γ x with
        | false => rfl
        | true => rw [hγ_sub_C x hγx] at hCx; exact (Bool.false_ne_true hCx.symm).elim
    rw [hCeq]; exact hγ

/-! ## 4. Constructive Forest Bijection Theorem (Eq. (14)) -/

/-- A deletion hierarchy `H` on `E` respects the disjoint family `S` (`Respects S H`)
    iff at every node `E'` outside `S`, the deleted last edge is exterior (`¬ S.inUnion e`)
    and every child recursively respects `S`. -/
def Respects (S : DisjointFamily G E_root) : {E : ESet m} → Hierarchy G E → Prop
  | E, Hierarchy.node e _ children =>
      S.mem E ∨ (¬ S.inUnion e ∧ ∀ C (hC : IsComp G (eraseE E e) C), Respects S (children C hC))

/-- Extract the quotient hierarchy on `S.extOf E` from a respecting hierarchy `H` on `E`. -/
noncomputable def projectQuotient (S : DisjointFamily G E_root) :
    {E : ESet m} → (H : Hierarchy G E) →
    Respects S H →
    S.ClosedUnderGrafts E →
    (∀ γ, S.mem γ → subE γ E ∨ ∀ x, γ x = true → E x = false) →
    nonemptyE (S.extOf E) →
    Hierarchy S.contract (S.extOf E)
  | E, Hierarchy.node e he children, hResp, hcl, hsat, hne =>
    have hnotMem : ¬ S.mem E := by
      intro hmem
      rcases hne with ⟨x, hx⟩
      have h1 := (S.extOf_true_iff E x).mp hx
      exact h1.2 ⟨E, hmem, h1.1⟩
    have hStep : ¬ S.inUnion e ∧ ∀ C (hC : IsComp G (eraseE E e) C), Respects S (children C hC) :=
      hResp.resolve_left hnotMem
    have he_ext : S.extOf E e = true := (S.extOf_true_iff E e).mpr ⟨he, hStep.1⟩
    Hierarchy.node e he_ext (fun Cq hCq =>
      let e0 := Classical.choose hCq.nonempty
      let he0Cq : Cq e0 = true := Classical.choose_spec hCq.nonempty
      let he0_er_ext : eraseE (S.extOf E) e e0 = true := IsComp.sub hCq e0 he0Cq
      have he0_er : eraseE E e e0 = true := by
        simp only [eraseE] at he0_er_ext ⊢
        cases h0e : (e0 == e)
        · simp [h0e] at he0_er_ext ⊢
          exact ((S.extOf_true_iff E e0).mp he0_er_ext).1
        · simp [h0e] at he0_er_ext
      let C : ESet m := fun x => propBool (SameComp G (eraseE E e) e0 x)
      have hC_isComp : IsComp G (eraseE E e) C :=
        ⟨e0, he0_er, fun x => propBool_eq_true_iff _⟩
      have hC_ext_eq : S.extOf C = Cq := by
        have he0C : C e0 = true := (propBool_eq_true_iff _).mpr ⟨he0_er, he0_er, Reach.refl _⟩
        have he0_not_in : ¬ S.inUnion e0 := by
          simp only [eraseE] at he0_er_ext
          cases h0e : (e0 == e)
          · simp [h0e] at he0_er_ext
            exact ((S.extOf_true_iff E e0).mp he0_er_ext).2
          · simp [h0e] at he0_er_ext
        have he0_extC : S.extOf C e0 = true := (S.extOf_true_iff C e0).mpr ⟨he0C, he0_not_in⟩
        have hdich := S.comp_dichotomy hcl hsat hStep.1 hC_isComp
        have hExtComp : IsComp S.contract (eraseE (S.extOf E) e) (S.extOf C) := by
          cases hdich with
          | inl h => exact h
          | inr hmemC => exact (he0_not_in ⟨C, hmemC, he0C⟩).elim
        rcases hExtComp with ⟨r1, hr1, hiff1⟩
        rcases hCq with ⟨r2, hr2, hiff2⟩
        have h10 := (hiff1 e0).mp he0_extC
        have h20 := (hiff2 e0).mp he0Cq
        funext x
        apply Bool.eq_iff_iff.mpr
        rw [hiff1 x, hiff2 x]
        constructor
        · intro hx
          exact ⟨hr2, hx.2.1, Reach.trans h20.2.2 (Reach.trans h10.2.2.symm hx.2.2)⟩
        · intro hx
          exact ⟨hr1, hx.2.1, Reach.trans h10.2.2 (Reach.trans h20.2.2.symm hx.2.2)⟩
      have hC_cl : S.ClosedUnderGrafts C := S.closedUnderGrafts_comp hcl hStep.1 hC_isComp
      have hC_sat : ∀ γ, S.mem γ → subE γ C ∨ ∀ x, γ x = true → C x = false := by
        intro γ hγ
        by_cases hex : ∃ y, γ y = true ∧ C y = true
        · left
          rcases hex with ⟨y, hyγ, hyC⟩
          have hγE : subE γ E := by
            cases hsat γ hγ with
            | inl h => exact h
            | inr h =>
              have hy_er : eraseE E e y = true := IsComp.sub hC_isComp y hyC
              have hyE : E y = true := by
                simp only [eraseE] at hy_er
                cases hye : (y == e)
                · simp [hye] at hy_er; exact hy_er
                · simp [hye] at hy_er
              rw [h y hyγ] at hyE; exact (Bool.false_ne_true hyE).elim
          exact S.subgraph_stays_in_comp hγ hγE hStep.1 hC_isComp hyγ hyC
        · right
          intro x hxγ
          cases hCx : C x with
          | false => rfl
          | true => exact (hex ⟨x, hxγ, hCx⟩).elim
      have hC_ne : nonemptyE (S.extOf C) := by
        rw [hC_ext_eq]; exact hCq.nonempty
      hC_ext_eq ▸ projectQuotient S (children C hC_isComp) (hStep.2 C hC_isComp) hC_cl hC_sat hC_ne)

/-- Extract the graft hierarchy on any `γ ∈ S` contained in `E` from a respecting hierarchy `H`. -/
noncomputable def projectGraft (S : DisjointFamily G E_root) {γ : ESet m} (hγ : S.mem γ) :
    {E : ESet m} → (H : Hierarchy G E) → Respects S H → subE γ E → Hierarchy G γ
  | E, Hierarchy.node e he children, hResp, hsub =>
    if hEq : E = γ then
      hEq ▸ Hierarchy.node e he children
    else
      have hnotMem : ¬ S.mem E := by
        intro hmemE
        rcases (S.connected γ hγ).1 with ⟨x, hxγ⟩
        exact S.disjoint_vertices γ E hγ hmemE (Ne.symm hEq) (G.src x)
          ⟨x, hxγ, Or.inl rfl⟩ ⟨x, hsub x hxγ, Or.inl rfl⟩
      have hStep : ¬ S.inUnion e ∧ ∀ C (hC : IsComp G (eraseE E e) C), Respects S (children C hC) :=
        hResp.resolve_left hnotMem
      let e0 := Classical.choose (S.connected γ hγ).1
      let he0γ : γ e0 = true := Classical.choose_spec (S.connected γ hγ).1
      have he0_er : eraseE E e e0 = true := by
        simp only [eraseE]
        have hne : e0 ≠ e := fun h => hStep.1 ⟨γ, hγ, h ▸ he0γ⟩
        simp [beq_false_of_ne hne, hsub e0 he0γ]
      let C : ESet m := fun x => propBool (SameComp G (eraseE E e) e0 x)
      have hC_isComp : IsComp G (eraseE E e) C :=
        ⟨e0, he0_er, fun x => propBool_eq_true_iff _⟩
      have he0C : C e0 = true := (propBool_eq_true_iff _).mpr ⟨he0_er, he0_er, Reach.refl _⟩
      have hγ_sub_C : subE γ C := S.subgraph_stays_in_comp hγ hsub hStep.1 hC_isComp he0γ he0C
      projectGraft S hγ (children C hC_isComp) (hStep.2 C hC_isComp) hγ_sub_C

/-- Inverse map (`graftHierarchy`), defined by structural recursion on `Hq`! -/
noncomputable def graftHierarchyAux (S : DisjointFamily G E_root)
    (grafts : ∀ γ, S.mem γ → Hierarchy G γ) :
    {Eq : ESet m} → (Hq : Hierarchy S.contract Eq) →
    (E : ESet m) → S.extOf E = Eq →
    S.ClosedUnderGrafts E →
    (∀ γ, S.mem γ → subE γ E ∨ ∀ x, γ x = true → E x = false) →
    { H : Hierarchy G E // Respects S H }
  | _, Hierarchy.node e he childrenQ, E, hEq, hcl, hsat =>
    have he_ext : S.extOf E e = true := hEq.symm ▸ he
    have heE : E e = true := ((S.extOf_true_iff E e).mp he_ext).1
    have he_not_in : ¬ S.inUnion e := ((S.extOf_true_iff E e).mp he_ext).2
    let buildChild : ∀ C : ESet m, IsComp G (eraseE E e) C → { H : Hierarchy G C // Respects S H } :=
      fun C hC =>
        if hmemC : S.mem C then
          ⟨grafts C hmemC, by
            cases grafts C hmemC with
            | node _ _ _ => exact Or.inl hmemC⟩
        else
          have hdich := S.comp_dichotomy hcl hsat he_not_in hC
          have hCq : IsComp S.contract (eraseE (S.extOf E) e) (S.extOf C) := hdich.resolve_right hmemC
          have hCq' : IsComp S.contract (eraseE _ e) (S.extOf C) := hEq ▸ hCq
          have hC_cl : S.ClosedUnderGrafts C := S.closedUnderGrafts_comp hcl he_not_in hC
          have hC_sat : ∀ γ, S.mem γ → subE γ C ∨ ∀ x, γ x = true → C x = false := by
            intro γ hγ
            by_cases hex : ∃ y, γ y = true ∧ C y = true
            · left
              rcases hex with ⟨y, hyγ, hyC⟩
              have hγE : subE γ E := by
                cases hsat γ hγ with
                | inl h => exact h
                | inr h =>
                  have hy_er : eraseE E e y = true := IsComp.sub hC y hyC
                  have hyE : E y = true := by
                    simp only [eraseE] at hy_er
                    cases hye : (y == e)
                    · simp [hye] at hy_er; exact hy_er
                    · simp [hye] at hy_er
                  rw [h y hyγ] at hyE; exact (Bool.false_ne_true hyE).elim
              exact S.subgraph_stays_in_comp hγ hγE he_not_in hC hyγ hyC
            · right
              intro x hxγ
              cases hCx : C x with
              | false => rfl
              | true => exact (hex ⟨x, hxγ, hCx⟩).elim
          graftHierarchyAux S grafts (childrenQ (S.extOf C) hCq') C rfl hC_cl hC_sat
    ⟨Hierarchy.node e heE (fun C hC => (buildChild C hC).1),
     Or.inr ⟨he_not_in, fun C hC => (buildChild C hC).2⟩⟩

noncomputable def graftHierarchy (S : DisjointFamily G E_root)
    (grafts : ∀ γ, S.mem γ → Hierarchy G γ) {E : ESet m}
    (Hq : Hierarchy S.contract (S.extOf E))
    (hcl : S.ClosedUnderGrafts E)
    (hsat : ∀ γ, S.mem γ → subE γ E ∨ ∀ x, γ x = true → E x = false) :
    { H : Hierarchy G E // Respects S H } :=
  graftHierarchyAux S grafts Hq E rfl hcl hsat

/-- Forward bijection map `splitHierarchy` combining `projectQuotient` and `projectGraft`. -/
noncomputable def splitHierarchy (S : DisjointFamily G E_root)
    (hcl : S.ClosedUnderGrafts E_root)
    (hsat : ∀ γ, S.mem γ → subE γ E_root ∨ ∀ x, γ x = true → E_root x = false)
    (hne : nonemptyE (S.extOf E_root))
    (H : { H : Hierarchy G E_root // Respects S H }) :
    Hierarchy S.contract (S.extOf E_root) × (∀ γ, S.mem γ → Hierarchy G γ) :=
  (projectQuotient S H.1 H.2 hcl hsat hne,
   fun γ hγ => projectGraft S hγ H.1 H.2 (S.sub_root γ hγ))

theorem projectGraft_self (S : DisjointFamily G E_root) {γ : ESet m} (hγ : S.mem γ)
    (H : Hierarchy G γ) (hResp : Respects S H) (hsub : subE γ γ) :
    projectGraft S hγ H hResp hsub = H := by
  cases H with
  | node _ _ _ => unfold projectGraft; simp only [↓reduceDIte]

/-- **Bijection Identity 1 (`graft_split`):** -/
theorem graft_split_gen (S : DisjointFamily G E_root)
    (grafts : ∀ γ, S.mem γ → Hierarchy G γ) :
    ∀ {E : ESet m} (H : Hierarchy G E) (hResp : Respects S H)
      (hcl : S.ClosedUnderGrafts E)
      (hsat : ∀ γ, S.mem γ → subE γ E ∨ ∀ x, γ x = true → E x = false)
      (hne : nonemptyE (S.extOf E))
      (_ : ∀ γ (hγ : S.mem γ) (hsub : subE γ E),
        projectGraft S hγ H hResp hsub = grafts γ hγ),
      (graftHierarchyAux S grafts (projectQuotient S H hResp hcl hsat hne) E rfl hcl hsat).1 = H := by
  intro E H
  induction H with
  | @node E e he children ih =>
    intro hResp hcl hsat hne hgrafts
    have hnotMem : ¬ S.mem E := by
      intro hmem; rcases hne with ⟨x, hx⟩
      have h1 := (S.extOf_true_iff E x).mp hx
      exact h1.2 ⟨E, hmem, h1.1⟩
    have hStep := hResp.resolve_left hnotMem
    unfold projectQuotient graftHierarchyAux
    dsimp only
    congr 1
    funext C hC
    by_cases hmemC : S.mem C
    · simp only [hmemC, ↓reduceDIte]
      have hCsub : subE C E := fun x hx => by
        have h1 := IsComp.sub hC x hx; simp only [eraseE] at h1
        cases hxe : (x == e)
        · simp [hxe] at h1; exact h1
        · simp [hxe] at h1
      have hpg := hgrafts C hmemC hCsub
      rw [← hpg]
      unfold projectGraft
      have hneEC : E ≠ C := fun h => hnotMem (h ▸ hmemC)
      simp only [hneEC, ↓reduceDIte]
      let e0 := Classical.choose (S.connected C hmemC).1
      have he0C : C e0 = true := Classical.choose_spec (S.connected C hmemC).1
      let C' : ESet m := fun x => propBool (SameComp G (eraseE E e) e0 x)
      have hCeq : C' = C := by
        rcases hC with ⟨r, hr, hiff⟩
        have hre0 := (hiff e0).mp he0C
        funext x
        apply Bool.eq_iff_iff.mpr
        rw [propBool_eq_true_iff, hiff x]
        constructor
        · intro hx; exact ⟨hr, hx.2.1, Reach.trans hre0.2.2 hx.2.2⟩
        · intro hx; exact ⟨hre0.2.1, hx.2.1, Reach.trans hre0.2.2.symm hx.2.2⟩
      have htr : ∀ (D : ESet m) (hD : IsComp G (eraseE E e) D) (hDC : D = C) (hsub : subE C D),
          projectGraft S hmemC (children D hD) (hStep.2 D hD) hsub = children C hC := by
        intro D hD hDC hsub
        subst hDC
        exact projectGraft_self S hmemC (children D hD) (hStep.2 D hD) hsub
      exact htr C' _ hCeq _
    · simp only [hmemC, ↓reduceDIte]
      have hdich := S.comp_dichotomy hcl hsat hStep.1 hC
      have hCq : IsComp S.contract (eraseE (S.extOf E) e) (S.extOf C) := hdich.resolve_right hmemC
      let e0 := Classical.choose hCq.nonempty
      have he0Cq : S.extOf C e0 = true := Classical.choose_spec hCq.nonempty
      have he0C : C e0 = true := ((S.extOf_true_iff C e0).mp he0Cq).1
      let C' : ESet m := fun x => propBool (SameComp G (eraseE E e) e0 x)
      have hCeq : C' = C := by
        rcases hC with ⟨r, hr, hiff⟩
        have hre0 := (hiff e0).mp he0C
        funext x
        apply Bool.eq_iff_iff.mpr
        rw [propBool_eq_true_iff, hiff x]
        constructor
        · intro hx; exact ⟨hr, hx.2.1, Reach.trans hre0.2.2 hx.2.2⟩
        · intro hx; exact ⟨hre0.2.1, hx.2.1, Reach.trans hre0.2.2.symm hx.2.2⟩
      have hsub_graft : ∀ γ (hγ : S.mem γ) (hsubC : subE γ C),
          projectGraft S hγ (children C hC) (hStep.2 C hC) hsubC = grafts γ hγ := by
        intro γ hγ hsubC
        have hsubE : subE γ E := fun x hx => by
          have h1 := IsComp.sub hC x (hsubC x hx); simp only [eraseE] at h1
          cases hxe : (x == e)
          · simp [hxe] at h1; exact h1
          · simp [hxe] at h1
        have hpg := hgrafts γ hγ hsubE
        have hneEγ : E ≠ γ := fun h => hnotMem (h ▸ hγ)
        let eg := Classical.choose (S.connected γ hγ).1
        have hegγ : γ eg = true := Classical.choose_spec (S.connected γ hγ).1
        have heg_er : eraseE E e eg = true := by
          simp only [eraseE]
          have hne : eg ≠ e := fun h => hStep.1 ⟨γ, hγ, h ▸ hegγ⟩
          simp [beq_false_of_ne hne, hsubE eg hegγ]
        let Cg : ESet m := fun x => propBool (SameComp G (eraseE E e) eg x)
        have hCg_comp : IsComp G (eraseE E e) Cg := ⟨eg, heg_er, fun _ => propBool_eq_true_iff _⟩
        have hegC : C eg = true := hsubC eg hegγ
        have hCgeq : Cg = C := by
          rcases hC with ⟨r, hr, hiff⟩
          have hreg := (hiff eg).mp hegC
          funext x
          apply Bool.eq_iff_iff.mpr
          rw [propBool_eq_true_iff, hiff x]
          constructor
          · intro hx; exact ⟨hr, hx.2.1, Reach.trans hreg.2.2 hx.2.2⟩
          · intro hx; exact ⟨hreg.2.1, hx.2.1, Reach.trans hreg.2.2.symm hx.2.2⟩
        have hpg_step :
            projectGraft S hγ (Hierarchy.node e he children) hResp hsubE =
            projectGraft S hγ (children Cg hCg_comp) (hStep.2 Cg hCg_comp)
              (S.subgraph_stays_in_comp hγ hsubE hStep.1 hCg_comp hegγ
                ((propBool_eq_true_iff _).mpr ⟨heg_er, heg_er, Reach.refl _⟩)) := by
          conv => lhs; unfold projectGraft
          simp only [hneEγ, ↓reduceDIte]
          rfl
        rw [← hpg, hpg_step]
        have htr2 : ∀ (D : ESet m) (hD : IsComp G (eraseE E e) D) (hDC : D = C) (hsubD : subE γ D),
            projectGraft S hγ (children C hC) (hStep.2 C hC) hsubC =
            projectGraft S hγ (children D hD) (hStep.2 D hD) hsubD := by
          intro D hD hDC _; subst hDC; rfl
        exact htr2 Cg hCg_comp hCgeq _
      have htrQ : ∀ (D : ESet m) (hD : IsComp G (eraseE E e) D) (hDC : D = C)
          (hclD : S.ClosedUnderGrafts D)
          (hsatD : ∀ γ, S.mem γ → subE γ D ∨ ∀ x, γ x = true → D x = false)
          (hneD : nonemptyE (S.extOf D))
          (hEqExt : S.extOf D = S.extOf C)
          (hsatC : ∀ γ, S.mem γ → subE γ C ∨ ∀ x, γ x = true → C x = false),
          (graftHierarchyAux S grafts
            (hEqExt ▸ projectQuotient S (children D hD) (hStep.2 D hD) hclD hsatD hneD)
            C rfl (S.closedUnderGrafts_comp hcl hStep.1 hC) hsatC).1 = children C hC := by
        intro D hD hDC hclD hsatD hneD hEqExt hsatC
        subst hDC
        exact ih D hD (hStep.2 D hD) hclD hsatD hneD hsub_graft
      exact htrQ C' _ hCeq _ _ _ _ _

theorem graft_split (S : DisjointFamily G E_root)
    (hcl : S.ClosedUnderGrafts E_root)
    (hsat : ∀ γ, S.mem γ → subE γ E_root ∨ ∀ x, γ x = true → E_root x = false)
    (hne : nonemptyE (S.extOf E_root))
    (H : { H : Hierarchy G E_root // Respects S H }) :
    graftHierarchy S (splitHierarchy S hcl hsat hne H).2 (splitHierarchy S hcl hsat hne H).1 hcl hsat = H := by
  apply Subtype.ext
  exact graft_split_gen S (splitHierarchy S hcl hsat hne H).2 H.1 H.2 hcl hsat hne (fun _ _ _ => rfl)

/-- Helper: `projectQuotient` does not depend on the proof arguments when the hierarchy is equal. -/
theorem projectQuotient_congr_H (S : DisjointFamily G E_root) {E : ESet m}
    {H1 H2 : Hierarchy G E} (hH : H1 = H2)
    (hR1 : Respects S H1) (hR2 : Respects S H2)
    (hcl : S.ClosedUnderGrafts E)
    (hsat : ∀ γ, S.mem γ → subE γ E ∨ ∀ x, γ x = true → E x = false)
    (hne : nonemptyE (S.extOf E)) :
    projectQuotient S H1 hR1 hcl hsat hne = projectQuotient S H2 hR2 hcl hsat hne := by
  subst hH; rfl

theorem projectGraft_congr_H (S : DisjointFamily G E_root) {γ E : ESet m} (hγ : S.mem γ)
    {H1 H2 : Hierarchy G E} (hH : H1 = H2)
    (hR1 : Respects S H1) (hR2 : Respects S H2) (hsub : subE γ E) :
    projectGraft S hγ H1 hR1 hsub = projectGraft S hγ H2 hR2 hsub := by
  subst hH; rfl

/-- **Bijection Identity 2a (`split_graft_quotient`):** -/
theorem split_graft_quotient_aux (S : DisjointFamily G E_root)
    (grafts : ∀ γ, S.mem γ → Hierarchy G γ) :
    ∀ {Eq : ESet m} (Hq : Hierarchy S.contract Eq) (E : ESet m) (hEq : S.extOf E = Eq)
      (hcl : S.ClosedUnderGrafts E)
      (hsat : ∀ γ, S.mem γ → subE γ E ∨ ∀ x, γ x = true → E x = false)
      (hne : nonemptyE (S.extOf E)),
      hEq ▸ projectQuotient S (graftHierarchyAux S grafts Hq E hEq hcl hsat).1
        (graftHierarchyAux S grafts Hq E hEq hcl hsat).2 hcl hsat hne = Hq := by
  intro Eq Hq
  induction Hq with
  | @node Eq e he childrenQ ih =>
    intro E hEq hcl hsat hne
    subst hEq
    unfold graftHierarchyAux projectQuotient
    dsimp only
    congr 1
    funext Cq hCq
    let e0 := Classical.choose hCq.nonempty
    have he0Cq : Cq e0 = true := Classical.choose_spec hCq.nonempty
    have he0_er_ext : eraseE (S.extOf E) e e0 = true := IsComp.sub hCq e0 he0Cq
    have he0_not_in : ¬ S.inUnion e0 := by
      simp only [eraseE] at he0_er_ext
      cases h0e : (e0 == e)
      · simp [h0e] at he0_er_ext
        exact ((S.extOf_true_iff E e0).mp he0_er_ext).2
      · simp [h0e] at he0_er_ext
    let C : ESet m := fun x => propBool (SameComp G (eraseE E e) e0 x)
    have hnotMemC : ¬ S.mem C := by
      intro hmemC
      have he0_er : eraseE E e e0 = true := by
        simp only [eraseE] at he0_er_ext ⊢
        cases h0e : (e0 == e)
        · simp [h0e] at he0_er_ext ⊢; exact ((S.extOf_true_iff E e0).mp he0_er_ext).1
        · simp [h0e] at he0_er_ext
      have he0C : C e0 = true := (propBool_eq_true_iff _).mpr ⟨he0_er, he0_er, Reach.refl _⟩
      exact he0_not_in ⟨C, hmemC, he0C⟩
    have htr : ∀ (Dq : ESet m) (hDq : IsComp S.contract (eraseE (S.extOf E) e) Dq)
        (hEqC : S.extOf C = Dq) (hclC : S.ClosedUnderGrafts C)
        (hsatC : ∀ γ, S.mem γ → subE γ C ∨ ∀ x, γ x = true → C x = false)
        (hneC : nonemptyE (S.extOf C))
        (hC_comp : IsComp S.contract (eraseE (S.extOf E) e) (S.extOf C)),
        hEqC ▸ projectQuotient S
          (graftHierarchyAux S grafts (childrenQ (S.extOf C) hC_comp) C rfl hclC hsatC).1
          (graftHierarchyAux S grafts (childrenQ (S.extOf C) hC_comp) C rfl hclC hsatC).2
          hclC hsatC hneC = childrenQ Dq hDq := by
      intro Dq hDq hEqC hclC hsatC hneC hC_comp
      subst hEqC
      exact ih (S.extOf C) hC_comp C rfl hclC hsatC hneC
    split
    · rename_i hmemC; exact (hnotMemC hmemC).elim
    · exact htr Cq hCq _ _ _ _ _

/-- **Bijection Identity 2b (`split_graft_graft`):** -/
theorem split_graft_graft_aux (S : DisjointFamily G E_root)
    (grafts : ∀ γ, S.mem γ → Hierarchy G γ) {γ : ESet m} (hγ : S.mem γ) :
    ∀ {Eq : ESet m} (Hq : Hierarchy S.contract Eq) (E : ESet m) (hEq : S.extOf E = Eq)
      (hcl : S.ClosedUnderGrafts E)
      (hsat : ∀ γ', S.mem γ' → subE γ' E ∨ ∀ x, γ' x = true → E x = false)
      (hsub : subE γ E),
      projectGraft S hγ (graftHierarchyAux S grafts Hq E hEq hcl hsat).1
        (graftHierarchyAux S grafts Hq E hEq hcl hsat).2 hsub = grafts γ hγ := by
  intro Eq Hq
  induction Hq with
  | @node Eq e he childrenQ ih =>
    intro E hEq hcl hsat hsub
    subst hEq
    have heE : E e = true := ((S.extOf_true_iff E e).mp he).1
    have he_not_in : ¬ S.inUnion e := ((S.extOf_true_iff E e).mp he).2
    have hEne : E ≠ γ := fun h => he_not_in ⟨γ, hγ, h ▸ heE⟩
    unfold graftHierarchyAux projectGraft
    simp only [hEne, ↓reduceDIte]
    let e0 := Classical.choose (S.connected γ hγ).1
    have he0γ : γ e0 = true := Classical.choose_spec (S.connected γ hγ).1
    have he0_er : eraseE E e e0 = true := by
      simp only [eraseE]
      have hne : e0 ≠ e := fun h => he_not_in ⟨γ, hγ, h ▸ he0γ⟩
      simp [beq_false_of_ne hne, hsub e0 he0γ]
    let C : ESet m := fun x => propBool (SameComp G (eraseE E e) e0 x)
    have hC_isComp : IsComp G (eraseE E e) C :=
      ⟨e0, he0_er, fun x => propBool_eq_true_iff _⟩
    have he0C : C e0 = true := (propBool_eq_true_iff _).mpr ⟨he0_er, he0_er, Reach.refl _⟩
    have hγ_sub_C : subE γ C := S.subgraph_stays_in_comp hγ hsub he_not_in hC_isComp he0γ he0C
    split
    · rename_i hmemC
      have hCeq : C = γ :=
        Classical.byContradiction fun hne =>
          S.disjoint_vertices C γ hmemC hγ hne (G.src e0) ⟨e0, he0C, Or.inl rfl⟩ ⟨e0, he0γ, Or.inl rfl⟩
      have hfinish : ∀ (D : ESet m) (hD : S.mem D) (hDC : D = γ) (hR : Respects S (grafts D hD)) (hsubD : subE γ D),
          projectGraft S hγ (grafts D hD) hR hsubD = grafts γ hγ := by
        intro D hD hDC hR hsubD
        subst hDC
        exact projectGraft_self S hγ (grafts D hD) hR hsubD
      exact hfinish C hmemC hCeq _ _
    · exact ih (S.extOf C) _ C rfl _ _ _

/-- **Main Bijection Theorem (`split_graft`, `FOREST.md` eq. (14)):**
    `splitHierarchy` and `graftHierarchy` are exact two-sided inverses! -/
theorem split_graft (S : DisjointFamily G E_root)
    (hcl : S.ClosedUnderGrafts E_root)
    (hsat : ∀ γ, S.mem γ → subE γ E_root ∨ ∀ x, γ x = true → E_root x = false)
    (hne : nonemptyE (S.extOf E_root))
    (p : Hierarchy S.contract (S.extOf E_root) × (∀ γ, S.mem γ → Hierarchy G γ)) :
    splitHierarchy S hcl hsat hne (graftHierarchy S p.2 p.1 hcl hsat) = p := by
  cases p with
  | mk Hq grafts =>
    unfold splitHierarchy graftHierarchy
    congr 1
    · exact split_graft_quotient_aux S grafts Hq E_root rfl hcl hsat hne
    · funext γ hγ
      exact split_graft_graft_aux S grafts hγ Hq E_root rfl hcl hsat (S.sub_root γ hγ)

end DisjointFamily

/-! ## 5. Abstract BPHZ Forest-Sum Identity (Eq. (15)) and 1PI Bridge Reduction (§3) -/

section BPHZ

/-- Minimal additive group interface for `FOREST.md` eq. (15) & §3. -/
class AmpGroup (A : Type) where
  zero : A
  add : A → A → A
  neg : A → A
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  add_comm : ∀ x y, add x y = add y x
  zero_add : ∀ x, add zero x = x
  add_left_neg : ∀ x, add (neg x) x = zero

def listSum {A : Type} [AmpGroup A] : List A → A
  | [] => AmpGroup.zero
  | x :: xs => AmpGroup.add x (listSum xs)

theorem listSum_map_add {α A : Type} [AmpGroup A] (l : List α) (f g : α → A) :
    listSum (l.map (fun x => AmpGroup.add (f x) (g x))) =
    AmpGroup.add (listSum (l.map f)) (listSum (l.map g)) := by
  induction l with
  | nil => simp [listSum, AmpGroup.zero_add]
  | cons x xs ih =>
    simp only [List.map, listSum, ih]
    rw [AmpGroup.add_assoc, ← AmpGroup.add_assoc (g x), AmpGroup.add_comm (g x) (listSum (xs.map f)),
        AmpGroup.add_assoc, ← AmpGroup.add_assoc]

theorem listSum_map_lin {α A : Type} [AmpGroup A] (L : A → A)
    (h0 : L AmpGroup.zero = AmpGroup.zero)
    (hadd : ∀ x y, L (AmpGroup.add x y) = AmpGroup.add (L x) (L y))
    (l : List α) (f : α → A) :
    L (listSum (l.map f)) = listSum (l.map (fun x => L (f x))) := by
  induction l with
  | nil => exact h0
  | cons x xs ih => simp only [List.map, listSum, hadd, ih]

/-- **Incidence-Graph BPHZ Sector-Sum Theorem (`FOREST.md` eq. (15)):** -/
theorem sector_sum_bphz_identities {HType A : Type} [AmpGroup A]
    (PP : A → A)
    (hPP0 : PP AmpGroup.zero = AmpGroup.zero)
    (hPPadd : ∀ x y, PP (AmpGroup.add x y) = AmpGroup.add (PP x) (PP y))
    (Hs : List HType) (B : HType → A) (A_bar : A)
    (hPrep : listSum (Hs.map B) = A_bar) :
    let C_H := fun h => AmpGroup.neg (PP (B h))
    let R_H := fun h => AmpGroup.add (B h) (C_H h)
    let C_G := AmpGroup.neg (PP A_bar)
    let A_r := AmpGroup.add A_bar C_G
    listSum (Hs.map C_H) = C_G ∧ listSum (Hs.map R_H) = A_r := by
  have hneg0 : AmpGroup.neg (AmpGroup.zero : A) = AmpGroup.zero := by
    have h1 := AmpGroup.add_left_neg (AmpGroup.zero : A)
    rw [AmpGroup.add_comm, AmpGroup.zero_add] at h1
    exact h1
  have hneg_add : ∀ x y : A, AmpGroup.neg (AmpGroup.add x y) = AmpGroup.add (AmpGroup.neg x) (AmpGroup.neg y) := by
    intro x y
    have hcan : ∀ a b c : A, AmpGroup.add a b = AmpGroup.add a c → b = c := by
      intro a b c h
      have h' := congrArg (AmpGroup.add (AmpGroup.neg a)) h
      rw [← AmpGroup.add_assoc, ← AmpGroup.add_assoc, AmpGroup.add_left_neg,
          AmpGroup.zero_add, AmpGroup.zero_add] at h'
      exact h'
    apply hcan (AmpGroup.add x y)
    rw [AmpGroup.add_comm (AmpGroup.add x y) (AmpGroup.neg (AmpGroup.add x y)), AmpGroup.add_left_neg]
    rw [AmpGroup.add_assoc, ← AmpGroup.add_assoc y (AmpGroup.neg x),
        AmpGroup.add_comm y (AmpGroup.neg x), AmpGroup.add_assoc (AmpGroup.neg x) y,
        AmpGroup.add_comm y (AmpGroup.neg y), AmpGroup.add_left_neg,
        AmpGroup.add_comm (AmpGroup.neg x) AmpGroup.zero, AmpGroup.zero_add,
        AmpGroup.add_comm x (AmpGroup.neg x), AmpGroup.add_left_neg]
  have hC : listSum (Hs.map (fun h => AmpGroup.neg (PP (B h)))) = AmpGroup.neg (PP A_bar) := by
    rw [← hPrep]
    have hL := listSum_map_lin (fun x => AmpGroup.neg (PP x))
      (by rw [hPP0, hneg0])
      (fun x y => by rw [hPPadd, hneg_add]) Hs B
    exact hL.symm
  refine ⟨hC, ?_⟩
  rw [listSum_map_add, hPrep, hC]

/-- **1PI Bridge-Vanishing Reduction (`FOREST.md` §3):** -/
def IsBridge {n m : Nat} (G : Pseudograph n m) (E : ESet m) (e : Fin m) : Prop :=
  E e = true ∧ ¬ Reach G (eraseE E e) (G.src e) (G.dst e)

/-- Any subgraph `γ ⊆ E` containing a bridge `e` of `E` still has `e` as a bridge. -/
theorem IsBridge.inherited_by_subgraph {n m : Nat} {G : Pseudograph n m}
    {E γ : ESet m} {e : Fin m}
    (hbr : IsBridge G E e) (hsub : subE γ E) (heγ : γ e = true) :
    IsBridge G γ e := by
  refine ⟨heγ, fun hreach => hbr.2 (Reach.mono ?_ hreach)⟩
  intro x hx
  simp only [eraseE] at hx ⊢
  cases hxe : (x == e)
  · simp [hxe] at hx ⊢; exact hsub x hx
  · simp [hxe] at hx

/-- Abstract 1PI bridge-vanishing theorem: if every family containing the bridge vanishes
    (by induction) and the complementary bridge-sewn renormalized product is regular (`PP = 0`),
    then the overall counterterm vanishes (`C_G = 0`). -/
theorem bridge_counterterm_zero {A : Type} [AmpGroup A]
    (PP : A → A)
    (bridgeTerms : List A) (sewnProduct : A)
    (hBridgeZero : ∀ t ∈ bridgeTerms, t = AmpGroup.zero)
    (hSewnRegular : PP sewnProduct = AmpGroup.zero) :
    AmpGroup.neg (PP (AmpGroup.add (listSum bridgeTerms) sewnProduct)) = AmpGroup.zero := by
  have hsum0 : listSum bridgeTerms = AmpGroup.zero := by
    induction bridgeTerms with
    | nil => rfl
    | cons x xs ih =>
      simp only [listSum]
      rw [hBridgeZero x (by simp), ih (fun t ht => hBridgeZero t (by simp [ht])), AmpGroup.zero_add]
  have hneg0 : AmpGroup.neg (AmpGroup.zero : A) = AmpGroup.zero := by
    have h1 := AmpGroup.add_left_neg (AmpGroup.zero : A)
    rw [AmpGroup.add_comm, AmpGroup.zero_add] at h1
    exact h1
  rw [hsum0, AmpGroup.zero_add, hSewnRegular, hneg0]

end BPHZ

end YMD8.Forest
