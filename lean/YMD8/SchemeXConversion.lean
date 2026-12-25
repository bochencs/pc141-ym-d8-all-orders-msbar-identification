/-!
# YM-D8: All-Orders Scheme-X Conversion, Cauchy Inversion, and Lift-Change Invariance

This module formalizes the exact all-orders formal power-series scheme conversion
structure matching `YangMills.Matching.Conversion` (`FormalConversion.lean`,
pinned review commit `923ac56b962c3981c9068f0b47ef47eb6ae3e9d7`), over an arbitrary
commutative ring `R` and `R`-modules `V`, `W` (representing the finite-cutoff
composite label sectors `B.sector d` and correlation target space).

Main machine-checked theorems (complete proofs, zero external packages, standard Lean axioms only):
1. `compOp_assoc`, `compOp_id_left`, `compOp_id_right`: monoid laws for formal
   operator-series Cauchy composition.
2. `cauchy_op_inverse_unique`: uniqueness of two-sided Cauchy inverses.
3. `reparamOp_comp`, `reparamOp_inv_left`, `reparamOp_inv_right`: formal
   coupling reparametrization `T(f(u))` respects composition and inverses to all orders.
4. `applyLegs_comp`: functoriality of `n`-ary multilinear leg substitution under
   operator-series composition at every order `k` and arity `n`.
5. `schemeX_correlation_invariant`: exact all-orders invariance of converted
   correlations `C^X_{n,k}` under any formal lift-change automorphism `T(g)` with
   recalibrated frame `Z'(u) = T(f(u))^{-1} Z(u)`.
6. `schemeX_ope_invariant`: exact all-orders invariance of converted finite-cutoff
   OPE coefficients `O^X_{n,h,k}` under `Z'(u) = T(f(u))^{-1} Z(u)` and
   `(Z')^{-1}(u) = Z(u)^{-1} T(f(u))`.
7. `omitted_output_inverse_identity` & `omitted_output_inverse_order2`: sharp
   negative-control theorems proving that omitting the output inverse `Z_h^{-1}`
   multiplies the converted OPE on the left by `T(f)^{-1}` (leaving the exact
   discrepancy `-H (O_0 a)` at order 2 when `T = I + g^2 H + O(g^3)`).
-/

set_option autoImplicit false

namespace YMD8.SchemeX

/-! ## 1. Algebraic Interfaces (Zero External Dependencies) -/

class AddCommGrp (V : Type) where
  zero : V
  add : V → V → V
  neg : V → V
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  add_comm : ∀ x y, add x y = add y x
  zero_add : ∀ x, add zero x = x
  add_left_neg : ∀ x, add (neg x) x = zero

namespace AddCommGrp
variable {V : Type} [AddCommGrp V]

theorem add_zero (x : V) : add x zero = x := by
  rw [add_comm, zero_add]

theorem add_right_neg (x : V) : add x (neg x) = zero := by
  rw [add_comm, add_left_neg]

theorem add_left_cancel {x y z : V} (h : add x y = add x z) : y = z := by
  have h1 := congrArg (add (neg x)) h
  rw [← add_assoc, ← add_assoc, add_left_neg, zero_add, zero_add] at h1
  exact h1

end AddCommGrp

class CRing (R : Type) extends AddCommGrp R where
  one : R
  mul : R → R → R
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  one_mul : ∀ a, mul one a = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)

namespace CRing
variable {R : Type} [CRing R]

theorem mul_one (a : R) : mul a one = a := by
  rw [mul_comm, one_mul]

theorem right_distrib (a b c : R) : mul (AddCommGrp.add a b) c = AddCommGrp.add (mul a c) (mul b c) := by
  rw [mul_comm, left_distrib, mul_comm c a, mul_comm c b]

theorem mul_zero (a : R) : mul a AddCommGrp.zero = AddCommGrp.zero := by
  have h : AddCommGrp.add (mul a AddCommGrp.zero) (mul a AddCommGrp.zero) =
           AddCommGrp.add (mul a AddCommGrp.zero) AddCommGrp.zero := by
    rw [← left_distrib, AddCommGrp.zero_add, AddCommGrp.add_zero]
  exact AddCommGrp.add_left_cancel h

theorem zero_mul (a : R) : mul AddCommGrp.zero a = AddCommGrp.zero := by
  rw [mul_comm, mul_zero]

end CRing

class ModR (R : Type) [CRing R] (V : Type) [AddCommGrp V] where
  smul : R → V → V
  smul_zero : ∀ r, smul r AddCommGrp.zero = AddCommGrp.zero
  zero_smul : ∀ x, smul (AddCommGrp.zero : R) x = AddCommGrp.zero
  one_smul : ∀ x, smul (CRing.one : R) x = x
  smul_add : ∀ r x y, smul r (AddCommGrp.add x y) = AddCommGrp.add (smul r x) (smul r y)
  add_smul : ∀ r s x, smul (AddCommGrp.add r s) x = AddCommGrp.add (smul r x) (smul s x)
  mul_smul : ∀ r s x, smul (CRing.mul r s) x = smul r (smul s x)

/-- Every commutative ring is a module over itself. -/
instance instModRSelf (R : Type) [CRing R] : ModR R R where
  smul := CRing.mul
  smul_zero := CRing.mul_zero
  zero_smul := CRing.zero_mul
  one_smul := CRing.one_mul
  smul_add := CRing.left_distrib
  add_smul := CRing.right_distrib
  mul_smul := CRing.mul_assoc

/-- `R`-linear maps between modules. -/
structure LinMap (R : Type) [CRing R] (V W : Type) [AddCommGrp V] [AddCommGrp W]
    [ModR R V] [ModR R W] where
  toFun : V → W
  map_zero : toFun (AddCommGrp.zero : V) = (AddCommGrp.zero : W)
  map_add : ∀ (x y : V), toFun (AddCommGrp.add x y) = AddCommGrp.add (toFun x) (toFun y)
  map_smul : ∀ (r : R) (x : V), toFun (ModR.smul r x) = ModR.smul r (toFun x)

namespace LinMap
variable {R V W U : Type} [CRing R] [AddCommGrp V] [AddCommGrp W] [AddCommGrp U]
variable [ModR R V] [ModR R W] [ModR R U]

@[ext]
theorem ext {f g : LinMap R V W} (h : ∀ x, f.toFun x = g.toFun x) : f = g := by
  cases f; cases g; simp only [mk.injEq]; funext x; exact h x

def id : LinMap R V V where
  toFun := fun x => x
  map_zero := rfl
  map_add := fun _ _ => rfl
  map_smul := fun _ _ => rfl

def zero : LinMap R V W where
  toFun := fun _ => AddCommGrp.zero
  map_zero := rfl
  map_add := fun _ _ => (AddCommGrp.zero_add AddCommGrp.zero).symm
  map_smul := fun r _ => (ModR.smul_zero (R := R) r).symm

def smul (r : R) (f : LinMap R V W) : LinMap R V W where
  toFun := fun x => ModR.smul r (f.toFun x)
  map_zero := by rw [f.map_zero, ModR.smul_zero]
  map_add := fun x y => by rw [f.map_add, ModR.smul_add]
  map_smul := fun s x => by
    rw [f.map_smul, ← ModR.mul_smul, CRing.mul_comm, ModR.mul_smul]

end LinMap

/-! ## 2. Finite Sums `∑_{i=0}^k f i` and Triangular Reindexing -/

section FinSum
variable {R V W : Type} [CRing R] [AddCommGrp V] [AddCommGrp W] [ModR R V] [ModR R W]

/-- Inclusive sum `f 0 + f 1 + ... + f k` in an additive commutative group. -/
def sumN : Nat → (Nat → V) → V
  | 0, f => f 0
  | k + 1, f => AddCommGrp.add (sumN k f) (f (k + 1))

theorem sumN_congr {k : Nat} {f g : Nat → V} (h : ∀ i, i ≤ k → f i = g i) :
    sumN k f = sumN k g := by
  induction k with
  | zero => exact h 0 (Nat.le_refl 0)
  | succ k ih =>
    simp only [sumN]
    rw [ih (fun i hi => h i (Nat.le_succ_of_le hi)), h (k + 1) (Nat.le_refl _)]

theorem sumN_zero (k : Nat) : sumN k (fun _ => (AddCommGrp.zero : V)) = AddCommGrp.zero := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [sumN, ih, AddCommGrp.zero_add]

theorem sumN_add (k : Nat) (f g : Nat → V) :
    sumN k (fun i => AddCommGrp.add (f i) (g i)) = AddCommGrp.add (sumN k f) (sumN k g) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [sumN, ih]
    rw [AddCommGrp.add_assoc, ← AddCommGrp.add_assoc (sumN k g), AddCommGrp.add_comm (sumN k g),
        AddCommGrp.add_assoc, ← AddCommGrp.add_assoc]

theorem sumN_smul (k : Nat) (r : R) (f : Nat → V) :
    ModR.smul r (sumN k f) = sumN k (fun i => ModR.smul r (f i)) := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [sumN, ModR.smul_add, ih]

theorem sumN_smul_right (k : Nat) (f : Nat → R) (x : V) :
    ModR.smul (sumN k f) x = sumN k (fun i => ModR.smul (f i) x) := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [sumN, ModR.add_smul, ih]

theorem sumN_map (k : Nat) (L : LinMap R V W) (f : Nat → V) :
    L.toFun (sumN k f) = sumN k (fun i => L.toFun (f i)) := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [sumN, L.map_add, ih]

theorem sumN_single_zero (k : Nat) (f : Nat → V) (h : ∀ i, 0 < i → i ≤ k → f i = AddCommGrp.zero) :
    sumN k f = f 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [sumN]
    rw [ih (fun i h0 hi => h i h0 (Nat.le_succ_of_le hi)),
        h (k + 1) (Nat.succ_pos k) (Nat.le_refl _), AddCommGrp.add_zero]

theorem sumN_single_top (k : Nat) (f : Nat → V) (h : ∀ i, i < k → f i = AddCommGrp.zero) :
    sumN k f = f k := by
  cases k with
  | zero => rfl
  | succ k =>
    simp only [sumN]
    have hz : sumN k f = AddCommGrp.zero := by
      rw [sumN_congr (fun i hi => h i (Nat.lt_succ_of_le hi)), sumN_zero]
    rw [hz, AddCommGrp.zero_add]

theorem sumN_succ_shift (k : Nat) (f : Nat → V) :
    sumN (k + 1) f = AddCommGrp.add (f 0) (sumN k (fun i => f (i + 1))) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change AddCommGrp.add (sumN (k + 1) f) (f (k + 2)) =
           AddCommGrp.add (f 0) (AddCommGrp.add (sumN k (fun i => f (i + 1))) (f (k + 2)))
    rw [ih, AddCommGrp.add_assoc]

/-- Reversing the summation order `i ↦ k - i`. -/
theorem sumN_reverse (k : Nat) (f : Nat → V) :
    sumN k (fun i => f (k - i)) = sumN k f := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih =>
    rw [sumN_succ_shift]
    simp only [Nat.sub_zero, Nat.succ_sub_succ]
    rw [ih (fun i => f i), AddCommGrp.add_comm]
    rfl

/-- Triangular reindexing (Fubini for Cauchy convolutions):
`∑_{i=0}^k ∑_{j=0}^{k-i} F i j = ∑_{p=0}^k ∑_{i=0}^p F i (p - i)`. -/
theorem sumN_tri_to_diag (k : Nat) (F : Nat → Nat → V) :
    sumN k (fun i => sumN (k - i) (fun j => F i j)) =
    sumN k (fun p => sumN p (fun i => F i (p - i))) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hsplit :
        sumN (k + 1) (fun i => sumN (k + 1 - i) (fun j => F i j)) =
        AddCommGrp.add (sumN k (fun i => sumN (k - i) (fun j => F i j)))
                       (sumN (k + 1) (fun i => F i (k + 1 - i))) := by
      simp only [sumN]
      have hbody :
          sumN k (fun i => sumN (k + 1 - i) (fun j => F i j)) =
          AddCommGrp.add (sumN k (fun i => sumN (k - i) (fun j => F i j)))
                         (sumN k (fun i => F i (k + 1 - i))) := by
        rw [← sumN_add]
        apply sumN_congr
        intro i hi
        have hsub : k + 1 - i = (k - i) + 1 := by omega
        rw [hsub]
        rfl
      rw [hbody, AddCommGrp.add_assoc, Nat.sub_self]
      rfl
    rw [hsplit, ih]
    rfl

/-- Triangular swap:
`∑_{i=0}^k ∑_{j=0}^{k-i} F i j = ∑_{j=0}^k ∑_{i=0}^{k-j} F i j`. -/
theorem sumN_tri_swap (k : Nat) (F : Nat → Nat → V) :
    sumN k (fun i => sumN (k - i) (fun j => F i j)) =
    sumN k (fun j => sumN (k - j) (fun i => F i j)) := by
  rw [sumN_tri_to_diag, sumN_tri_to_diag]
  apply sumN_congr
  intro p _
  rw [← sumN_reverse p (fun i => F i (p - i))]
  apply sumN_congr
  intro j hj
  have h1 : p - (p - j) = j := by omega
  rw [h1]

/-- Key Cauchy associativity reindexing:
`∑_{i=0}^k ∑_{j=0}^i F j (i - j) (k - i) = ∑_{j=0}^k ∑_{r=0}^{k-j} F j r (k - j - r)`. -/
theorem sumN_cauchy_assoc (k : Nat) (F : Nat → Nat → Nat → V) :
    sumN k (fun i => sumN i (fun j => F j (i - j) (k - i))) =
    sumN k (fun j => sumN (k - j) (fun r => F j r (k - j - r))) := by
  have h1 := sumN_tri_to_diag k (fun j r => F j r (k - (j + r)))
  have hL :
      sumN k (fun j => sumN (k - j) (fun r => F j r (k - (j + r)))) =
      sumN k (fun j => sumN (k - j) (fun r => F j r (k - j - r))) := by
    apply sumN_congr; intro j _
    apply sumN_congr; intro r _
    rw [Nat.sub_add_eq]
  have hR :
      sumN k (fun p => sumN p (fun j => F j (p - j) (k - (j + (p - j))))) =
      sumN k (fun p => sumN p (fun j => F j (p - j) (k - p))) := by
    apply sumN_congr; intro p _
    apply sumN_congr; intro j hj
    have : j + (p - j) = p := by omega
    rw [this]
  rw [hL, hR] at h1
  exact h1.symm

/-- Four-index Cauchy regrouping used in multilinear leg composition. -/
theorem sumN_quad_regroup (k : Nat) (G : Nat → Nat → Nat → Nat → V) :
    sumN k (fun r => sumN r (fun p0 => sumN (k - r) (fun p1 => G p0 (r - p0) p1 (k - r - p1)))) =
    sumN k (fun p => sumN p (fun p0 => sumN (k - p) (fun q0 => G p0 q0 (p - p0) (k - p - q0)))) := by
  have h1 :
      sumN k (fun r => sumN r (fun p0 => sumN (k - r) (fun p1 => G p0 (r - p0) p1 (k - r - p1)))) =
      sumN k (fun p0 => sumN (k - p0) (fun q0 =>
        sumN (k - p0 - q0) (fun p1 => G p0 q0 p1 (k - p0 - q0 - p1)))) :=
    sumN_cauchy_assoc k (fun p0 q0 rem => sumN rem (fun p1 => G p0 q0 p1 (rem - p1)))
  have h2 :
      sumN k (fun p => sumN p (fun p0 => sumN (k - p) (fun q0 => G p0 q0 (p - p0) (k - p - q0)))) =
      sumN k (fun p0 => sumN (k - p0) (fun p1 =>
        sumN (k - p0 - p1) (fun q0 => G p0 q0 p1 (k - p0 - p1 - q0)))) :=
    sumN_cauchy_assoc k (fun p0 p1 rem => sumN rem (fun q0 => G p0 q0 p1 (rem - q0)))
  rw [h1, h2]
  apply sumN_congr; intro p0 _
  rw [sumN_tri_swap (k - p0) (fun q0 p1 => G p0 q0 p1 (k - p0 - q0 - p1))]
  apply sumN_congr; intro p1 _
  apply sumN_congr; intro q0 _
  have : k - p0 - q0 - p1 = k - p0 - p1 - q0 := by omega
  rw [this]

/-- Padding and shifting helpers for sums with vanishing tails/prefixes. -/
theorem sumN_pad_right (n m : Nat) (g : Nat → V)
    (hg : ∀ i, n < i → i ≤ n + m → g i = AddCommGrp.zero) :
    sumN (n + m) g = sumN n g := by
  induction m with
  | zero => rfl
  | succ m ihm =>
    rw [Nat.add_succ]
    simp only [sumN]
    rw [ihm (fun i h1 h2 => hg i h1 (Nat.le_succ_of_le h2)),
        hg (n + m + 1) (by omega) (Nat.le_refl _), AddCommGrp.add_zero]

theorem sumN_shift_left (d n : Nat) (g : Nat → V)
    (hg : ∀ i, i < d → g i = AddCommGrp.zero) :
    sumN (d + n) g = sumN n (fun r => g (d + r)) := by
  induction d generalizing g with
  | zero => simp
  | succ d ihd =>
    rw [Nat.succ_add, sumN_succ_shift, hg 0 (Nat.succ_pos d), AddCommGrp.zero_add]
    rw [ihd (fun i => g (i + 1)) (fun i hi => hg (i + 1) (Nat.succ_lt_succ hi))]
    apply sumN_congr; intro r _
    have : d + r + 1 = d + 1 + r := by omega
    rw [this]

end FinSum

/-! ## 3. Formal Operator Series and Coupling Reparametrization -/

section Series
variable {R V W : Type} [CRing R] [AddCommGrp V] [AddCommGrp W] [ModR R V] [ModR R W]

/-- Formal operator series `A(g) = ∑_{k ≥ 0} g^k A_k`. -/
abbrev OpSeries (R : Type) [CRing R] (V : Type) [AddCommGrp V] [ModR R V] :=
  Nat → LinMap R V V

/-- Identity operator series `I + 0·g + 0·g² + ...`. -/
def idOp : OpSeries R V
  | 0 => LinMap.id
  | _ + 1 => LinMap.zero

/-- Cauchy composition `(A ∘ₛ B)_k = ∑_{i=0}^k A_i ∘ B_{k-i}`. -/
def compOp (A B : OpSeries R V) : OpSeries R V :=
  fun k =>
    { toFun := fun x => sumN k (fun i => (A i).toFun ((B (k - i)).toFun x))
      map_zero := by
        rw [sumN_congr (fun i _ => by rw [(B (k - i)).map_zero, (A i).map_zero]), sumN_zero]
      map_add := fun x y => by
        rw [← sumN_add]
        apply sumN_congr; intro i _
        rw [(B (k - i)).map_add, (A i).map_add]
      map_smul := fun r x => by
        rw [sumN_smul]
        apply sumN_congr; intro i _
        rw [(B (k - i)).map_smul, (A i).map_smul] }

theorem compOp_id_left (A : OpSeries R V) : compOp idOp A = A := by
  funext k; apply LinMap.ext; intro x
  change sumN k (fun i => (idOp i).toFun ((A (k - i)).toFun x)) = (A k).toFun x
  rw [sumN_single_zero]
  · simp [idOp, LinMap.id]
  · intro i h0 _; cases i with
    | zero => omega
    | succ _ => rfl

theorem compOp_id_right (A : OpSeries R V) : compOp A idOp = A := by
  funext k; apply LinMap.ext; intro x
  change sumN k (fun i => (A i).toFun ((idOp (k - i)).toFun x)) = (A k).toFun x
  rw [sumN_single_top]
  · simp [idOp, LinMap.id]
  · intro i hi
    cases hsub : k - i with
    | zero => omega
    | succ _ => exact (A i).map_zero

theorem compOp_assoc (A B C : OpSeries R V) :
    compOp (compOp A B) C = compOp A (compOp B C) := by
  funext k; apply LinMap.ext; intro x
  change sumN k (fun i => sumN i (fun j => (A j).toFun ((B (i - j)).toFun ((C (k - i)).toFun x)))) =
         sumN k (fun j => (A j).toFun (sumN (k - j) (fun r => (B r).toFun ((C (k - j - r)).toFun x))))
  rw [sumN_cauchy_assoc k (fun j r s => (A j).toFun ((B r).toFun ((C s).toFun x)))]
  apply sumN_congr; intro j _
  rw [sumN_map]

/-- Uniqueness of two-sided Cauchy inverses of a formal operator series. -/
theorem cauchy_op_inverse_unique {A B C : OpSeries R V}
    (hL : compOp B A = idOp) (hR : compOp A C = idOp) : B = C := by
  calc B = compOp B idOp := (compOp_id_right B).symm
       _ = compOp B (compOp A C) := by rw [hR]
       _ = compOp (compOp B A) C := (compOp_assoc B A C).symm
       _ = compOp idOp C := by rw [hL]
       _ = C := compOp_id_left C

/-- Coefficient `k` of the `j`-th power of a scalar coupling series `f`,
matching `YangMills.Matching.couplingPower` in `FormalConversion.lean`. -/
def couplingPower (f : Nat → R) : Nat → Nat → R
  | 0, k => if k = 0 then CRing.one else AddCommGrp.zero
  | j + 1, k => sumN k (fun i => CRing.mul (f i) (couplingPower f j (k - i)))

/-- Cauchy product identity for `couplingPower`:
`[u^k](f(u)^{a+b}) = ∑_{i=0}^k [u^i](f(u)^a) · [u^{k-i}](f(u)^b)`. -/
theorem couplingPower_add (f : Nat → R) (a b k : Nat) :
    couplingPower f (a + b) k =
    sumN k (fun i => CRing.mul (couplingPower f a i) (couplingPower f b (k - i))) := by
  induction a generalizing k with
  | zero =>
    rw [Nat.zero_add]
    rw [sumN_single_zero]
    · simp only [couplingPower, ite_true, Nat.sub_zero, CRing.one_mul]
    · intro i h0 _
      have hne : i ≠ 0 := by omega
      simp only [couplingPower, hne, ite_false, CRing.zero_mul]
  | succ a ih =>
    rw [Nat.succ_add]
    simp only [couplingPower]
    have hstep :
        sumN k (fun i => CRing.mul (f i) (couplingPower f (a + b) (k - i))) =
        sumN k (fun i => sumN (k - i) (fun r =>
          CRing.mul (f i) (CRing.mul (couplingPower f a r) (couplingPower f b (k - i - r))))) := by
      apply sumN_congr; intro i _
      rw [ih (k - i)]
      exact sumN_smul (R := R) (k - i) (f i) (fun r => CRing.mul (couplingPower f a r) (couplingPower f b (k - i - r)))
    rw [hstep, ← sumN_cauchy_assoc k (fun i r s =>
      CRing.mul (f i) (CRing.mul (couplingPower f a r) (couplingPower f b s)))]
    apply sumN_congr; intro p _
    rw [CRing.mul_comm (sumN p _) (couplingPower f b (k - p))]
    change sumN p (fun j => CRing.mul (f j) (CRing.mul (couplingPower f a (p - j)) (couplingPower f b (k - p)))) =
           ModR.smul (couplingPower f b (k - p)) (sumN p (fun j => CRing.mul (f j) (couplingPower f a (p - j))))
    rw [sumN_smul (R := R)]
    apply sumN_congr; intro j _
    change CRing.mul (f j) (CRing.mul (couplingPower f a (p - j)) (couplingPower f b (k - p))) =
           CRing.mul (couplingPower f b (k - p)) (CRing.mul (f j) (couplingPower f a (p - j)))
    rw [CRing.mul_comm (couplingPower f b (k - p)), CRing.mul_assoc]

/-- Vanishing of `couplingPower f j k` for `j > k` when `f 0 = 0`. -/
theorem couplingPower_eq_zero_of_lt {f : Nat → R} (hf0 : f 0 = AddCommGrp.zero) :
    ∀ {j k : Nat}, k < j → couplingPower f j k = AddCommGrp.zero := by
  intro j
  induction j with
  | zero => intro k hk; omega
  | succ j ih =>
    intro k hk
    simp only [couplingPower]
    rw [sumN_congr (g := fun _ => (AddCommGrp.zero : R)) (fun i _ => by
      cases i with
      | zero => rw [hf0, CRing.zero_mul]
      | succ i' =>
        have hlt : k - (i' + 1) < j := by omega
        rw [ih hlt, CRing.mul_zero])]
    exact sumN_zero k

/-- Core Cauchy-coupling regrouping identity (used in `reparamOp_comp`,
`reparamMulti_liftInputs`, and `reparamMulti_liftOutput`):
when `f 0 = 0`, for any `H : Nat → Nat → W`,
`∑_{p=0}^k ∑_{a=0}^p ∑_{b=0}^{k-p} (c(a,p) * c(b,k-p)) • H a b
 = ∑_{m=0}^k c(m,k) • ∑_{a=0}^m H a (m - a)`. -/
theorem sumN_coupling_regroup {f : Nat → R} (hf0 : f 0 = AddCommGrp.zero)
    (k : Nat) (H : Nat → Nat → W) :
    sumN k (fun p => sumN p (fun a => sumN (k - p) (fun b =>
      ModR.smul (CRing.mul (couplingPower f a p) (couplingPower f b (k - p))) (H a b)))) =
    sumN k (fun m => ModR.smul (couplingPower f m k) (sumN m (fun a => H a (m - a)))) := by
  have h1 :
      sumN k (fun p => sumN p (fun a => sumN (k - p) (fun b =>
        ModR.smul (CRing.mul (couplingPower f a p) (couplingPower f b (k - p))) (H a b)))) =
      sumN k (fun a => sumN (k - a) (fun b =>
        ModR.smul (couplingPower f (a + b) k) (H a b))) := by
    have hA :
        sumN k (fun p => sumN p (fun a => sumN (k - p) (fun b =>
          ModR.smul (CRing.mul (couplingPower f a p) (couplingPower f b (k - p))) (H a b)))) =
        sumN k (fun p => sumN p (fun a => sumN (k - p) (fun b =>
          ModR.smul (CRing.mul (couplingPower f a (a + (p - a))) (couplingPower f b (k - p))) (H a b)))) := by
      apply sumN_congr; intro p _
      apply sumN_congr; intro a ha
      have : a + (p - a) = p := by omega
      rw [this]
    have hAssoc := sumN_cauchy_assoc k (fun a r rem =>
      sumN rem (fun b =>
        ModR.smul (CRing.mul (couplingPower f a (a + r)) (couplingPower f b rem)) (H a b)))
    rw [hA, hAssoc]
    apply sumN_congr; intro a ha
    have hSwap := sumN_tri_swap (k - a) (fun r b =>
      ModR.smul (CRing.mul (couplingPower f a (a + r)) (couplingPower f b (k - a - r))) (H a b))
    rw [hSwap]
    apply sumN_congr; intro b hb
    rw [couplingPower_add, sumN_smul_right]
    let g : Nat → W := fun p =>
      ModR.smul (CRing.mul (couplingPower f a p) (couplingPower f b (k - p))) (H a b)
    have hk_eq : k = (a + (k - a - b)) + b := by omega
    have hp1 : sumN k g = sumN (a + (k - a - b)) g := by
      have htmp : sumN ((a + (k - a - b)) + b) g = sumN (a + (k - a - b)) g := by
        apply sumN_pad_right
        intro p hp _
        have hlt : k - p < b := by omega
        change ModR.smul (CRing.mul (couplingPower f a p) (couplingPower f b (k - p))) (H a b) = AddCommGrp.zero
        rw [couplingPower_eq_zero_of_lt hf0 hlt, CRing.mul_zero, ModR.zero_smul]
      rw [← hk_eq] at htmp
      exact htmp
    have hp2 : sumN (a + (k - a - b)) g = sumN (k - a - b) (fun r => g (a + r)) := by
      apply sumN_shift_left
      intro p hp
      change ModR.smul (CRing.mul (couplingPower f a p) (couplingPower f b (k - p))) (H a b) = AddCommGrp.zero
      rw [couplingPower_eq_zero_of_lt hf0 hp, CRing.zero_mul, ModR.zero_smul]
    rw [hp1, hp2]
    apply sumN_congr; intro r _
    have hsub : k - (a + r) = k - a - r := Nat.sub_add_eq k a r
    simp only [g, hsub]
  rw [h1, sumN_tri_to_diag]
  apply sumN_congr; intro m _
  rw [sumN_smul]
  apply sumN_congr; intro a ha
  have : a + (m - a) = m := by omega
  rw [this]

/-- Formal reparametrization of an operator series by `g = f(u)`:
`(reparamOp T f)_k = ∑_{j=0}^k couplingPower f j k • T_j`. -/
def reparamOp (T : OpSeries R V) (f : Nat → R) : OpSeries R V :=
  fun k =>
    { toFun := fun x => sumN k (fun j => ModR.smul (couplingPower f j k) ((T j).toFun x))
      map_zero := by
        rw [sumN_congr (fun j _ => by rw [(T j).map_zero, ModR.smul_zero]), sumN_zero]
      map_add := fun x y => by
        rw [← sumN_add]
        apply sumN_congr; intro j _
        rw [(T j).map_add, ModR.smul_add]
      map_smul := fun r x => by
        rw [sumN_smul]
        apply sumN_congr; intro j _
        rw [(T j).map_smul, ← ModR.mul_smul, CRing.mul_comm, ModR.mul_smul] }

theorem reparamOp_id {f : Nat → R} :
    reparamOp (idOp : OpSeries R V) f = idOp := by
  funext k; apply LinMap.ext; intro x
  change sumN k (fun j => ModR.smul (couplingPower f j k) ((idOp j).toFun x)) = (idOp k).toFun x
  rw [sumN_single_zero]
  · cases k with
    | zero => simp [couplingPower, idOp, LinMap.id, ModR.one_smul]
    | succ _ => simp [couplingPower, idOp, LinMap.zero, ModR.zero_smul]
  · intro j h0 _; cases j with
    | zero => omega
    | succ _ => exact ModR.smul_zero _

/-- Composition functoriality: `(A ∘ₛ B)(f(u)) = A(f(u)) ∘ₛ B(f(u))` whenever `f 0 = 0`. -/
theorem reparamOp_comp {f : Nat → R} (hf0 : f 0 = AddCommGrp.zero) (A B : OpSeries R V) :
    reparamOp (compOp A B) f = compOp (reparamOp A f) (reparamOp B f) := by
  funext k; apply LinMap.ext; intro x
  change sumN k (fun m => ModR.smul (couplingPower f m k)
           (sumN m (fun a => (A a).toFun ((B (m - a)).toFun x)))) =
         sumN k (fun p => sumN p (fun a => ModR.smul (couplingPower f a p)
           ((A a).toFun (sumN (k - p) (fun b => ModR.smul (couplingPower f b (k - p)) ((B b).toFun x))))))
  symm
  have hpush :
      sumN k (fun p => sumN p (fun a => ModR.smul (couplingPower f a p)
        ((A a).toFun (sumN (k - p) (fun b => ModR.smul (couplingPower f b (k - p)) ((B b).toFun x)))))) =
      sumN k (fun p => sumN p (fun a => sumN (k - p) (fun b =>
        ModR.smul (CRing.mul (couplingPower f a p) (couplingPower f b (k - p)))
          ((A a).toFun ((B b).toFun x))))) := by
    apply sumN_congr; intro p _
    apply sumN_congr; intro a _
    rw [sumN_map, sumN_smul]
    apply sumN_congr; intro b _
    rw [(A a).map_smul, ← ModR.mul_smul]
  rw [hpush]
  exact sumN_coupling_regroup hf0 k (fun a b => (A a).toFun ((B b).toFun x))

theorem reparamOp_inv_left {f : Nat → R} (hf0 : f 0 = AddCommGrp.zero) {T Tinv : OpSeries R V}
    (hL : compOp Tinv T = idOp) :
    compOp (reparamOp Tinv f) (reparamOp T f) = idOp := by
  rw [← reparamOp_comp hf0, hL, reparamOp_id]

theorem reparamOp_inv_right {f : Nat → R} (hf0 : f 0 = AddCommGrp.zero) {T Tinv : OpSeries R V}
    (hR : compOp T Tinv = idOp) :
    compOp (reparamOp T f) (reparamOp Tinv f) = idOp := by
  rw [← reparamOp_comp hf0, hR, reparamOp_id]

end Series

/-! ## 4. Multilinear `n`-Leg Substitution and All-Orders Scheme-X Invariance -/

section MultiLinear
variable {R V W : Type} [CRing R] [AddCommGrp V] [AddCommGrp W] [ModR R V] [ModR R W]

/-- An `n`-ary `R`-multilinear map `(Fin n → V) → W`. -/
structure MultiLin (R : Type) [CRing R] (V W : Type) [AddCommGrp V] [AddCommGrp W]
    [ModR R V] [ModR R W] (n : Nat) where
  toFun : (Fin n → V) → W
  map_zero_at : ∀ (i : Fin n) (a : Fin n → V),
    a i = AddCommGrp.zero → toFun a = AddCommGrp.zero
  map_add_at : ∀ (i : Fin n) (a : Fin n → V) (x y : V),
    toFun (fun j => if j = i then AddCommGrp.add x y else a j) =
    AddCommGrp.add (toFun (fun j => if j = i then x else a j))
                   (toFun (fun j => if j = i then y else a j))
  map_smul_at : ∀ (i : Fin n) (a : Fin n → V) (r : R) (x : V),
    toFun (fun j => if j = i then ModR.smul r x else a j) =
    ModR.smul r (toFun (fun j => if j = i then x else a j))

@[ext]
theorem MultiLin.ext {n : Nat} {F G : MultiLin R V W n} (h : ∀ a, F.toFun a = G.toFun a) : F = G := by
  cases F; cases G; simp only [MultiLin.mk.injEq]; funext a; exact h a

/-- Prepend a head vector to `Fin n → V`. -/
def consVec {n : Nat} (v : V) (rest : Fin n → V) : Fin (n + 1) → V :=
  fun i => i.cases v rest

/-- Tail of `Fin (n + 1) → V`. -/
def tailVec {n : Nat} (a : Fin (n + 1) → V) : Fin n → V :=
  fun i => a i.succ

/-- Fix the first argument of an `(n + 1)`-ary multilinear map. -/
def fixHead {n : Nat} (F : MultiLin R V W (n + 1)) (v : V) : MultiLin R V W n where
  toFun := fun rest => F.toFun (consVec v rest)
  map_zero_at := fun i rest h => F.map_zero_at i.succ (consVec v rest) h
  map_add_at := fun i rest x y => by
    have h := F.map_add_at i.succ (consVec v rest) x y
    have hne : (0 : Fin (n + 1)) ≠ i.succ := (Fin.succ_ne_zero i).symm
    have eq1 : (fun j : Fin (n + 1) => if j = i.succ then AddCommGrp.add x y else consVec v rest j) =
               consVec v (fun j => if j = i then AddCommGrp.add x y else rest j) := by
      funext j; refine Fin.cases ?_ ?_ j
      · simp [consVec, hne]
      · intro k; simp [consVec, Fin.succ_inj]
    have eq2 : (fun j : Fin (n + 1) => if j = i.succ then x else consVec v rest j) =
               consVec v (fun j => if j = i then x else rest j) := by
      funext j; refine Fin.cases ?_ ?_ j
      · simp [consVec, hne]
      · intro k; simp [consVec, Fin.succ_inj]
    have eq3 : (fun j : Fin (n + 1) => if j = i.succ then y else consVec v rest j) =
               consVec v (fun j => if j = i then y else rest j) := by
      funext j; refine Fin.cases ?_ ?_ j
      · simp [consVec, hne]
      · intro k; simp [consVec, Fin.succ_inj]
    rw [← eq1, ← eq2, ← eq3]; exact h
  map_smul_at := fun i rest r x => by
    have h := F.map_smul_at i.succ (consVec v rest) r x
    have hne : (0 : Fin (n + 1)) ≠ i.succ := (Fin.succ_ne_zero i).symm
    have eq1 : (fun j : Fin (n + 1) => if j = i.succ then ModR.smul r x else consVec v rest j) =
               consVec v (fun j => if j = i then ModR.smul r x else rest j) := by
      funext j; refine Fin.cases ?_ ?_ j
      · simp [consVec, hne]
      · intro k; simp [consVec, Fin.succ_inj]
    have eq2 : (fun j : Fin (n + 1) => if j = i.succ then x else consVec v rest j) =
               consVec v (fun j => if j = i then x else rest j) := by
      funext j; refine Fin.cases ?_ ?_ j
      · simp [consVec, hne]
      · intro k; simp [consVec, Fin.succ_inj]
    rw [← eq1, ← eq2]; exact h

/-- Linearity in the head argument of `F`. -/
def headLin {n : Nat} (F : MultiLin R V W (n + 1)) (rest : Fin n → V) : LinMap R V W where
  toFun := fun v => F.toFun (consVec v rest)
  map_zero := F.map_zero_at 0 (consVec AddCommGrp.zero rest) rfl
  map_add := fun x y => by
    have h := F.map_add_at 0 (consVec x rest) x y
    have e1 : (fun j : Fin (n + 1) => if j = 0 then AddCommGrp.add x y else consVec x rest j) =
              consVec (AddCommGrp.add x y) rest := by
      funext j; refine Fin.cases ?_ ?_ j
      · simp [consVec]
      · intro k; simp [consVec, Fin.succ_ne_zero]
    have e2 : (fun j : Fin (n + 1) => if j = 0 then x else consVec x rest j) =
              consVec x rest := by
      funext j; refine Fin.cases ?_ ?_ j
      · simp [consVec]
      · intro k; simp [consVec, Fin.succ_ne_zero]
    have e3 : (fun j : Fin (n + 1) => if j = 0 then y else consVec x rest j) =
              consVec y rest := by
      funext j; refine Fin.cases ?_ ?_ j
      · simp [consVec]
      · intro k; simp [consVec, Fin.succ_ne_zero]
    rw [e1, e2, e3] at h; exact h
  map_smul := fun r x => by
    have h := F.map_smul_at 0 (consVec x rest) r x
    have e1 : (fun j : Fin (n + 1) => if j = 0 then ModR.smul r x else consVec x rest j) =
              consVec (ModR.smul r x) rest := by
      funext j; refine Fin.cases ?_ ?_ j
      · simp [consVec]
      · intro k; simp [consVec, Fin.succ_ne_zero]
    have e2 : (fun j : Fin (n + 1) => if j = 0 then x else consVec x rest j) =
              consVec x rest := by
      funext j; refine Fin.cases ?_ ?_ j
      · simp [consVec]
      · intro k; simp [consVec, Fin.succ_ne_zero]
    rw [e1, e2] at h; exact h

/-- Post-compose a multilinear map with a linear map. -/
def postComp {U : Type} [AddCommGrp U] [ModR R U] {n : Nat} (L : LinMap R W U)
    (F : MultiLin R V W n) : MultiLin R V U n where
  toFun := fun a => L.toFun (F.toFun a)
  map_zero_at := fun i a h => by rw [F.map_zero_at i a h, L.map_zero]
  map_add_at := fun i a x y => by rw [F.map_add_at i a x y, L.map_add]
  map_smul_at := fun i a r x => by rw [F.map_smul_at i a r x, L.map_smul]

/-- Pointwise sum of two multilinear maps. -/
def addMulti {n : Nat} (F G : MultiLin R V W n) : MultiLin R V W n where
  toFun := fun a => AddCommGrp.add (F.toFun a) (G.toFun a)
  map_zero_at := fun i a h => by rw [F.map_zero_at i a h, G.map_zero_at i a h, AddCommGrp.zero_add]
  map_add_at := fun i a x y => by
    rw [F.map_add_at i a x y, G.map_add_at i a x y]
    have h4 : ∀ u v p q : W,
        AddCommGrp.add (AddCommGrp.add u v) (AddCommGrp.add p q) =
        AddCommGrp.add (AddCommGrp.add u p) (AddCommGrp.add v q) := by
      intro u v p q
      rw [AddCommGrp.add_assoc, ← AddCommGrp.add_assoc v p q, AddCommGrp.add_comm v p,
          AddCommGrp.add_assoc p v q, ← AddCommGrp.add_assoc]
    exact h4 _ _ _ _
  map_smul_at := fun i a r x => by rw [F.map_smul_at, G.map_smul_at, ModR.smul_add]

/-- Finite sum of multilinear maps. -/
def sumMulti {n : Nat} (m : Nat) (H : Nat → MultiLin R V W n) : MultiLin R V W n where
  toFun := fun a => sumN m (fun i => (H i).toFun a)
  map_zero_at := fun l a ha => by
    rw [sumN_congr (fun i _ => (H i).map_zero_at l a ha), sumN_zero]
  map_add_at := fun l a x y => by
    rw [← sumN_add]; apply sumN_congr; intro i _; exact (H i).map_add_at l a x y
  map_smul_at := fun l a r x => by
    rw [sumN_smul]; apply sumN_congr; intro i _; exact (H i).map_smul_at l a r x

/-- Apply an operator series `Z` to all `n` legs of a multilinear map `F`,
collecting total degree `k = ν_0 + ... + ν_{n-1}`. -/
def applyLegs : (n : Nat) → OpSeries R V → Nat → MultiLin R V W n → (Fin n → V) → W
  | 0, _, k, F, a => if k = 0 then F.toFun a else AddCommGrp.zero
  | n + 1, Z, k, F, a =>
      sumN k (fun i => applyLegs n Z (k - i) (fixHead F ((Z i).toFun (a 0))) (tailVec a))

theorem applyLegs_postComp {U : Type} [AddCommGrp U] [ModR R U] (n : Nat) (Z : OpSeries R V)
    (k : Nat) (L : LinMap R W U) (F : MultiLin R V W n) (a : Fin n → V) :
    L.toFun (applyLegs n Z k F a) = applyLegs n Z k (postComp L F) a := by
  induction n generalizing k with
  | zero =>
    simp only [applyLegs]
    split
    · rfl
    · exact L.map_zero
  | succ n ih =>
    simp only [applyLegs]
    rw [sumN_map]
    apply sumN_congr; intro i _
    exact ih (k - i) (fixHead F ((Z i).toFun (a 0))) (tailVec a)

theorem applyLegs_smul (n : Nat) (Z : OpSeries R V) (k : Nat)
    (r : R) (F : MultiLin R V W n) (a : Fin n → V) :
    ModR.smul r (applyLegs n Z k F a) =
    applyLegs n Z k (postComp (LinMap.smul r LinMap.id) F) a :=
  applyLegs_postComp n Z k (LinMap.smul r LinMap.id) F a

theorem applyLegs_addMulti (n : Nat) (Z : OpSeries R V) (k : Nat)
    (F G : MultiLin R V W n) (a : Fin n → V) :
    applyLegs n Z k (addMulti F G) a =
    AddCommGrp.add (applyLegs n Z k F a) (applyLegs n Z k G a) := by
  induction n generalizing k with
  | zero =>
    simp only [applyLegs, addMulti]
    split
    · rfl
    · exact (AddCommGrp.zero_add AddCommGrp.zero).symm
  | succ n ih =>
    simp only [applyLegs]
    rw [← sumN_add]
    apply sumN_congr; intro i _
    exact ih (k - i) (fixHead F ((Z i).toFun (a 0))) (fixHead G ((Z i).toFun (a 0))) (tailVec a)

theorem applyLegs_sumMulti (n : Nat) (Z : OpSeries R V) (k m : Nat)
    (H : Nat → MultiLin R V W n) (a : Fin n → V) :
    applyLegs n Z k (sumMulti m H) a = sumN m (fun i => applyLegs n Z k (H i) a) := by
  induction m with
  | zero => rfl
  | succ m ihm =>
    have hEq : sumMulti (m + 1) H = addMulti (sumMulti m H) (H (m + 1)) := rfl
    rw [hEq, applyLegs_addMulti, ihm]
    rfl

/-- `applyLegs` itself is multilinear in `a`. -/
def applyLegsMulti (n : Nat) (Z : OpSeries R V) (k : Nat) (F : MultiLin R V W n) :
    MultiLin R V W n where
  toFun := fun a => applyLegs n Z k F a
  map_zero_at := by
    induction n generalizing k with
    | zero => intro i; exact Fin.elim0 i
    | succ n ih =>
      intro i a hi
      simp only [applyLegs]
      refine Fin.cases ?_ ?_ i hi
      · intro h0
        have hz : ∀ j, applyLegs n Z (k - j) (fixHead F ((Z j).toFun (a 0))) (tailVec a) = AddCommGrp.zero := by
          intro j
          rw [h0, (Z j).map_zero]
          have hfix0 : ∀ (m : Nat) (r : Nat) (G : MultiLin R V W m) (b : Fin m → V),
              (∀ c, G.toFun c = AddCommGrp.zero) → applyLegs m Z r G b = AddCommGrp.zero := by
            intro m
            induction m with
            | zero =>
              intro r G b hG; simp only [applyLegs]; split
              · exact hG b
              · rfl
            | succ m ihm =>
              intro r G b hG; simp only [applyLegs]
              rw [sumN_congr (fun s _ => ihm (r - s) (fixHead G _) (tailVec b) (fun c => hG _)), sumN_zero]
          exact hfix0 n (k - j) _ (tailVec a) (fun c => F.map_zero_at 0 (consVec AddCommGrp.zero c) rfl)
        rw [sumN_congr (fun j _ => hz j), sumN_zero]
      · intro i' hi'
        rw [sumN_congr (fun j _ => ih (k - j) (fixHead F ((Z j).toFun (a 0))) i' (tailVec a) hi'), sumN_zero]
  map_add_at := by
    induction n generalizing k with
    | zero => intro i; exact Fin.elim0 i
    | succ n ih =>
      intro i a x y
      refine Fin.cases ?_ ?_ i
      · simp only [applyLegs]
        rw [← sumN_add]
        apply sumN_congr; intro j _
        have htail1 : tailVec (fun l => if l = (0 : Fin (n + 1)) then AddCommGrp.add x y else a l) = tailVec a := by
          funext l; simp [tailVec, Fin.succ_ne_zero]
        have htail2 : tailVec (fun l => if l = (0 : Fin (n + 1)) then x else a l) = tailVec a := by
          funext l; simp [tailVec, Fin.succ_ne_zero]
        have htail3 : tailVec (fun l => if l = (0 : Fin (n + 1)) then y else a l) = tailVec a := by
          funext l; simp [tailVec, Fin.succ_ne_zero]
        simp only [ite_true, htail1, htail2, htail3, (Z j).map_add]
        have hfix : fixHead F (AddCommGrp.add ((Z j).toFun x) ((Z j).toFun y)) =
                    addMulti (fixHead F ((Z j).toFun x)) (fixHead F ((Z j).toFun y)) := by
          have hfun : (fixHead F (AddCommGrp.add ((Z j).toFun x) ((Z j).toFun y))).toFun =
                      (addMulti (fixHead F ((Z j).toFun x)) (fixHead F ((Z j).toFun y))).toFun := by
            funext rest; exact (headLin F rest).map_add ((Z j).toFun x) ((Z j).toFun y)
          cases h1 : fixHead F (AddCommGrp.add ((Z j).toFun x) ((Z j).toFun y))
          cases h2 : addMulti (fixHead F ((Z j).toFun x)) (fixHead F ((Z j).toFun y))
          rw [h1, h2] at hfun; simp only [MultiLin.mk.injEq]; exact hfun
        rw [hfix, applyLegs_addMulti]
      · intro i'
        simp only [applyLegs]
        rw [← sumN_add]
        apply sumN_congr; intro j _
        have h0 : (0 : Fin (n + 1)) ≠ i'.succ := (Fin.succ_ne_zero i').symm
        simp only [h0, ite_false]
        have htail1 : tailVec (fun l => if l = i'.succ then AddCommGrp.add x y else a l) =
                      (fun l => if l = i' then AddCommGrp.add x y else tailVec a l) := by
          funext l; simp [tailVec, Fin.succ_inj]
        have htail2 : tailVec (fun l => if l = i'.succ then x else a l) =
                      (fun l => if l = i' then x else tailVec a l) := by
          funext l; simp [tailVec, Fin.succ_inj]
        have htail3 : tailVec (fun l => if l = i'.succ then y else a l) =
                      (fun l => if l = i' then y else tailVec a l) := by
          funext l; simp [tailVec, Fin.succ_inj]
        rw [htail1, htail2, htail3]
        exact ih (k - j) (fixHead F ((Z j).toFun (a 0))) i' (tailVec a) x y
  map_smul_at := by
    induction n generalizing k with
    | zero => intro i; exact Fin.elim0 i
    | succ n ih =>
      intro i a r x
      refine Fin.cases ?_ ?_ i
      · simp only [applyLegs]
        rw [sumN_smul]
        apply sumN_congr; intro j _
        have htail1 : tailVec (fun l => if l = (0 : Fin (n + 1)) then ModR.smul r x else a l) = tailVec a := by
          funext l; simp [tailVec, Fin.succ_ne_zero]
        have htail2 : tailVec (fun l => if l = (0 : Fin (n + 1)) then x else a l) = tailVec a := by
          funext l; simp [tailVec, Fin.succ_ne_zero]
        simp only [ite_true, htail1, htail2, (Z j).map_smul]
        have hfix : fixHead F (ModR.smul r ((Z j).toFun x)) =
                    postComp (LinMap.smul r LinMap.id) (fixHead F ((Z j).toFun x)) := by
          have hfun : (fixHead F (ModR.smul r ((Z j).toFun x))).toFun =
                      (postComp (LinMap.smul r LinMap.id) (fixHead F ((Z j).toFun x))).toFun := by
            funext rest; exact (headLin F rest).map_smul r ((Z j).toFun x)
          cases h1 : fixHead F (ModR.smul r ((Z j).toFun x))
          cases h2 : postComp (LinMap.smul r LinMap.id) (fixHead F ((Z j).toFun x))
          rw [h1, h2] at hfun; simp only [MultiLin.mk.injEq]; exact hfun
        rw [hfix, ← applyLegs_smul]
      · intro i'
        simp only [applyLegs]
        rw [sumN_smul]
        apply sumN_congr; intro j _
        have h0 : (0 : Fin (n + 1)) ≠ i'.succ := (Fin.succ_ne_zero i').symm
        simp only [h0, ite_false]
        have htail1 : tailVec (fun l => if l = i'.succ then ModR.smul r x else a l) =
                      (fun l => if l = i' then ModR.smul r x else tailVec a l) := by
          funext l; simp [tailVec, Fin.succ_inj]
        have htail2 : tailVec (fun l => if l = i'.succ then x else a l) =
                      (fun l => if l = i' then x else tailVec a l) := by
          funext l; simp [tailVec, Fin.succ_inj]
        rw [htail1, htail2]
        exact ih (k - j) (fixHead F ((Z j).toFun (a 0))) i' (tailVec a) r x

theorem applyLegs_id (n : Nat) (k : Nat) (F : MultiLin R V W n) (a : Fin n → V) :
    applyLegs n idOp k F a = if k = 0 then F.toFun a else AddCommGrp.zero := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    simp only [applyLegs]
    have hcons : consVec (a 0) (tailVec a) = a := by
      funext i; refine Fin.cases ?_ ?_ i
      · rfl
      · intro _; rfl
    rw [sumN_single_zero]
    · simp only [idOp, LinMap.id, Nat.sub_zero]
      rw [ih k (fixHead F (a 0)) (tailVec a)]
      split
      · simp [fixHead, hcons]
      · rfl
    · intro i h0 _
      cases i with
      | zero => omega
      | succ _ =>
        change applyLegs n idOp (k - _) (fixHead F AddCommGrp.zero) (tailVec a) = AddCommGrp.zero
        rw [ih]
        split
        · exact F.map_zero_at 0 (consVec AddCommGrp.zero (tailVec a)) rfl
        · rfl

theorem applyLegs_fixHead_sumN (n : Nat) (Z : OpSeries R V) (k m : Nat)
    (F : MultiLin R V W (n + 1)) (g : Nat → V) (rest : Fin n → V) :
    applyLegs n Z k (fixHead F (sumN m g)) rest =
    sumN m (fun i => applyLegs n Z k (fixHead F (g i)) rest) := by
  induction m with
  | zero => rfl
  | succ m ihm =>
    simp only [sumN]
    have hfix : fixHead F (AddCommGrp.add (sumN m g) (g (m + 1))) =
                addMulti (fixHead F (sumN m g)) (fixHead F (g (m + 1))) := by
      have hfun : (fixHead F (AddCommGrp.add (sumN m g) (g (m + 1)))).toFun =
                  (addMulti (fixHead F (sumN m g)) (fixHead F (g (m + 1)))).toFun := by
        funext r; exact (headLin F r).map_add (sumN m g) (g (m + 1))
      cases h1 : fixHead F (AddCommGrp.add (sumN m g) (g (m + 1)))
      cases h2 : addMulti (fixHead F (sumN m g)) (fixHead F (g (m + 1)))
      rw [h1, h2] at hfun; simp only [MultiLin.mk.injEq]; exact hfun
    rw [hfix, applyLegs_addMulti, ihm]

/-- Functoriality of `n`-ary multilinear leg substitution under Cauchy composition. -/
theorem applyLegs_comp (n : Nat) (A B : OpSeries R V) (k : Nat)
    (F : MultiLin R V W n) (a : Fin n → V) :
    applyLegs n (compOp A B) k F a =
    sumN k (fun p => applyLegs n B p (applyLegsMulti n A (k - p) F) a) := by
  induction n generalizing k with
  | zero =>
    simp only [applyLegs, applyLegsMulti]
    cases k with
    | zero => rfl
    | succ k =>
      simp only [Nat.succ_ne_zero, ite_false]
      rw [sumN_single_zero]
      · simp
      · intro p h0 _
        have hne : p ≠ 0 := by omega
        simp [hne]
  | succ n ih =>
    simp only [applyLegs]
    have hLHS :
        sumN k (fun r => applyLegs n (compOp A B) (k - r)
          (fixHead F ((compOp A B r).toFun (a 0))) (tailVec a)) =
        sumN k (fun r => sumN r (fun p0 => sumN (k - r) (fun p1 =>
          applyLegs n B p1 (applyLegsMulti n A (k - r - p1)
            (fixHead F ((A (r - p0)).toFun ((B p0).toFun (a 0))))) (tailVec a)))) := by
      apply sumN_congr; intro r _
      have hrev :
          (compOp A B r).toFun (a 0) =
          sumN r (fun p0 => (A (r - p0)).toFun ((B p0).toFun (a 0))) := by
        change sumN r (fun i => (A i).toFun ((B (r - i)).toFun (a 0))) = _
        rw [← sumN_reverse r (fun i => (A i).toFun ((B (r - i)).toFun (a 0)))]
        apply sumN_congr; intro p0 hp0
        have : r - (r - p0) = p0 := by omega
        rw [this]
      rw [hrev, applyLegs_fixHead_sumN]
      apply sumN_congr; intro p0 _
      exact ih (k - r) (fixHead F ((A (r - p0)).toFun ((B p0).toFun (a 0)))) (tailVec a)
    rw [hLHS, sumN_quad_regroup k (fun p0 q0 p1 q1 =>
      applyLegs n B p1 (applyLegsMulti n A q1
        (fixHead F ((A q0).toFun ((B p0).toFun (a 0))))) (tailVec a))]
    apply sumN_congr; intro p _
    apply sumN_congr; intro p0 _
    have hfixEq :
        fixHead (applyLegsMulti (n + 1) A (k - p) F) ((B p0).toFun (a 0)) =
        sumMulti (k - p) (fun q0 =>
          applyLegsMulti n A (k - p - q0) (fixHead F ((A q0).toFun ((B p0).toFun (a 0))))) := by
      simp only [fixHead, applyLegsMulti, sumMulti, MultiLin.mk.injEq]
      funext b
      rfl
    rw [hfixEq, applyLegs_sumMulti]

/-! ## 5. Scheme-X Conversion and All-Orders Invariance Theorems -/

/-- A formal series of `n`-ary multilinear maps `M_j : V^n → W` (correlations or OPE). -/
abbrev MultiSeries (R : Type) [CRing R] (V W : Type) [AddCommGrp V] [AddCommGrp W]
    [ModR R V] [ModR R W] (n : Nat) :=
  Nat → MultiLin R V W n

/-- Apply a formal lift-change operator series `T(g)` to all `n` input legs of `M(g)`. -/
def liftInputs {n : Nat} (T : OpSeries R V) (M : MultiSeries R V W n) : MultiSeries R V W n :=
  fun k => sumMulti k (fun j => applyLegsMulti n T (k - j) (M j))

/-- Apply a formal operator series `S(g)` to the output leg of an OPE series `O(g)`. -/
def liftOutput {n : Nat} (S : OpSeries R W) (O : MultiSeries R V W n) : MultiSeries R V W n :=
  fun k => sumMulti k (fun i => postComp (S i) (O (k - i)))

/-- Reparametrize the coupling variable of a multilinear series by `g = f(u)`. -/
def reparamMulti {n : Nat} (M : MultiSeries R V W n) (f : Nat → R) : MultiSeries R V W n :=
  fun k => sumMulti k (fun j => postComp (LinMap.smul (couplingPower f j k) LinMap.id) (M j))

theorem liftInputs_comp {n : Nat} (A B : OpSeries R V) (M : MultiSeries R V W n) :
    liftInputs B (liftInputs A M) = liftInputs (compOp A B) M := by
  funext k
  simp only [liftInputs, sumMulti, MultiLin.mk.injEq]; funext a
  have hL :
      sumN k (fun j => applyLegs n B (k - j) (sumMulti j (fun i => applyLegsMulti n A (j - i) (M i))) a) =
      sumN k (fun j => sumN j (fun i =>
        applyLegs n B (k - j) (applyLegsMulti n A (j - i) (M i)) a)) := by
    apply sumN_congr; intro j _
    exact applyLegs_sumMulti n B (k - j) j (fun i => applyLegsMulti n A (j - i) (M i)) a
  change sumN k (fun j => applyLegs n B (k - j) (sumMulti j (fun i => applyLegsMulti n A (j - i) (M i))) a) =
         sumN k (fun i => applyLegs n (compOp A B) (k - i) (M i) a)
  rw [hL, sumN_cauchy_assoc k (fun i r rem =>
    applyLegs n B rem (applyLegsMulti n A r (M i)) a)]
  apply sumN_congr; intro i _
  rw [applyLegs_comp]
  rw [← sumN_reverse (k - i) (fun r => applyLegs n B (k - i - r) (applyLegsMulti n A r (M i)) a)]
  apply sumN_congr; intro p hp
  have : k - i - (k - i - p) = p := by omega
  rw [this]

theorem liftInputs_id {n : Nat} (M : MultiSeries R V W n) :
    liftInputs idOp M = M := by
  funext k; apply MultiLin.ext; intro a
  change sumN k (fun j => applyLegs n idOp (k - j) (M j) a) = (M k).toFun a
  rw [sumN_single_top]
  · rw [Nat.sub_self, applyLegs_id]; simp
  · intro j hj
    rw [applyLegs_id]
    have : k - j ≠ 0 := by omega
    simp [this]

theorem liftOutput_comp {n : Nat} (A B : OpSeries R W) (O : MultiSeries R V W n) :
    liftOutput A (liftOutput B O) = liftOutput (compOp A B) O := by
  funext k; apply MultiLin.ext; intro a
  change sumN k (fun i => (A i).toFun (sumN (k - i) (fun j => (B j).toFun ((O (k - i - j)).toFun a)))) =
         sumN k (fun p => sumN p (fun i => (A i).toFun ((B (p - i)).toFun ((O (k - p)).toFun a))))
  rw [sumN_cauchy_assoc k (fun i j rem => (A i).toFun ((B j).toFun ((O rem).toFun a)))]
  apply sumN_congr; intro i _
  rw [sumN_map]

theorem liftOutput_id {n : Nat} (O : MultiSeries R V W n) :
    liftOutput idOp O = O := by
  funext k; apply MultiLin.ext; intro a
  change sumN k (fun i => (idOp i).toFun ((O (k - i)).toFun a)) = (O k).toFun a
  rw [sumN_single_zero]
  · simp [idOp, LinMap.id]
  · intro i h0 _; cases i with
    | zero => omega
    | succ _ => rfl

theorem liftOutput_liftInputs_comm {n : Nat} (S : OpSeries R W) (Z : OpSeries R V)
    (O : MultiSeries R V W n) :
    liftInputs Z (liftOutput S O) = liftOutput S (liftInputs Z O) := by
  funext k; apply MultiLin.ext; intro a
  have hL :
      sumN k (fun j => applyLegs n Z (k - j) (sumMulti j (fun i => postComp (S i) (O (j - i)))) a) =
      sumN k (fun j => sumN j (fun i =>
        (S i).toFun (applyLegs n Z (k - j) (O (j - i)) a))) := by
    apply sumN_congr; intro j _
    rw [applyLegs_sumMulti]
    apply sumN_congr; intro i _
    exact (applyLegs_postComp n Z (k - j) (S i) (O (j - i)) a).symm
  change sumN k (fun j => applyLegs n Z (k - j) (sumMulti j (fun i => postComp (S i) (O (j - i)))) a) =
         sumN k (fun i => (S i).toFun (sumN (k - i) (fun r => applyLegs n Z (k - i - r) (O r) a)))
  rw [hL, sumN_cauchy_assoc k (fun i r rem => (S i).toFun (applyLegs n Z rem (O r) a))]
  apply sumN_congr; intro i _
  rw [sumN_map]

theorem reparamMulti_liftInputs {n : Nat} {f : Nat → R} (hf0 : f 0 = AddCommGrp.zero)
    (T : OpSeries R V) (M : MultiSeries R V W n) :
    reparamMulti (liftInputs T M) f = liftInputs (reparamOp T f) (reparamMulti M f) := by
  have hLegsReparam : ∀ (m : Nat) (q : Nat) (F : MultiLin R V W m) (a : Fin m → V),
      applyLegs m (reparamOp T f) q F a =
      sumN q (fun s => ModR.smul (couplingPower f s q) (applyLegs m T s F a)) := by
    intro m
    induction m with
    | zero =>
      intro q F a
      simp only [applyLegs]
      cases q with
      | zero =>
        change F.toFun a = ModR.smul CRing.one (F.toFun a)
        exact (ModR.one_smul _).symm
      | succ q =>
        simp only [Nat.succ_ne_zero, ite_false]
        rw [sumN_single_zero]
        · simp [couplingPower, ModR.zero_smul]
        · intro s h0 _
          have : s ≠ 0 := by omega
          simp [this, ModR.smul_zero]
    | succ m ihm =>
      intro q F a
      simp only [applyLegs]
      have h1 :
          sumN q (fun i => applyLegs m (reparamOp T f) (q - i)
            (fixHead F ((reparamOp T f i).toFun (a 0))) (tailVec a)) =
          sumN q (fun i => sumN i (fun s0 => sumN (q - i) (fun s1 =>
            ModR.smul (CRing.mul (couplingPower f s0 i) (couplingPower f s1 (q - i)))
              (applyLegs m T s1 (fixHead F ((T s0).toFun (a 0))) (tailVec a))))) := by
        apply sumN_congr; intro i _
        change applyLegs m (reparamOp T f) (q - i)
          (fixHead F (sumN i (fun s0 => ModR.smul (couplingPower f s0 i) ((T s0).toFun (a 0))))) (tailVec a) = _
        rw [applyLegs_fixHead_sumN]
        apply sumN_congr; intro s0 _
        have hfix : fixHead F (ModR.smul (couplingPower f s0 i) ((T s0).toFun (a 0))) =
                    postComp (LinMap.smul (couplingPower f s0 i) LinMap.id) (fixHead F ((T s0).toFun (a 0))) := by
          apply MultiLin.ext; intro rest
          exact (headLin F rest).map_smul _ _
        rw [hfix, ← applyLegs_smul, ihm (q - i) (fixHead F ((T s0).toFun (a 0))) (tailVec a), sumN_smul]
        apply sumN_congr; intro s1 _
        rw [← ModR.mul_smul]
      rw [h1]
      exact sumN_coupling_regroup hf0 q (fun s0 s1 =>
        applyLegs m T s1 (fixHead F ((T s0).toFun (a 0))) (tailVec a))
  funext k
  simp only [reparamMulti, liftInputs, sumMulti, applyLegsMulti, postComp, LinMap.smul, LinMap.id,
             MultiLin.mk.injEq]
  funext a
  symm
  have hRHS :
      sumN k (fun p => applyLegs n (reparamOp T f) (k - p)
        (sumMulti p (fun j => postComp (LinMap.smul (couplingPower f j p) LinMap.id) (M j))) a) =
      sumN k (fun p => sumN p (fun j => sumN (k - p) (fun s =>
        ModR.smul (CRing.mul (couplingPower f j p) (couplingPower f s (k - p)))
          (applyLegs n T s (M j) a)))) := by
    apply sumN_congr; intro p _
    rw [applyLegs_sumMulti]
    apply sumN_congr; intro j _
    rw [← applyLegs_smul, hLegsReparam n (k - p) (M j) a, sumN_smul]
    apply sumN_congr; intro s _
    rw [← ModR.mul_smul]
  change sumN k (fun p => applyLegs n (reparamOp T f) (k - p)
           (sumMulti p (fun j => postComp (LinMap.smul (couplingPower f j p) LinMap.id) (M j))) a) =
         sumN k (fun m => ModR.smul (couplingPower f m k) (sumN m (fun j => applyLegs n T (m - j) (M j) a)))
  rw [hRHS]
  exact sumN_coupling_regroup hf0 k (fun j s => applyLegs n T s (M j) a)

theorem reparamMulti_liftOutput {n : Nat} {f : Nat → R} (hf0 : f 0 = AddCommGrp.zero)
    (S : OpSeries R W) (O : MultiSeries R V W n) :
    reparamMulti (liftOutput S O) f = liftOutput (reparamOp S f) (reparamMulti O f) := by
  funext k
  simp only [reparamMulti, liftOutput, sumMulti, postComp, LinMap.smul, LinMap.id,
             MultiLin.mk.injEq]
  funext a
  symm
  have hRHS :
      sumN k (fun p => (reparamOp S f p).toFun
        (sumN (k - p) (fun j => ModR.smul (couplingPower f j (k - p)) ((O j).toFun a)))) =
      sumN k (fun p => sumN p (fun i => sumN (k - p) (fun j =>
        ModR.smul (CRing.mul (couplingPower f i p) (couplingPower f j (k - p)))
          ((S i).toFun ((O j).toFun a))))) := by
    apply sumN_congr; intro p _
    change sumN p (fun i => ModR.smul (couplingPower f i p)
      ((S i).toFun (sumN (k - p) (fun j => ModR.smul (couplingPower f j (k - p)) ((O j).toFun a))))) = _
    apply sumN_congr; intro i _
    rw [sumN_map, sumN_smul]
    apply sumN_congr; intro j _
    rw [(S i).map_smul, ← ModR.mul_smul]
  change sumN k (fun p => (reparamOp S f p).toFun
           (sumN (k - p) (fun j => ModR.smul (couplingPower f j (k - p)) ((O j).toFun a)))) =
         sumN k (fun m => ModR.smul (couplingPower f m k)
           (sumN m (fun i => (S i).toFun ((O (m - i)).toFun a))))
  rw [hRHS]
  exact sumN_coupling_regroup hf0 k (fun i j => (S i).toFun ((O j).toFun a))

/-- Scheme-X conversion data `(f, Z, Zinv)` mirroring `YangMills.Matching.Conversion`. -/
structure SchemeConversion (R : Type) [CRing R] (V : Type) [AddCommGrp V] [ModR R V] where
  f : Nat → R
  f_zero : f 0 = (AddCommGrp.zero : R)
  f_one : f 1 = (CRing.one : R)
  Z : OpSeries R V
  Zinv : OpSeries R V
  leftInverse : compOp Zinv Z = (idOp : OpSeries R V)
  rightInverse : compOp Z Zinv = (idOp : OpSeries R V)

/-- Scheme-X converted `n`-point correlation series `C^X_{n,k}` (eq. (18), line 1). -/
def convertCorrelation {n : Nat} (S : SchemeConversion R V) (M : MultiSeries R V W n) :
    MultiSeries R V W n :=
  liftInputs S.Z (reparamMulti M S.f)

/-- Scheme-X converted finite-cutoff OPE series `O^X_{n,h,k}` (eq. (18), line 2),
including the mandatory inverse field series `Z^{-1}` on the fused output leg. -/
def convertOPE {n : Nat} (S : SchemeConversion R V) (O : MultiSeries R V V n) :
    MultiSeries R V V n :=
  liftOutput S.Zinv (liftInputs S.Z (reparamMulti O S.f))

/-- Recalibrated scheme-X conversion under a formal lift-change automorphism `T(g)`
with two-sided inverse `Tinv(g)`: `f' = f`, `Z'(u) = T(f(u))^{-1} Z(u)`,
`(Z')^{-1}(u) = Z(u)^{-1} T(f(u))`. -/
def recalibrate (S : SchemeConversion R V) (T Tinv : OpSeries R V)
    (hL : compOp Tinv T = idOp) (hR : compOp T Tinv = idOp) :
    SchemeConversion R V where
  f := S.f
  f_zero := S.f_zero
  f_one := S.f_one
  Z := compOp (reparamOp Tinv S.f) S.Z
  Zinv := compOp S.Zinv (reparamOp T S.f)
  leftInverse := by
    calc compOp (compOp S.Zinv (reparamOp T S.f)) (compOp (reparamOp Tinv S.f) S.Z)
        = compOp S.Zinv (compOp (compOp (reparamOp T S.f) (reparamOp Tinv S.f)) S.Z) := by
            rw [compOp_assoc, compOp_assoc]
      _ = compOp S.Zinv (compOp idOp S.Z) := by rw [reparamOp_inv_right S.f_zero hR]
      _ = compOp S.Zinv S.Z := by rw [compOp_id_left]
      _ = idOp := S.leftInverse
  rightInverse := by
    calc compOp (compOp (reparamOp Tinv S.f) S.Z) (compOp S.Zinv (reparamOp T S.f))
        = compOp (reparamOp Tinv S.f) (compOp (compOp S.Z S.Zinv) (reparamOp T S.f)) := by
            rw [compOp_assoc, compOp_assoc]
      _ = compOp (reparamOp Tinv S.f) (compOp idOp (reparamOp T S.f)) := by rw [S.rightInverse]
      _ = compOp (reparamOp Tinv S.f) (reparamOp T S.f) := by rw [compOp_id_left]
      _ = idOp := reparamOp_inv_left S.f_zero hL

/-- **Main Theorem (All-Orders Scheme-X Correlation Invariance, YM-D8 Theorem 4):**
For every arity `n`, every formal lift-change automorphism `T(g)` with `M' = M ∘ T^{⊗ n}`,
the recalibrated scheme-X correlation series equals the original one at every order `k`. -/
theorem schemeX_correlation_invariant {n : Nat}
    (S : SchemeConversion R V) (M : MultiSeries R V W n)
    (T Tinv : OpSeries R V)
    (hL : compOp Tinv T = idOp) (hR : compOp T Tinv = idOp) :
    convertCorrelation (recalibrate S T Tinv hL hR) (liftInputs T M) =
    convertCorrelation S M := by
  unfold convertCorrelation recalibrate
  dsimp only
  rw [reparamMulti_liftInputs S.f_zero, liftInputs_comp, ← compOp_assoc,
      reparamOp_inv_right S.f_zero hR, compOp_id_left]

/-- **Main Theorem (All-Orders Scheme-X OPE Invariance, YM-D8 Theorem 4):**
For every arity `n`, every output cutoff space `V`, and every formal lift-change
automorphism `T(g)` with `O' = T^{-1} ∘ O ∘ T^{⊗ n}`, the recalibrated scheme-X
OPE series equals the original one at every order `k`. -/
theorem schemeX_ope_invariant {n : Nat}
    (S : SchemeConversion R V) (O : MultiSeries R V V n)
    (T Tinv : OpSeries R V)
    (hL : compOp Tinv T = idOp) (hR : compOp T Tinv = idOp) :
    convertOPE (recalibrate S T Tinv hL hR) (liftOutput Tinv (liftInputs T O)) =
    convertOPE S O := by
  unfold convertOPE recalibrate
  dsimp only
  rw [reparamMulti_liftOutput S.f_zero, reparamMulti_liftInputs S.f_zero,
      liftOutput_liftInputs_comm, liftInputs_comp, ← compOp_assoc,
      reparamOp_inv_right S.f_zero hR, compOp_id_left,
      liftOutput_comp, compOp_assoc, reparamOp_inv_right S.f_zero hR, compOp_id_right]

/-! ## 6. Negative Control: Necessity of the Output Inverse `Z_h^{-1}` -/

/-- Input-only conversion (erroneously omitting the output inverse `Z_h^{-1}`). -/
def convertOPENoOutputInv {n : Nat} (S : SchemeConversion R V) (O : MultiSeries R V V n) :
    MultiSeries R V V n :=
  liftInputs S.Z (reparamMulti O S.f)

/-- **Negative-Control Theorem (Necessity of Output Inverse):**
Under a lift change `O' = T^{-1} ∘ O ∘ T^{⊗ n}` with `Z' = T(f)^{-1} Z`, omitting
the output inverse `Z^{-1}` fails to cancel the output transformation: it multiplies
the converted OPE on the left by `T(f)^{-1}`, leaving `T(f)^{-1} ∘ convertOPENoOutputInv S O`. -/
theorem omitted_output_inverse_identity {n : Nat}
    (S : SchemeConversion R V) (O : MultiSeries R V V n)
    (T Tinv : OpSeries R V)
    (hL : compOp Tinv T = idOp) (hR : compOp T Tinv = idOp) :
    convertOPENoOutputInv (recalibrate S T Tinv hL hR) (liftOutput Tinv (liftInputs T O)) =
    liftOutput (reparamOp Tinv S.f) (convertOPENoOutputInv S O) := by
  unfold convertOPENoOutputInv recalibrate
  dsimp only
  rw [reparamMulti_liftOutput S.f_zero, reparamMulti_liftInputs S.f_zero,
      liftOutput_liftInputs_comm, liftInputs_comp, ← compOp_assoc,
      reparamOp_inv_right S.f_zero hR, compOp_id_left]

/-- Concrete order-2 corollary: when `Tinv 0 = I`, `Tinv 1 = 0`, `f 0 = 0`, `f 1 = 1`,
`Z 0 = I`, `Z 1 = 0`, `O 1 = 0`, the order-2 coefficient of the input-only converted OPE
shifts by exactly `(Tinv 2) (O 0 a)` relative to the unshifted input-only OPE! -/
theorem omitted_output_inverse_order2 {n : Nat}
    (S : SchemeConversion R V) (O : MultiSeries R V V n)
    (T Tinv : OpSeries R V)
    (hL : compOp Tinv T = idOp) (hR : compOp T Tinv = idOp)
    (hTinv0 : Tinv 0 = LinMap.id) (hTinv1 : Tinv 1 = LinMap.zero)
    (hZ0 : S.Z 0 = LinMap.id)
    (a : Fin n → V) :
    (convertOPENoOutputInv (recalibrate S T Tinv hL hR) (liftOutput Tinv (liftInputs T O)) 2).toFun a =
    AddCommGrp.add ((convertOPENoOutputInv S O 2).toFun a) ((Tinv 2).toFun ((O 0).toFun a)) := by
  rw [omitted_output_inverse_identity S O T Tinv hL hR]
  -- Evaluate liftOutput (reparamOp Tinv S.f) C at k = 2:
  -- = (reparamOp Tinv f 0)(C 2) + (reparamOp Tinv f 1)(C 1) + (reparamOp Tinv f 2)(C 0)
  let C := convertOPENoOutputInv S O
  change AddCommGrp.add
           (AddCommGrp.add ((reparamOp Tinv S.f 0).toFun ((C 2).toFun a))
                           ((reparamOp Tinv S.f 1).toFun ((C 1).toFun a)))
           ((reparamOp Tinv S.f 2).toFun ((C 0).toFun a)) =
         AddCommGrp.add ((C 2).toFun a) ((Tinv 2).toFun ((O 0).toFun a))
  -- 1. reparamOp Tinv f 0 = I
  have hR0 : (reparamOp Tinv S.f 0).toFun ((C 2).toFun a) = (C 2).toFun a := by
    change ModR.smul CRing.one ((Tinv 0).toFun ((C 2).toFun a)) = (C 2).toFun a
    rw [hTinv0, ModR.one_smul]; rfl
  -- 2. reparamOp Tinv f 1 = 0
  have hR1 : (reparamOp Tinv S.f 1).toFun ((C 1).toFun a) = AddCommGrp.zero := by
    change AddCommGrp.add
             (ModR.smul (couplingPower S.f 0 1) ((Tinv 0).toFun ((C 1).toFun a)))
             (ModR.smul (couplingPower S.f 1 1) ((Tinv 1).toFun ((C 1).toFun a))) = AddCommGrp.zero
    have hc01 : couplingPower S.f 0 1 = AddCommGrp.zero := rfl
    rw [hc01, ModR.zero_smul, hTinv1]
    change AddCommGrp.add AddCommGrp.zero (ModR.smul _ AddCommGrp.zero) = AddCommGrp.zero
    rw [ModR.smul_zero, AddCommGrp.zero_add]
  -- 3. C 0 a = O 0 a (since Z 0 = I and couplingPower f 0 0 = 1)
  have hC0 : (C 0).toFun a = (O 0).toFun a := by
    have hLeg0 : ∀ (m : Nat) (F : MultiLin R V V m) (b : Fin m → V),
        applyLegs m S.Z 0 F b = F.toFun b := by
      intro m
      induction m with
      | zero => intro F b; rfl
      | succ m ihm =>
        intro F b
        change applyLegs m S.Z 0 (fixHead F ((S.Z 0).toFun (b 0))) (tailVec b) = F.toFun b
        rw [ihm, hZ0]
        change F.toFun (consVec (b 0) (tailVec b)) = F.toFun b
        have hcons : consVec (b 0) (tailVec b) = b := by
          funext i; refine Fin.cases ?_ ?_ i
          · rfl
          · intro _; rfl
        rw [hcons]
    change applyLegs n S.Z 0 (reparamMulti O S.f 0) a = (O 0).toFun a
    rw [hLeg0]
    change ModR.smul CRing.one ((O 0).toFun a) = (O 0).toFun a
    exact ModR.one_smul _
  -- 4. reparamOp Tinv f 2 (O 0 a) = Tinv 2 (O 0 a) (since f 0 = 0, f 1 = 1, Tinv 1 = 0)
  have hR2 : (reparamOp Tinv S.f 2).toFun ((C 0).toFun a) = (Tinv 2).toFun ((O 0).toFun a) := by
    rw [hC0]
    change AddCommGrp.add
             (AddCommGrp.add
               (ModR.smul (couplingPower S.f 0 2) ((Tinv 0).toFun ((O 0).toFun a)))
               (ModR.smul (couplingPower S.f 1 2) ((Tinv 1).toFun ((O 0).toFun a))))
             (ModR.smul (couplingPower S.f 2 2) ((Tinv 2).toFun ((O 0).toFun a))) =
           (Tinv 2).toFun ((O 0).toFun a)
    have hc02 : couplingPower S.f 0 2 = AddCommGrp.zero := rfl
    have hc22 : couplingPower S.f 2 2 = CRing.one := by
      change AddCommGrp.add
               (AddCommGrp.add
                 (CRing.mul (S.f 0) (couplingPower S.f 1 2))
                 (CRing.mul (S.f 1) (couplingPower S.f 1 1)))
               (CRing.mul (S.f 2) (couplingPower S.f 1 0)) = CRing.one
      have hc10 : couplingPower S.f 1 0 = AddCommGrp.zero := by
        change CRing.mul (S.f 0) CRing.one = AddCommGrp.zero
        rw [S.f_zero, CRing.zero_mul]
      have hc11 : couplingPower S.f 1 1 = CRing.one := by
        change AddCommGrp.add (CRing.mul (S.f 0) AddCommGrp.zero) (CRing.mul (S.f 1) CRing.one) = CRing.one
        rw [CRing.mul_zero, AddCommGrp.zero_add, S.f_one, CRing.one_mul]
      rw [S.f_zero, CRing.zero_mul, AddCommGrp.zero_add, S.f_one, hc11, CRing.one_mul,
          hc10, CRing.mul_zero, AddCommGrp.add_zero]
    rw [hc02, ModR.zero_smul, hTinv1]
    change AddCommGrp.add (AddCommGrp.add AddCommGrp.zero (ModR.smul _ AddCommGrp.zero))
             (ModR.smul (couplingPower S.f 2 2) ((Tinv 2).toFun ((O 0).toFun a))) = _
    rw [ModR.smul_zero, AddCommGrp.zero_add, AddCommGrp.zero_add, hc22, ModR.one_smul]
  rw [hR0, hR1, AddCommGrp.add_zero, hR2]

end MultiLinear

end YMD8.SchemeX
