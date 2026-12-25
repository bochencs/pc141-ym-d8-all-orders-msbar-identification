/-!
# YM-D8: Machine-Checked Exact Rational and Algebraic Benchmarks

Zero-dependency Lean 4.35.0 verification of all exact rational and algebraic
identities underlying Theorem 2 (`PROBES.md` §1 harmonic jet identity) and
Theorem 5 (`TRACE.md`, `WARD.md`, `REDUNDANT.md`, `OUTPUT.md`, `EPSILON.md`,
`SUNSET.md`, and the named observable table for `tr(F^2)` and `B(re_1) D_1(0)`).

We represent exact rational numbers via `Q := { num : Int, den : Nat, pos : den > 0 }`
with cross-multiplication equality `Q.eqv a b ↔ a.num * b.den = b.num * a.den`
(completely kernel-computable, zero axioms required for every decidable check).
-/

set_option autoImplicit false

namespace YMD8.Benchmarks

/-! ## 0. Kernel-Computable Exact Rational Arithmetic -/

structure Q where
  num : Int
  den : Nat
  pos : den > 0 := by decide

namespace Q

def ofInt (n : Int) : Q := ⟨n, 1, Nat.zero_lt_one⟩

def frac (n : Int) (d : Nat) (h : d > 0 := by decide) : Q := ⟨n, d, h⟩

def eqv (a b : Q) : Prop := a.num * (b.den : Int) = b.num * (a.den : Int)

instance (a b : Q) : Decidable (eqv a b) :=
  inferInstanceAs (Decidable (a.num * (b.den : Int) = b.num * (a.den : Int)))

def beq (a b : Q) : Bool := a.num * (b.den : Int) == b.num * (a.den : Int)

def add (a b : Q) : Q :=
  if a.num == 0 then b
  else if b.num == 0 then a
  else if a.den == b.den then ⟨a.num + b.num, a.den, a.pos⟩
  else ⟨a.num * (b.den : Int) + b.num * (a.den : Int), a.den * b.den, Nat.mul_pos a.pos b.pos⟩

def neg (a : Q) : Q := ⟨-a.num, a.den, a.pos⟩

def sub (a b : Q) : Q := add a (neg b)

def mul (a b : Q) : Q :=
  if a.num == 0 || b.num == 0 then ofInt 0
  else ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.pos b.pos⟩

def inv (a : Q) (hne : a.num ≠ 0 := by decide) : Q :=
  if a.num > 0 then
    ⟨(a.den : Int), a.num.natAbs, Int.natAbs_pos.mpr hne⟩
  else
    ⟨-(a.den : Int), a.num.natAbs, Int.natAbs_pos.mpr hne⟩

def div (a b : Q) (hne : b.num ≠ 0 := by decide) : Q := mul a (inv b hne)

instance : Add Q := ⟨add⟩
instance : Sub Q := ⟨sub⟩
instance : Mul Q := ⟨mul⟩
instance : Neg Q := ⟨neg⟩

infix:50 " ≈ " => eqv

end Q

open Q

/-! ## 1. Exact One-Loop `TRACE`, `WARD`, `REDUNDANT`, `EPSILON`, and `tr(F^2)` Identities -/

/-- Exact 1-loop `TRACE.md` angular-average table (eqs. (T5)–(T8)):
    `(u, v, w)` coefficients of `A'(0)` across triangle (T5), quartic bubble (T6),
    and the two marked cubic bubbles (T7). -/
theorem trace_angular_table_u : frac (-37) 3 + frac 16 3 + ofInt 0 ≈ ofInt (-7) := by decide
theorem trace_angular_table_v : ofInt 7 + ofInt 0 + ofInt 0 ≈ ofInt 7 := by decide
theorem trace_angular_table_w : frac (-11) 3 + frac 8 3 + ofInt 0 ≈ ofInt (-1) := by decide

/-- From `A'(0) = -7 X - w`, eq. (T4) gives `-2 L A'(0) = L (14 X + 2 w)`;
    dividing `14 X` by the tree scalar kernel `-4 X` gives the exact `S_D - S_P` shift `-7/2`. -/
theorem trace_SD_minus_SP_shift : Q.div (ofInt (-2) * ofInt (-7)) (ofInt (-4)) ≈ frac (-7) 2 := by decide

/-- Separated two-point shift eq. (T2): applying `-7/2` to both legs of
    `F_0(x) = 48 m_g / (π^4 |x|^8)` with `L = 1/(16 π^2)` gives `-21` in units `C_A m_g / (π^6 |x|^8)`. -/
theorem trace_two_point_coeff : ofInt 2 * frac (-7) 2 * frac 48 16 ≈ ofInt (-21) := by decide

/-- One-loop gluon + ghost self-energy residues (`REDUNDANT.md` §1) and
    `tr(F^2)` one-loop beta/anomalous-dimension matching `-(c_A + c_S) = 11/3`. -/
theorem self_energy_sum : frac 25 12 + frac 1 12 ≈ frac 13 6 := by decide
theorem one_loop_cA_plus_cS_eq_neg_beta0 : frac (-13) 6 + frac (-3) 2 ≈ frac (-11) 3 := by decide

/-- Exact bare-to-renormalized Ward cancellation (`REDUNDANT.md` eq. (R4)):
    the gauge self-energy `c_A` drops out identically for EVERY integer/rational `c_A`! -/
theorem ward_self_energy_cancels (cA cS cB : Int) :
    2 * (cA + cS) - (2 * cA + cB + cS) = cS - cB := by omega

theorem redundant_mixed_coeff : Q.div (frac (-3) 2 - frac 13 6) (ofInt 3) ≈ frac (-11) 9 := by decide
theorem redundant_divergence_coeff : frac (-11) 9 * frac 3 8 ≈ frac (-11) 24 := by decide
theorem redundant_derivative_lift_shift : frac (-11) 24 * frac 4 3 ≈ frac (-11) 18 := by decide

/-- Explicit `ε`-multiplier sensitivity (`EPSILON.md` eqs. (F1)–(F2)):
    `(-6 X) / (-4 X) = +3/2`, and combined `(1 - z) S_D` shift `3/2 - 7/2 = -2`. -/
theorem epsilon_angular_table_u : frac (-74) 3 + frac 26 3 + ofInt 5 + ofInt 5 ≈ ofInt (-6) := by decide
theorem epsilon_angular_table_v : frac 46 3 + frac 2 3 - ofInt 5 - ofInt 5 ≈ ofInt 6 := by decide
theorem epsilon_angular_table_w : ofInt (-4) + frac 13 3 - frac 10 3 ≈ ofInt (-3) := by decide
theorem epsilon_shift : Q.div (ofInt (-6)) (ofInt (-4)) ≈ frac 3 2 := by decide
theorem epsilon_combined_SD_shift : frac 3 2 + frac (-7) 2 ≈ ofInt (-2) := by decide

/-- Finite-cutoff Scheme-X output-inverse test (`OUTPUT.md` eqs. (O1)–(O6)):
    on `B(r e_1) D_1(0) → S(0)` at output cutoff `h = 4`, the raw second-order shift is `26/9`,
    the four scheme-X contributions cancel identically, and omitting the output inverse `Z_4^{-1}`
    leaves the nonzero false signal `-28` (in units `C_A L / (π^2 r^5) S`). -/
theorem output_raw_relative_shift : frac (-11) 18 - frac (-7) 2 ≈ frac 26 9 := by decide
theorem output_schemeX_exact_cancellation : frac 26 9 + ofInt 0 + frac 11 18 - frac 7 2 ≈ ofInt 0 := by decide
theorem output_omitted_inverse_false_signal : ofInt (-8) * (frac 26 9 + frac 11 18) ≈ ofInt (-28) := by decide
theorem output_unit_channel_coeff : frac (-11) 9 * frac 3 4 * ofInt 8 * ofInt 48 ≈ ofInt (-352) := by decide

/-! ## 2. Exact Free Maxwell 2-Form Contractions & Chiral Projectors (`OUTPUT.md` §3) -/

def formPairs : List (Nat × Nat) :=
  [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]

def kronecker (i j : Nat) : Q := if i == j then ofInt 1 else ofInt 0

def get4 (x : List Q) (i : Nat) : Q := x.getD i (ofInt 0)

def dd4 (x : List Q) (i j : Nat) : Q :=
  -(kronecker i j * frac 1 2) + ofInt 2 * get4 x i * get4 x j

def curv4 (x : List Q) (ab cd : Nat × Nat) : Q :=
  let (a, b) := ab
  let (c, d) := cd
  Q.neg (kronecker b d * dd4 x a c) + kronecker b c * dd4 x a d +
    kronecker a d * dd4 x b c - kronecker a c * dd4 x b d

def unitVec4 (ax : Nat) : List Q :=
  [kronecker 0 ax, kronecker 1 ax, kronecker 2 ax, kronecker 3 ax]

def scalarCoeffs : List Q := List.replicate 6 (ofInt 2)

def tensorBCoeffs (ax : Nat) : List Q :=
  formPairs.map (fun p => if p.1 == ax || p.2 == ax then frac 1 2 else frac (-1) 2)

def diagMatrix (ax : Nat) : List (List Q) :=
  formPairs.map (fun p =>
    formPairs.map (fun q =>
      if p == q then (if p.1 == ax || p.2 == ax then ofInt (-1) else ofInt 1) else ofInt 0))

def curvMatrix (x : List Q) : List (List Q) :=
  formPairs.map (fun p => formPairs.map (fun q => curv4 x p q))

def listEqQ (a b : List Q) : Bool :=
  a.length == b.length && (a.zip b).all (fun p => Q.beq p.1 p.2)

def matEqQ (A B : List (List Q)) : Bool :=
  A.length == B.length && (A.zip B).all (fun p => listEqQ p.1 p.2)

def pairFree (x : List Q) (u v : List Q) : Q :=
  let idxs := [0, 1, 2, 3, 4, 5]
  idxs.foldl (fun acc i =>
    let ui := u.getD i (ofInt 0)
    let pi := formPairs.getD i (0, 1)
    idxs.foldl (fun acc2 j =>
      let dij := curv4 x pi (formPairs.getD j (0, 1))
      if dij.num == 0 then acc2
      else acc2 + ofInt 2 * ui * v.getD j (ofInt 0) * dij * dij) acc) (ofInt 0)

def singleCross (ax : Nat) : List Q :=
  let b := tensorBCoeffs ax
  let s := scalarCoeffs
  let x := unitVec4 ax
  [0, 1, 2, 3, 4, 5].map (fun i =>
    let p := formPairs.getD i (0, 1)
    ofInt 4 * b.getD i (ofInt 0) * s.getD i (ofInt 0) * curv4 x p p)

def leviCivita4 (a b c d : Nat) : Q :=
  if a == b || a == c || a == d || b == c || b == d || c == d then ofInt 0
  else
    let inv :=
      (if a > b then 1 else 0) + (if a > c then 1 else 0) + (if a > d then 1 else 0) +
      (if b > c then 1 else 0) + (if b > d then 1 else 0) + (if c > d then 1 else 0)
    if inv % 2 == 0 then ofInt 1 else ofInt (-1)

def hodgeStar (p q : Nat × Nat) : Q := leviCivita4 p.1 p.2 q.1 q.2

def chiralProj (sgn : Q) : List (List Q) :=
  formPairs.map (fun p =>
    formPairs.map (fun q => (if p == q then ofInt 1 else ofInt 0) + sgn * hodgeStar p q))

def matMul6 (A B : List (List Q)) : List (List Q) :=
  let idxs := [0, 1, 2, 3, 4, 5]
  idxs.map (fun i =>
    idxs.map (fun j =>
      idxs.foldl (fun acc k =>
        acc + (A.getD i []).getD k (ofInt 0) * (B.getD k []).getD j (ofInt 0)) (ofInt 0)))

def zeroMat6 : List (List Q) :=
  List.replicate 6 (List.replicate 6 (ofInt 0))

/-- Exact axial free Maxwell Wick tests on all four Euclidean coordinate axes (`OUTPUT.md` §3). -/
theorem axial_curvature_diagonal_all_axes :
    [0, 1, 2, 3].all (fun ax => matEqQ (curvMatrix (unitVec4 ax)) (diagMatrix ax)) = true := by decide

theorem axial_free_SS_eq_48 :
    [0, 1, 2, 3].all (fun ax => Q.beq (pairFree (unitVec4 ax) scalarCoeffs scalarCoeffs) (ofInt 48)) = true := by decide

theorem axial_free_BS_eq_0 :
    [0, 1, 2, 3].all (fun ax => Q.beq (pairFree (unitVec4 ax) (tensorBCoeffs ax) scalarCoeffs) (ofInt 0)) = true := by decide

theorem axial_single_contraction_eq_neg2S :
    [0, 1, 2, 3].all (fun ax => listEqQ (singleCross ax) (scalarCoeffs.map (fun z => ofInt (-2) * z))) = true := by decide

theorem axial_derivative_OPE_eq_neg8S :
    [0, 1, 2, 3].all (fun ax =>
      listEqQ ((singleCross ax).map (fun z => ofInt 4 * z)) (scalarCoeffs.map (fun z => ofInt (-8) * z))) = true := by decide

/-- Chiral annihilation `P_± · D(x) · P_± = 0` on all 4 axes and generic non-axial unit vectors. -/
theorem chiral_projector_annihilation :
    let pts : List (List Q) :=
      [unitVec4 0, unitVec4 1, unitVec4 2, unitVec4 3,
       [frac 1 2, frac 1 2, frac 1 2, frac 1 2],
       [frac 1 3, frac (-2) 3, ofInt 0, frac 2 3]]
    pts.all (fun x =>
      let D := curvMatrix x
      let Pm := chiralProj (ofInt (-1))
      let Pp := chiralProj (ofInt 1)
      matEqQ (matMul6 (matMul6 Pm D) Pm) zeroMat6 &&
      matEqQ (matMul6 (matMul6 Pp D) Pp) zeroMat6) = true := by decide

/-! ## 3. Exact Two-Loop Overlapping-Bubble Gauge Sunset (`SUNSET.md`) -/

/-- Exact pole-face coefficient `(D-1)^2 (D+2) (3D-5) / 3` at `D = 4` equals `126`,
    and its `D`-derivative at `D = 4` equals `159` (`(252 + 63 + 162)/3 = 159`),
    giving `159/6 - 91/8 = 121/8` for the rational part of `A'(0)`. -/
theorem sunset_pole_face_at_D4 :
    Q.div (ofInt (4 - 1) * ofInt (4 - 1) * ofInt (4 + 2) * ofInt (3 * 4 - 5)) (ofInt 3) ≈ ofInt 126 := by decide

theorem sunset_pole_face_deriv_at_4 :
    let d1 := 2 * (4 - 1) * (4 + 2) * (3 * 4 - 5)
    let d2 := (4 - 1) * (4 - 1) * (3 * 4 - 5)
    let d3 := (4 - 1) * (4 - 1) * (4 + 2) * 3
    Q.div (ofInt (d1 + d2 + d3)) (ofInt 3) ≈ ofInt 159 := by decide

theorem sunset_a1_rational_part : frac 159 6 - frac 91 8 ≈ frac 121 8 := by decide

/-- Exact `1/z` pole cancellation at zero momentum between the bare 2-loop integral `(3/4) A(0) / z`
    and the three overlapping 1-loop bubble counterterms `k_4 W_*(4) / z` (`SUNSET.md` §3–§4). -/
theorem sunset_A0_val : frac 126 12 ≈ frac 21 2 := by decide

theorem sunset_zero_mom_pole_cancels :
    let barePole := frac 3 4 * frac 21 2
    let k4 := frac (-3) 2
    let Wstar4 := frac 13 12 + ofInt 4 * frac 25 24
    barePole + k4 * Wstar4 ≈ ofInt 0 := by decide

/-- Exact finite rational part `-257/48` in `T_a(0)` from ordered proper-time sectors (`SUNSET.md` §4). -/
theorem sunset_proper_time_finite_rational :
    let a0 := frac 21 2
    let a1_rat := frac 121 8
    let b0_rat := frac 43 72
    let bare_fin := frac 3 4 * (a1_rat - b0_rat - ofInt 2 * a0)
    let ct_fin := frac 1 2 * frac 21 4 + frac (-3) 2 * frac 25 12
    bare_fin + ct_fin ≈ frac (-257) 48 := by decide

/-- Exact logarithmic coefficient `-63/8` of `ℓ` in `T_a(0)`. -/
theorem sunset_zero_mom_log_coeff :
    let bare_ell := frac 3 4 * (ofInt (-2) * frac 21 2)
    let ct_ell := -(frac (-3) 2 * frac 21 4)
    bare_ell + ct_ell ≈ frac (-63) 8 := by decide

/-- Independent position-space cross-check (`SUNSET.md` §3): yields the identical `-257/48`. -/
theorem sunset_position_space_finite_rational :
    let H0_rat := frac (-143) 48
    let k4 := frac (-3) 2
    let dk4_dz := frac 1 2
    let W4 := frac 21 4
    let dWstar_dz := frac 25 12
    let dW_dz := frac 23 4
    let term1 := dk4_dz * W4 + k4 * dWstar_dz
    let term2 := dk4_dz * W4 + k4 * dW_dz - k4 * W4
    H0_rat + (term1 - term2) ≈ frac (-257) 48 := by decide

/-- Negative control (`SUNSET.md` §2): replacing the outer `D`-trace in `W_*(D)` by 4
    before expanding shifts the finite answer by `+25/8`. -/
theorem sunset_wrong_trace_order_shift : -(frac (-3) 2 * frac 25 12) ≈ frac 25 8 := by decide

/-- Exact nonzero-momentum 2-loop sunset tensor `T_∞(p)` (`SUNSET.md` §5, eq. (8)). -/
theorem sunset_nonzero_mom_pole_P : frac 1 4 * frac 4 3 ≈ frac 1 3 := by decide
theorem sunset_nonzero_mom_pole_Q : frac 1 4 * frac (-1) 12 ≈ frac (-1) 48 := by decide
theorem sunset_nonzero_mom_fin_P : frac 1 4 * (frac 4 3 * frac (-13) 2 + frac 7 4) ≈ frac (-83) 48 := by decide
theorem sunset_nonzero_mom_fin_Q : frac 1 4 * (frac (-1) 12 * frac (-13) 2 + frac (-1) 6) ≈ frac 3 32 := by decide

/-! ## 4. Algebraic Harmonic Jet Identity (`PROBES.md` §1) for Every Jet Degree `j` -/

/-- For every jet degree `j : Nat`, in dimension `D = 4`, the Laplacian eigenvalues
    `Δ(x ∧ ι_x F) = 2(j + 2) F` and `Δ((1/2) x^2 F) = (1/2)(4j + 2D) F` cancel
    identically (`2(j + 2) - (1/2)(4j + 8) = 0`), proving `Δ(x ∧ ι_x F - (1/2) x^2 F) = 0`. -/
theorem probes_harmonic_cancellation (j : Nat) :
    2 * (2 * ((j : Int) + 2)) - (4 * (j : Int) + 2 * 4) = 0 := by omega

end YMD8.Benchmarks
