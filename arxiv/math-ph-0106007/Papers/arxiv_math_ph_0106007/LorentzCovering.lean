/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kim Morrison, "Classifying Spinor
   Structures", arXiv:math-ph/0106007 (v2), https://arxiv.org/abs/math-ph/0106007. Original
   paper copyright (c) 2001 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.Topology.Covering.Quotient
public import PaperLib.LinearAlgebra.CliffordAlgebra.DiracGamma
public import Papers.arxiv_math_ph_0106007.IndefiniteOrthogonalGroups
public import TauCeti.AlgebraicTopology.Sphere.SimplyConnected
public import TauCeti.Analysis.Matrix.Polar.SpecialLinear

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Basic.Complex.BigOperators
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Topology.Compactness.Compact
import PaperLib.Analysis.VortexFilament.PeriodicCurve
import TauCeti.Topology.Algebra.Matrix.SpecialLinearGroup

/-!
# The covering homomorphism `ρ : SL(2, ℂ) → SO₀(1, 3)`

This module formalizes Section 11 of the thesis: Proposition 11.1, the explicit two-to-one
covering homomorphism `ρ : SL(2, ℂ) → SO₀(1, 3)`. It also proves that `SU(2)` and `SL(2, ℂ)` are
simply connected, so that `ρ` is the universal covering of `SO₀(1, 3)` (used in Appendix A).

## The construction

Let `V` be the real vector space of self-adjoint `2 × 2` complex matrices. The group `SL(2, ℂ)`
acts on `V` by `A : M ↦ A M A*` (Eq. (11.1)). The linear isomorphism `ι : ℝ⁴ → V`,

  `ι (t, x, y, z) = (1 / √2) * !![t + z, x + i y; x - i y, t - z]`,

satisfies `‖v‖₁,₃ = 2 det (ι v)` and `t = (1 / √2) tr (ι (t, x, y, z))` (Eq. (11.2)). Since the
action preserves determinants, `ρ(A) v = ι⁻¹ (A (ι v) A*)` (Eq. (11.3)) preserves the Minkowski
form.

## Main declarations

* `Herm2`, `iota`: the space `V` and the isomorphism `ι : ℝ⁴ ≃ₗ[ℝ] V`.
* `sl2ActionHerm2`, `rhoLin`, `rhoMatrix`: the action (11.1), the linear map `ρ(A)` of
  Eq. (11.3), and its matrix in the standard basis of `ℝ⁴`.
* `rhoLorentz`: the continuous homomorphism `ρ : SL(2, ℂ) → SO₀(1, 3)`.
* `sl2RotZ`, `sl2RotY`, `sl2RotX`, `sl2BoostZ` with `rhoMatrix_sl2RotZ`, `rhoMatrix_sl2RotY`,
  `rhoMatrix_sl2BoostZ`: the explicit rotations of Eqs. (11.4a), (11.4b), (11.4c) and the boost
  along the `z` axis.
* `rhoLorentz_ker`, `rhoLorentz_surjective`, `rhoLorentz_isCoveringMap`,
  `rhoLorentz_fiber_card`: Proposition 11.1. The kernel of `ρ` is `{1, -1}`, `ρ` is surjective,
  `ρ` is a covering map, and every fibre has exactly two points.
* `su2HomeomorphSphere`, `simplyConnectedSpace_SU2`, `simplyConnectedSpace_SL2C`: `SU(2)` is
  homeomorphic to `S³`, hence `SU(2)` and `SL(2, ℂ)` are simply connected.

## Proof outline

* `ρ(A)` lies in `SO₀(1, 3)`: it preserves the Minkowski form because `det (A M A*) = det M`, its
  time-time entry is `(1 / 2) ∑ |Aᵢⱼ|² > 0` (`rhoMatrix_zero_zero`), and its determinant is `1`
  because `SL(2, ℂ)` is connected (`rhoMatrix_det`).
* Kernel: an element of the kernel fixes every `M ∈ V`. Taking `M = 1` gives `A A* = 1`, so `A`
  commutes with the matrices `!![1, 0; 0, -1]` and `!![0, 1; 1, 0]` used in the thesis, and then
  `A = ± 1`.
* Surjectivity: given `Λ ∈ SO₀(1, 3)`, a positive Hermitian `P ∈ SL(2, ℂ)` is chosen so that
  `ρ(P)` and `Λ` have the same first column. Then `ρ(P)⁻¹ Λ` is a spatial rotation, which is a
  product `R_z(φ) R_y(θ) R_z(ψ)` of the rotations of Eqs. (11.4a) and (11.4b).
* Covering map: `ρ` is a closed map (`rhoLorentz_isClosedMap`), hence a quotient map, and a
  surjective quotient homomorphism with discrete kernel is a covering map.
-/

public section

noncomputable section

open Complex Matrix Set Topology Filter
open scoped MatrixGroups Real

namespace Papers.arxiv_math_ph_0106007

/-! ### The isomorphism `ι : ℝ⁴ → V` -/

/-- The real vector space `V` of self-adjoint `2 × 2` complex matrices (Section 11). -/
abbrev Herm2 : Type := selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ)

/-- The underlying matrix of the isomorphism `ι : ℝ⁴ → V` of Section 11:
`ι (t, x, y, z) = (1 / √2) * !![t + z, x + i y; x - i y, t - z]`. -/
@[expose] def iotaFun (v : Fin 4 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ((Real.sqrt 2 : ℂ)⁻¹) •
    !![(v 0 + v 3 : ℂ), (v 1 : ℂ) + (v 2 : ℂ) * I;
       (v 1 : ℂ) - (v 2 : ℂ) * I, (v 0 - v 3 : ℂ)]

/-- The matrix `ι v` is self-adjoint. -/
theorem iotaFun_isHermitian (v : Fin 4 → ℝ) : (iotaFun v).IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [iotaFun, Matrix.conjTranspose_apply, Complex.conj_ofReal, sub_eq_add_neg]

/-- The inverse of `ι`, reading `(t, x, y, z)` off a self-adjoint `2 × 2` matrix. -/
def iotaInvFun (M : Matrix (Fin 2) (Fin 2) ℂ) : Fin 4 → ℝ :=
  ![(Real.sqrt 2 / 2) * (M 0 0 + M 1 1).re,
    (Real.sqrt 2 / 2) * (M 0 1 + M 1 0).re,
    (Real.sqrt 2 / 2) * (M 0 1 - M 1 0).im,
    (Real.sqrt 2 / 2) * (M 0 0 - M 1 1).re]

/-- `√2 ≠ 0` in `ℂ`. -/
private lemma sqrtTwo_ne_zero : (Real.sqrt 2 : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr two_pos).ne'

/-- `(√2)² = 2` in `ℂ`. -/
private lemma sqrtTwo_sq : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt zero_le_two, Complex.ofReal_ofNat]

/-- `iotaInvFun` is a left inverse of `iotaFun`. -/
theorem iotaInvFun_iotaFun (v : Fin 4 → ℝ) : iotaInvFun (iotaFun v) = v := by
  funext i
  have hne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  fin_cases i <;>
    simp [iotaInvFun, iotaFun] <;>
    field_simp <;> rw [hsq] <;> ring

/-- `iotaInvFun` is a right inverse of `iotaFun` on self-adjoint matrices. -/
theorem iotaFun_iotaInvFun {M : Matrix (Fin 2) (Fin 2) ℂ} (hM : M.IsHermitian) :
    iotaFun (iotaInvFun M) = M := by
  -- The diagonal entries are real and the off-diagonal entries are conjugate.
  have h00 : ((M 0 0).re : ℂ) = M 0 0 := Complex.conj_eq_iff_re.mp (hM.apply 0 0)
  have h11 : ((M 1 1).re : ℂ) = M 1 1 := Complex.conj_eq_iff_re.mp (hM.apply 1 1)
  have h10 : M 1 0 = star (M 0 1) := (hM.apply 1 0).symm
  have hsc : (Real.sqrt 2 : ℂ)⁻¹ * ((Real.sqrt 2 / 2 : ℝ) : ℂ) = 1 / 2 := by
    push_cast; field_simp [sqrtTwo_ne_zero]
  have hadd01 : (((M 0 1 + M 1 0).re : ℝ) : ℂ) = 2 * ((M 0 1).re : ℂ) := by
    rw [h10, Complex.add_re, Complex.star_def, Complex.conj_re, Complex.ofReal_add]; ring
  have hsub01 : (((M 0 1 - M 1 0).im : ℝ) : ℂ) = 2 * ((M 0 1).im : ℂ) := by
    rw [h10, Complex.sub_im, Complex.star_def, Complex.conj_im, Complex.ofReal_sub,
      Complex.ofReal_neg]; ring
  have hconj01 : ((M 0 1).re : ℂ) - (M 0 1).im * I = M 1 0 := by
    rw [h10]; apply Complex.ext <;> simp
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, iotaFun, iotaInvFun, Matrix.smul_apply, smul_eq_mul,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, Complex.ofReal_mul]
  · simp only [Complex.add_re, Complex.sub_re, Complex.ofReal_add, Complex.ofReal_sub]
    linear_combination (2 * ((M 0 0).re : ℂ)) * hsc + h00
  · rw [hadd01, hsub01]
    linear_combination (2 * (((M 0 1).re : ℂ) + (M 0 1).im * I)) * hsc +
      Complex.re_add_im (M 0 1)
  · rw [hadd01, hsub01]
    linear_combination (2 * (((M 0 1).re : ℂ) - (M 0 1).im * I)) * hsc + hconj01
  · simp only [Complex.add_re, Complex.sub_re, Complex.ofReal_add, Complex.ofReal_sub]
    linear_combination (2 * ((M 1 1).re : ℂ)) * hsc + h11

/-- The linear isomorphism `ι : ℝ⁴ ≃ₗ[ℝ] V` of Section 11. -/
@[expose] def iota : (Fin 4 → ℝ) ≃ₗ[ℝ] Herm2 where
  toFun v := ⟨iotaFun v, iotaFun_isHermitian v⟩
  map_add' u v := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [iotaFun, Pi.add_apply] <;> ring
  map_smul' c v := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [iotaFun, Pi.smul_apply, Complex.real_smul] <;> ring
  invFun M := iotaInvFun M.val
  left_inv v := iotaInvFun_iotaFun v
  right_inv M := Subtype.ext (iotaFun_iotaInvFun M.property)

/-- The matrix `√2 * ι v`, without the normalizing scalar. -/
private def iotaRaw (v : Fin 4 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(v 0 + v 3 : ℂ), (v 1 : ℂ) + (v 2 : ℂ) * I;
     (v 1 : ℂ) - (v 2 : ℂ) * I, (v 0 - v 3 : ℂ)]

/-- `ι v = (1 / √2) * iotaRaw v`. -/
private lemma iota_val (v : Fin 4 → ℝ) : (iota v).val = (Real.sqrt 2 : ℂ)⁻¹ • iotaRaw v :=
  rfl

/-- `ι (1, 0, 0, 0) = (1 / √2) * 1`. -/
private lemma iota_single_zero :
    (iota (Pi.single 0 1)).val = (Real.sqrt 2 : ℂ)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [iota, iotaFun]

/-- Section 11: the Minkowski norm is twice the determinant, `‖v‖₁,₃ = 2 det (ι v)`. -/
theorem minkowskiSq_eq_two_det_iota (v : Fin 4 → ℝ) :
    (minkowskiSq v : ℂ) = 2 * (iota v).val.det := by
  rw [minkowskiSq_eq]
  simp only [iota, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, iotaFun,
    Matrix.det_fin_two, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  push_cast
  field_simp [sqrtTwo_ne_zero]
  rw [sqrtTwo_sq]
  ring_nf
  rw [Complex.I_sq]
  ring

/-- Eq. (11.2): `t = (1 / √2) tr (ι (t, x, y, z))`. -/
theorem t_component_eq_trace_iota (v : Fin 4 → ℝ) :
    (v 0 : ℂ) = (Real.sqrt 2 : ℂ)⁻¹ * (iota v).val.trace := by
  simp only [iota, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, iotaFun,
    Matrix.trace_fin_two, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  field_simp [sqrtTwo_ne_zero]
  rw [sqrtTwo_sq]
  ring

/-! ### The action of `SL(2, ℂ)` on `V` and the linear maps `ρ(A)` -/

/-- Eq. (11.1): the representation of `SL(2, ℂ)` on `V` given by `A : M ↦ A M A*`. -/
@[expose] def sl2ActionHerm2 (A : SL(2, ℂ)) : Herm2 →ₗ[ℝ] Herm2 where
  toFun M := ⟨A.val * M.val * A.valᴴ, by
    -- Unfold `selfAdjoint` membership via conjugate transpose.
    change (A.val * M.val * A.valᴴ)ᴴ = _
    have hM : M.valᴴ = M.val := M.property
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hM, Matrix.mul_assoc]⟩
  map_add' M N := by
    ext i j
    simp [Matrix.mul_add, Matrix.add_mul]
  map_smul' c M := by
    ext i j
    simp

/-- Eq. (11.3): the linear map `ρ(A) : ℝ⁴ → ℝ⁴`, `ρ(A) v = ι⁻¹ (A (ι v) A*)`. -/
@[expose] def rhoLin (A : SL(2, ℂ)) : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) :=
  iota.symm.toLinearMap.comp ((sl2ActionHerm2 A).comp iota.toLinearMap)

/-- The `4 × 4` real matrix of `ρ(A)` in the standard basis of `ℝ⁴`. -/
def rhoMatrix (A : SL(2, ℂ)) : Matrix (Fin 4) (Fin 4) ℝ :=
  LinearMap.toMatrix' (rhoLin A)

/-- The matrix `rhoMatrix A` acts on vectors as the linear map `rhoLin A`. -/
theorem rhoMatrix_mulVec (A : SL(2, ℂ)) (v : Fin 4 → ℝ) :
    (rhoMatrix A).mulVec v = rhoLin A v :=
  LinearMap.toMatrix'_mulVec (rhoLin A) v

/-- The entries of `rhoMatrix A` are the coordinates of the images of the basis vectors. -/
theorem rhoMatrix_apply (A : SL(2, ℂ)) (i j : Fin 4) :
    rhoMatrix A i j = rhoLin A (Pi.single j 1) i := by
  rw [← rhoMatrix_mulVec, Matrix.mulVec_single_one]
  rfl

/-- Eq. (11.3) read through `ι`: `ι (ρ(A) v) = A (ι v) A*`. -/
theorem iota_rhoLin (A : SL(2, ℂ)) (v : Fin 4 → ℝ) :
    (iota (rhoLin A v)).val = A.val * (iota v).val * A.valᴴ := by
  simp [rhoLin, sl2ActionHerm2]

/-- `ρ(1)` is the identity. -/
theorem rhoLin_one : rhoLin 1 = LinearMap.id := by
  refine LinearMap.ext fun v ↦ ?_
  simp [rhoLin, sl2ActionHerm2]

/-- `ρ(A B) = ρ(A) ∘ ρ(B)`. -/
theorem rhoLin_mul (A B : SL(2, ℂ)) :
    rhoLin (A * B) = (rhoLin A).comp (rhoLin B) := by
  refine LinearMap.ext fun v ↦ iota.injective (Subtype.ext ?_)
  rw [LinearMap.comp_apply, iota_rhoLin, iota_rhoLin, iota_rhoLin,
    Matrix.SpecialLinearGroup.coe_mul, Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

/-- `ρ(-A) = ρ(A)`, since `(-A) M (-A)* = A M A*`. -/
private lemma rhoLin_neg (A : SL(2, ℂ)) : rhoLin (-A) = rhoLin A := by
  ext v k
  simp [rhoLin, sl2ActionHerm2]

/-- The matrix of `ρ(1)` is the identity matrix. -/
theorem rhoMatrix_one : rhoMatrix 1 = 1 := by
  rw [rhoMatrix, rhoLin_one, LinearMap.toMatrix'_id]

/-- `ρ` is multiplicative on matrices: `ρ(A B) = ρ(A) ρ(B)`. -/
theorem rhoMatrix_mul (A B : SL(2, ℂ)) :
    rhoMatrix (A * B) = rhoMatrix A * rhoMatrix B := by
  rw [rhoMatrix, rhoLin_mul, LinearMap.toMatrix'_comp, rhoMatrix, rhoMatrix]

/-! ### `ρ(A)` lies in `SO₀(1, 3)` -/

/-- `ρ(A)` preserves the Minkowski norm, because `det (A M A*) = det M` for `A ∈ SL(2, ℂ)`. -/
theorem rhoMatrix_preserves_minkowskiSq (A : SL(2, ℂ)) (v : Fin 4 → ℝ) :
    minkowskiSq ((rhoMatrix A).mulVec v) = minkowskiSq v := by
  apply Complex.ofReal_injective
  rw [minkowskiSq_eq_two_det_iota, minkowskiSq_eq_two_det_iota, rhoMatrix_mulVec, iota_rhoLin,
    Matrix.det_mul, Matrix.det_mul, Matrix.det_conjTranspose, A.property]
  simp

/-- `ρ(A) ∈ O(1, 3)`: the matrix `ρ(A)` preserves the Minkowski form `η`. -/
theorem rhoMatrix_mem_eta (A : SL(2, ℂ)) :
    (rhoMatrix A)ᵀ * etaMatrix 1 3 * rhoMatrix A = etaMatrix 1 3 :=
  (etaForm_one_three_preserved_iff (rhoMatrix A)).mpr (rhoMatrix_preserves_minkowskiSq A)

/-- The time-time entry of `ρ(A)` is half the squared Frobenius norm of `A`:
`ρ(A)₀₀ = (1 / 2) ∑ᵢⱼ |Aᵢⱼ|²`. This follows from Eq. (11.2) and is used both to show that `ρ(A)`
is orthochronous and to show that `ρ` is a closed map. -/
theorem rhoMatrix_zero_zero (A : SL(2, ℂ)) :
    rhoMatrix A 0 0 =
      (1 / 2 : ℝ) * (Complex.normSq (A 0 0) + Complex.normSq (A 0 1) +
        Complex.normSq (A 1 0) + Complex.normSq (A 1 1)) := by
  have hsq : ((Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹) = (1 / 2 : ℂ) := by
    rw [← mul_inv, ← sq, sqrtTwo_sq, one_div]
  have htr : (A.val * A.valᴴ).trace =
      ((Complex.normSq (A 0 0) + Complex.normSq (A 0 1) +
        Complex.normSq (A 1 0) + Complex.normSq (A 1 1) : ℝ) : ℂ) := by
    simp only [Matrix.trace_fin_two, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fin.sum_univ_two, star_def, Complex.mul_conj]
    push_cast
    ring
  -- Apply Eq. (11.2) to `ρ(A) (1, 0, 0, 0)`, whose image under `ι` is `(1 / √2) A A*`.
  have ht := t_component_eq_trace_iota (rhoLin A (Pi.single 0 1))
  rw [iota_rhoLin, iota_single_zero, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
    Matrix.trace_smul, smul_eq_mul, ← mul_assoc, hsq, htr, ← rhoMatrix_apply] at ht
  apply Complex.ofReal_injective
  simpa using ht

/-- `ρ(A)` is orthochronous: its time-time entry is positive. -/
theorem rhoMatrix_zero_zero_pos (A : SL(2, ℂ)) :
    0 < rhoMatrix A 0 0 := by
  rw [rhoMatrix_zero_zero]
  have hdet := A.property
  rw [Matrix.det_fin_two] at hdet
  have hne : A 0 0 ≠ 0 ∨ A 0 1 ≠ 0 := by
    by_contra h
    push Not at h
    rw [h.left, h.right] at hdet
    norm_num at hdet
  rcases hne with h0 | h1
  · have := Complex.normSq_pos.mpr h0
    linarith [Complex.normSq_nonneg (A 0 1), Complex.normSq_nonneg (A 1 0),
      Complex.normSq_nonneg (A 1 1)]
  · have := Complex.normSq_pos.mpr h1
    linarith [Complex.normSq_nonneg (A 0 0), Complex.normSq_nonneg (A 1 0),
      Complex.normSq_nonneg (A 1 1)]

/-- The map `A ↦ ρ(A)` is continuous. -/
theorem continuous_rhoMatrix : Continuous rhoMatrix := by
  refine continuous_matrix fun i j ↦ ?_
  simp_rw [rhoMatrix_apply]
  have hfun : Continuous fun A : SL(2, ℂ) ↦ A.val * (iota (Pi.single j 1)).val * A.valᴴ := by
    have hval : Continuous fun A : SL(2, ℂ) ↦ A.val := continuous_subtype_val
    exact (hval.mul continuous_const).mul (hval.matrix_conjTranspose)
  have hinv : Continuous (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ iotaInvFun M i) := by
    fin_cases i <;> simp only [iotaInvFun] <;> fun_prop
  exact hinv.comp hfun

/-! ### `SU(2)` and `SL(2, ℂ)` are simply connected -/

/-- A point `x` of `ℂ²` lies on the unit sphere exactly when `|x₀|² + |x₁|² = 1`. -/
private lemma mem_sphere_iff_normSq (x : EuclideanSpace ℂ (Fin 2)) :
    x ∈ Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 ↔
      Complex.normSq (x 0) + Complex.normSq (x 1) = 1 := by
  rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg x) zero_le_one, one_pow,
    EuclideanSpace.norm_sq_eq]
  simp only [Fin.sum_univ_two, Complex.sq_norm]

/-- The first row of a matrix in `SU(2)` is a unit vector. -/
private lemma su2_row_normSq (U : Matrix.specialUnitaryGroup (Fin 2) ℂ) :
    Complex.normSq (U.val 0 0) + Complex.normSq (U.val 0 1) = 1 := by
  have h00 := congrFun (congrFun (Matrix.mem_unitaryGroup_iff.mp U.property.left) 0) 0
  simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
    Fin.sum_univ_two, Matrix.one_apply_eq, star_def, Complex.mul_conj] at h00
  exact_mod_cast h00

/-- For `|a|² + |b|² = 1` the matrix `!![a, b; -b̄, ā]` lies in `SU(2)`. -/
private lemma su2_mk_mem {a b : ℂ} (h : Complex.normSq a + Complex.normSq b = 1) :
    !![a, b; -star b, star a] ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  have hC : (Complex.normSq a : ℂ) + (Complex.normSq b : ℂ) = 1 := by exact_mod_cast h
  rw [Matrix.mem_specialUnitaryGroup_iff]
  refine ⟨Matrix.mem_unitaryGroup_iff.mpr ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j
    · simpa [Matrix.mul_apply, Fin.sum_univ_two, Complex.mul_conj] using hC
    · simp [Matrix.mul_apply, Fin.sum_univ_two, mul_comm]
    · simp [Matrix.mul_apply, Fin.sum_univ_two, mul_comm]
    · simpa [Matrix.mul_apply, Fin.sum_univ_two, Complex.conj_mul', ← Complex.ofReal_pow,
        Complex.sq_norm, add_comm] using hC
  · rw [Matrix.det_fin_two_of, Complex.star_def, mul_neg, sub_neg_eq_add, Complex.mul_conj,
      Complex.mul_conj]
    exact hC

/-- Every matrix in `SU(2)` has the form `!![a, b; -b̄, ā]`. -/
private lemma su2_eq_mk (U : Matrix.specialUnitaryGroup (Fin 2) ℂ) :
    !![U.val 0 0, U.val 0 1; -star (U.val 0 1), star (U.val 0 0)] = U.val := by
  have hU := Matrix.mem_unitaryGroup_iff.mp U.property.left
  have hdet : U.val.det = 1 := U.property.right
  rw [Matrix.det_fin_two] at hdet
  have h00 := congrFun (congrFun hU 0) 0
  have h01 := congrFun (congrFun hU 0) 1
  simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
    Fin.sum_univ_two, Matrix.one_apply_eq, Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
    star_def] at h00 h01
  have h2c := congrArg (starRingEnd ℂ) h01
  simp only [map_add, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply, map_zero] at h2c
  have h10 : U.val 1 0 = -(starRingEnd ℂ) (U.val 0 1) := by
    linear_combination -(starRingEnd ℂ) (U.val 0 1) * hdet + U.val 0 0 * h2c - U.val 1 0 * h00
  have h11 : U.val 1 1 = (starRingEnd ℂ) (U.val 0 0) := by
    linear_combination (starRingEnd ℂ) (U.val 0 0) * hdet + U.val 0 1 * h2c - U.val 1 1 * h00
  ext i j
  fin_cases i <;> fin_cases j <;> simp [h10, h11]

/-- The homeomorphism `SU(2) ≃ₜ S³ ⊂ ℂ²` sending a matrix to its first row. It is used to show
that `SU(2)` is connected and that `π₁(SU(2)) = 1`. -/
def su2HomeomorphSphere :
    Matrix.specialUnitaryGroup (Fin 2) ℂ ≃ₜ
      Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 where
  toFun U := ⟨WithLp.toLp 2 ![U.val 0 0, U.val 0 1],
    (mem_sphere_iff_normSq _).mpr (su2_row_normSq U)⟩
  invFun x := ⟨!![x.val 0, x.val 1; -star (x.val 1), star (x.val 0)],
    su2_mk_mem ((mem_sphere_iff_normSq x.val).mp x.property)⟩
  left_inv U := Subtype.ext (su2_eq_mk U)
  right_inv x := by
    ext i
    fin_cases i <;> simp
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
    fin_cases i
    · exact (continuous_apply_apply 0 0).comp continuous_subtype_val
    · exact (continuous_apply_apply 0 1).comp continuous_subtype_val
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    refine continuous_matrix fun i j ↦ ?_
    have h0 : Continuous fun x : Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 ↦ x.val 0 :=
      (PiLp.continuous_apply 2 _ 0).comp continuous_subtype_val
    have h1 : Continuous fun x : Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 ↦ x.val 1 :=
      (PiLp.continuous_apply 2 _ 1).comp continuous_subtype_val
    fin_cases i <;> fin_cases j
    · exact h0
    · exact h1
    · exact (continuous_star.comp h1).neg
    · exact continuous_star.comp h0

/-- `SU(2)` is simply connected, since `SU(2) ≃ₜ S³`. -/
instance simplyConnectedSpace_SU2 :
    SimplyConnectedSpace (Matrix.specialUnitaryGroup (Fin 2) ℂ) := by
  have : SimplyConnectedSpace (Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :=
    TauCeti.simplyConnectedSpace_sphere_euclideanSpace_complex (k := 1) (by omega)
  exact su2HomeomorphSphere.toHomotopyEquiv.simplyConnectedSpace

/-- `SL(2, ℂ)` is simply connected, by the polar deformation retraction onto `SU(2)`. -/
instance simplyConnectedSpace_SL2C :
    SimplyConnectedSpace SL(2, ℂ) :=
  (Matrix.SpecialLinearGroup.polarHomotopyEquiv (Fin 2) ℂ).symm.simplyConnectedSpace

/-! ### The homomorphism `ρ : SL(2, ℂ) → SO₀(1, 3)` -/

/-- `det η = -1` in signature `(1, 3)`. -/
private lemma etaMatrix_one_three_det : (etaMatrix 1 3).det = -1 := by
  simp only [etaMatrix, Matrix.det_diagonal, Fin.prod_univ_succ, Fin.prod_univ_zero, etaDiag]
  norm_num

/-- `det ρ(A) = 1`: the determinant is `± 1` because `ρ(A) ∈ O(1, 3)`, it is continuous in `A`,
it equals `1` at `A = 1`, and `SL(2, ℂ)` is connected. -/
theorem rhoMatrix_det (A : SL(2, ℂ)) :
    (rhoMatrix A).det = 1 := by
  have hsq : ∀ B : SL(2, ℂ), (rhoMatrix B).det ^ 2 = 1 := by
    intro B
    have h := congrArg Matrix.det (rhoMatrix_mem_eta B)
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, etaMatrix_one_three_det] at h
    nlinarith
  have hcont : Continuous fun B : SL(2, ℂ) ↦ (rhoMatrix B).det :=
    continuous_id.matrix_det.comp continuous_rhoMatrix
  exact isPreconnected_univ.eq_of_sq_eq (g := fun _ ↦ (1 : ℝ)) hcont.continuousOn
    continuousOn_const (fun B _ ↦ by simp only [Pi.pow_apply, hsq B, one_pow])
    (fun _ ↦ one_ne_zero) (Set.mem_univ 1) (by simp only [rhoMatrix_one, Matrix.det_one])
    (Set.mem_univ A)

/-- The continuous group homomorphism `ρ : SL(2, ℂ) → SO₀(1, 3)` of Proposition 11.1. -/
def rhoLorentz : SL(2, ℂ) →ₜ* LorentzSO0 where
  toFun A := ⟨⟨rhoMatrix A, rhoMatrix_det A⟩,
    mem_lorentzSO0_iff.mpr ⟨rhoMatrix_mem_eta A, rhoMatrix_zero_zero_pos A⟩⟩
  map_one' := Subtype.ext (Subtype.ext rhoMatrix_one)
  map_mul' A B := Subtype.ext (Subtype.ext (rhoMatrix_mul A B))
  continuous_toFun :=
    Continuous.subtype_mk (Continuous.subtype_mk continuous_rhoMatrix _) _

/-- The underlying matrix of `ρ(A)` is `rhoMatrix A`. -/
@[simp]
theorem coe_rhoLorentz (A : SL(2, ℂ)) :
    (rhoLorentz A).val.val = rhoMatrix A := by
  rfl

/-- `ρ(-A) = ρ(A)`. -/
theorem rhoLorentz_neg (A : SL(2, ℂ)) : rhoLorentz (-A) = rhoLorentz A :=
  Subtype.ext (Subtype.ext (congrArg LinearMap.toMatrix' (rhoLin_neg A)))

/-! ### Explicit rotations and boosts (Eqs. (11.4a), (11.4b), (11.4c)) -/

/-- `cos² (θ/2) + sin² (θ/2) = 1`, as an identity in `ℂ`. -/
private lemma cos_sq_add_sin_sq_half (θ : ℝ) :
    (Real.cos (θ / 2) : ℂ) ^ 2 + (Real.sin (θ / 2) : ℂ) ^ 2 = 1 := by
  exact_mod_cast Real.cos_sq_add_sin_sq (θ / 2)

/-- The complex conjugate of `e^{iθ/2}` is `e^{-iθ/2}`. -/
private lemma conj_exp_I_mul_half (θ : ℝ) :
    (starRingEnd ℂ) (Complex.exp (I * (θ / 2))) = Complex.exp (-(I * (θ / 2))) := by
  rw [← Complex.exp_conj]; simp [Complex.conj_ofReal, map_ofNat]

/-- The complex conjugate of `e^{-iθ/2}` is `e^{iθ/2}`. -/
private lemma conj_exp_neg_I_mul_half (θ : ℝ) :
    (starRingEnd ℂ) (Complex.exp (-(I * (θ / 2)))) = Complex.exp (I * (θ / 2)) := by
  rw [← Complex.exp_conj]; simp [Complex.conj_ofReal, map_ofNat]

/-- Eq. (11.4a): the element `diag(e^{iθ/2}, e^{-iθ/2})` of `SU(2)`, which `ρ` sends to the
rotation by `θ` about the `z` axis (`rhoMatrix_sl2RotZ`). -/
def sl2RotZ (θ : ℝ) : SL(2, ℂ) :=
  ⟨!![Complex.exp (I * (θ / 2)), 0; 0, Complex.exp (-(I * (θ / 2)))], by
    simp [Matrix.det_fin_two, ← Complex.exp_add]⟩

/-- The underlying matrix of `sl2RotZ θ`. -/
theorem sl2RotZ_val (θ : ℝ) :
    (sl2RotZ θ).val = !![Complex.exp (I * (θ / 2)), 0; 0, Complex.exp (-(I * (θ / 2)))] := by
  rfl

/-- Eq. (11.4b): the element `!![cos (θ/2), -sin (θ/2); sin (θ/2), cos (θ/2)]` of `SU(2)`, which
`ρ` sends to the rotation by `θ` about the `y` axis (`rhoMatrix_sl2RotY`). -/
def sl2RotY (θ : ℝ) : SL(2, ℂ) :=
  ⟨!![(Real.cos (θ / 2) : ℂ), -(Real.sin (θ / 2) : ℂ);
      (Real.sin (θ / 2) : ℂ), (Real.cos (θ / 2) : ℂ)], by
    simp only [Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination cos_sq_add_sin_sq_half θ⟩

/-- Eq. (11.4c): the element `!![cos (θ/2), i sin (θ/2); i sin (θ/2), cos (θ/2)]` of `SU(2)`,
which `ρ` sends to a rotation by `θ` about the `x` axis. -/
def sl2RotX (θ : ℝ) : SL(2, ℂ) :=
  ⟨!![(Real.cos (θ / 2) : ℂ), I * (Real.sin (θ / 2) : ℂ);
      I * (Real.sin (θ / 2) : ℂ), (Real.cos (θ / 2) : ℂ)], by
    simp only [Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination cos_sq_add_sin_sq_half θ - (Real.sin (θ / 2) : ℂ) ^ 2 * Complex.I_mul_I⟩

/-- Section 11: the element `diag(e^{k/2}, e^{-k/2})` of `SL(2, ℂ)`, which `ρ` sends to the boost
with rapidity `k` along the `z` axis (`rhoMatrix_sl2BoostZ`). -/
def sl2BoostZ (k : ℝ) : SL(2, ℂ) :=
  ⟨!![(Real.exp (k / 2) : ℂ), 0; 0, (Real.exp (-(k / 2)) : ℂ)], by
    simp only [Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      mul_zero, sub_zero]
    norm_cast
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]⟩

/-- The matrix of Eq. (11.4a) is special unitary. -/
theorem sl2RotZ_mem_SU2 (θ : ℝ) :
    (sl2RotZ θ).val ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_specialUnitaryGroup_iff]
  refine ⟨Matrix.mem_unitaryGroup_iff.mpr ?_, (sl2RotZ θ).property⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sl2RotZ, Matrix.mul_apply, Fin.sum_univ_two, conj_exp_I_mul_half,
      conj_exp_neg_I_mul_half, ← Complex.exp_add]

/-- The matrix of Eq. (11.4b) is special unitary. -/
theorem sl2RotY_mem_SU2 (θ : ℝ) :
    (sl2RotY θ).val ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_specialUnitaryGroup_iff]
  refine ⟨Matrix.mem_unitaryGroup_iff.mpr ?_, (sl2RotY θ).property⟩
  ext i j
  have hcs := cos_sq_add_sin_sq_half θ
  dsimp only [sl2RotY]
  generalize Real.cos (θ / 2) = c at hcs ⊢
  generalize Real.sin (θ / 2) = s at hcs ⊢
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  · linear_combination hcs
  · ring
  · ring
  · linear_combination hcs

/-- Criterion for computing `ρ(A)` column by column: `rhoMatrix A = M` exactly when
`A (√2 ι eⱼ) A* = √2 ι (M eⱼ)` for each standard basis vector `eⱼ`. -/
private lemma rhoMatrix_eq_iff (A : SL(2, ℂ)) (M : Matrix (Fin 4) (Fin 4) ℝ) :
    rhoMatrix A = M ↔
      ∀ j : Fin 4, A.val * iotaRaw (Pi.single j 1) * A.valᴴ = iotaRaw (M.col j) := by
  have hcol : ∀ j, rhoLin A (Pi.single j 1) = M.col j ↔
      A.val * iotaRaw (Pi.single j 1) * A.valᴴ = iotaRaw (M.col j) := by
    intro j
    rw [← iota.injective.eq_iff, Subtype.ext_iff, iota_rhoLin, iota_val, iota_val,
      Matrix.mul_smul, Matrix.smul_mul]
    exact (smul_right_injective _ (inv_ne_zero sqrtTwo_ne_zero)).eq_iff
  simp only [← hcol]
  constructor
  · rintro rfl j
    ext i
    exact (rhoMatrix_apply A i j).symm
  · intro h
    ext i j
    rw [rhoMatrix_apply, h]
    rfl

/-- Eq. (11.4a): `ρ` sends `diag(e^{iθ/2}, e^{-iθ/2})` to the rotation by `θ` about the
`z` axis. -/
theorem rhoMatrix_sl2RotZ (θ : ℝ) :
    rhoMatrix (sl2RotZ θ) =
      !![1, 0, 0, 0;
         0, Real.cos θ, -Real.sin θ, 0;
         0, Real.sin θ, Real.cos θ, 0;
         0, 0, 0, 1] := by
  rw [rhoMatrix_eq_iff]
  have hstar1 := conj_exp_I_mul_half θ
  have hstar2 := conj_exp_neg_I_mul_half θ
  have he1 : Complex.exp (I * (θ / 2)) * Complex.exp (I * (θ / 2)) =
      (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * I := by
    have harg : I * ((θ : ℂ) / 2) + I * ((θ : ℂ) / 2) = (θ : ℂ) * I := by ring
    rw [← Complex.exp_add, harg, Complex.exp_mul_I]
    simp [Complex.ofReal_cos, Complex.ofReal_sin]
  have he2 : Complex.exp (-(I * (θ / 2))) * Complex.exp (-(I * (θ / 2))) =
      (Real.cos θ : ℂ) - (Real.sin θ : ℂ) * I := by
    have harg : -(I * ((θ : ℂ) / 2)) + -(I * ((θ : ℂ) / 2)) = ((-θ : ℝ) : ℂ) * I := by
      push_cast; ring
    rw [← Complex.exp_add, harg, Complex.exp_mul_I]
    simp [Complex.ofReal_cos, Complex.ofReal_sin, sub_eq_add_neg]
  have he12 : Complex.exp (I * (θ / 2)) * Complex.exp (-(I * (θ / 2))) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have hI2 : (I : ℂ) ^ 2 = -1 := Complex.I_sq
  intro j
  ext r c
  dsimp only [sl2RotZ]
  generalize Complex.exp (I * (θ / 2)) = e at hstar1 hstar2 he1 he12 ⊢
  generalize Complex.exp (-(I * (θ / 2))) = e' at hstar1 hstar2 he2 he12 ⊢
  generalize Real.cos θ = ct at he1 he2 ⊢
  generalize Real.sin θ = st at he1 he2 ⊢
  fin_cases j <;> fin_cases r <;> fin_cases c <;>
    simp [iotaRaw, Matrix.mul_apply, Fin.sum_univ_two, hstar1, hstar2] <;>
    grind

/-- Eq. (11.4b): `ρ` sends `!![cos (θ/2), -sin (θ/2); sin (θ/2), cos (θ/2)]` to the rotation by
`θ` about the `y` axis. -/
theorem rhoMatrix_sl2RotY (θ : ℝ) :
    rhoMatrix (sl2RotY θ) =
      !![1, 0, 0, 0;
         0, Real.cos θ, 0, Real.sin θ;
         0, 0, 1, 0;
         0, -Real.sin θ, 0, Real.cos θ] := by
  rw [rhoMatrix_eq_iff]
  have hcos : (Real.cos θ : ℂ) = (Real.cos (θ / 2) : ℂ) ^ 2 - (Real.sin (θ / 2) : ℂ) ^ 2 := by
    have := Real.cos_two_mul' (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring] at this
    exact_mod_cast this
  have hsin : (Real.sin θ : ℂ) = 2 * (Real.sin (θ / 2) : ℂ) * (Real.cos (θ / 2) : ℂ) := by
    have := Real.sin_two_mul (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring] at this
    exact_mod_cast this
  have hcs := cos_sq_add_sin_sq_half θ
  intro j
  ext r c
  dsimp only [sl2RotY]
  generalize Real.cos (θ / 2) = c2 at hcos hsin hcs ⊢
  generalize Real.sin (θ / 2) = s2 at hcos hsin hcs ⊢
  generalize Real.cos θ = ct at hcos ⊢
  generalize Real.sin θ = st at hsin ⊢
  fin_cases j <;> fin_cases r <;> fin_cases c <;>
    simp [iotaRaw, Matrix.mul_apply, Fin.sum_univ_two, hcos, hsin] <;>
    grind

/-- Section 11: `ρ` sends `diag(e^{k/2}, e^{-k/2})` to the boost with rapidity `k` along the
`z` axis. -/
theorem rhoMatrix_sl2BoostZ (k : ℝ) :
    rhoMatrix (sl2BoostZ k) =
      !![Real.cosh k, 0, 0, Real.sinh k;
         0, 1, 0, 0;
         0, 0, 1, 0;
         Real.sinh k, 0, 0, Real.cosh k] := by
  rw [rhoMatrix_eq_iff]
  have hexp1 : (Real.exp (k / 2) : ℂ) * (Real.exp (k / 2) : ℂ) = (Real.exp k : ℂ) := by
    exact_mod_cast (by rw [← Real.exp_add]; congr 1; ring :
      Real.exp (k / 2) * Real.exp (k / 2) = Real.exp k)
  have hexp2 : (Real.exp (-(k / 2)) : ℂ) * (Real.exp (-(k / 2)) : ℂ) = (Real.exp (-k) : ℂ) := by
    exact_mod_cast (by rw [← Real.exp_add]; congr 1; ring :
      Real.exp (-(k / 2)) * Real.exp (-(k / 2)) = Real.exp (-k))
  have hexp12 : (Real.exp (k / 2) : ℂ) * (Real.exp (-(k / 2)) : ℂ) = 1 := by
    exact_mod_cast (by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] :
      Real.exp (k / 2) * Real.exp (-(k / 2)) = 1)
  have hcosh : (Real.cosh k : ℂ) = ((Real.exp k : ℂ) + (Real.exp (-k) : ℂ)) / 2 := by
    exact_mod_cast Real.cosh_eq k
  have hsinh : (Real.sinh k : ℂ) = ((Real.exp k : ℂ) - (Real.exp (-k) : ℂ)) / 2 := by
    exact_mod_cast Real.sinh_eq k
  intro j
  ext r c
  dsimp only [sl2BoostZ]
  generalize Real.exp (k / 2) = ep at hexp1 hexp12 ⊢
  generalize Real.exp (-(k / 2)) = em at hexp2 hexp12 ⊢
  generalize Real.exp k = ek at hexp1 hcosh hsinh ⊢
  generalize Real.exp (-k) = emk at hexp2 hcosh hsinh ⊢
  generalize Real.cosh k = ch at hcosh ⊢
  generalize Real.sinh k = sh at hsinh ⊢
  fin_cases j <;> fin_cases r <;> fin_cases c <;>
    simp [iotaRaw, Matrix.mul_apply, Fin.sum_univ_two, hcosh, hsinh] <;>
    grind

/-! ### The kernel of `ρ` -/

/-- If `A A* = 1` and `A M A* = M`, then `A` commutes with `M`. -/
private lemma mul_comm_of_conj_eq {A M : Matrix (Fin 2) (Fin 2) ℂ} (hA : A * Aᴴ = 1)
    (h : A * M * Aᴴ = M) : A * M = M * A :=
  calc A * M = A * M * (Aᴴ * A) := by rw [mul_eq_one_comm.mp hA, Matrix.mul_one]
    _ = A * M * Aᴴ * A := (Matrix.mul_assoc _ _ _).symm
    _ = M * A := by rw [h]

/-- A matrix in `SL(2, ℂ)` commuting with `!![1, 0; 0, -1]` and `!![0, 1; 1, 0]` is `± 1`. -/
private lemma sl2_eq_one_or_neg_one_of_commute (A : SL(2, ℂ))
    (hZ : A.val * !![1, 0; 0, -1] = !![1, 0; 0, -1] * A.val)
    (hX : A.val * !![0, 1; 1, 0] = !![0, 1; 1, 0] * A.val) : A = 1 ∨ A = -1 := by
  -- Commuting with `!![1, 0; 0, -1]` makes `A` diagonal.
  have h01 : A 0 1 = 0 := by
    have h : -A 0 1 = A 0 1 := by
      simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hZ 0) 1
    linear_combination (-1 / 2 : ℂ) * h
  have h10 : A 1 0 = 0 := by
    have h : A 1 0 = -A 1 0 := by
      simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hZ 1) 0
    linear_combination (1 / 2 : ℂ) * h
  -- Commuting with `!![0, 1; 1, 0]` makes the diagonal entries equal.
  have h11 : A 1 1 = A 0 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using (congrFun (congrFun hX 0) 1).symm
  have hdet := A.property
  rw [Matrix.det_fin_two, h01, zero_mul, sub_zero, h11] at hdet
  have hfac : (A 0 0 - 1) * (A 0 0 + 1) = 0 := by linear_combination hdet
  rcases mul_eq_zero.mp hfac with h1 | hneg
  · left
    ext i j
    fin_cases i <;> fin_cases j <;> simp [sub_eq_zero.mp h1, h11, h01, h10]
  · right
    ext i j
    fin_cases i <;> fin_cases j <;> simp [eq_neg_of_add_eq_zero_left hneg, h11, h01, h10]

/-- Proposition 11.1, the kernel: `ρ(A) = 1` exactly when `A = ± 1`. -/
theorem rhoLorentz_ker (A : SL(2, ℂ)) :
    rhoLorentz A = 1 ↔ A = 1 ∨ A = -1 := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · have hmat : rhoMatrix A = 1 := congrArg (fun g : LorentzSO0 ↦ g.val.val) h
    -- An element of the kernel fixes every self-adjoint matrix under the action (11.1).
    have hact : ∀ M : Herm2, A.val * M.val * A.valᴴ = M.val := by
      intro M
      have hv := rhoMatrix_mulVec A (iota.symm M)
      rw [hmat, Matrix.one_mulVec] at hv
      have hM := iota_rhoLin A (iota.symm M)
      rw [← hv, LinearEquiv.apply_symm_apply] at hM
      exact hM.symm
    have hI : A.val * A.valᴴ = 1 := by
      simpa using hact ⟨1, Matrix.isHermitian_one⟩
    exact sl2_eq_one_or_neg_one_of_commute A
      (mul_comm_of_conj_eq hI
        (hact ⟨!![1, 0; 0, -1], by ext i j; fin_cases i <;> fin_cases j <;> simp⟩))
      (mul_comm_of_conj_eq hI
        (hact ⟨!![0, 1; 1, 0], by ext i j; fin_cases i <;> fin_cases j <;> simp⟩))
  · rintro (rfl | rfl)
    · exact map_one rhoLorentz
    · rw [rhoLorentz_neg, map_one]

/-! ### Surjectivity of `ρ` -/

/-- The embedding of a `3 × 3` spatial matrix as a `4 × 4` block matrix fixing the time axis. -/
@[expose] def blkSO3 (M : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1, 0, 0, 0;
     0, M 0 0, M 0 1, M 0 2;
     0, M 1 0, M 1 1, M 1 2;
     0, M 2 0, M 2 1, M 2 2]

/-- The continuous inclusion homomorphism `SU(2) → SL(2, ℂ)`. -/
@[expose]
def su2ToSL2 : Matrix.specialUnitaryGroup (Fin 2) ℂ →ₜ* SL(2, ℂ) where
  toFun U := ⟨U.val, (Matrix.mem_specialUnitaryGroup_iff.mp U.property).right⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  continuous_toFun := Continuous.subtype_mk continuous_subtype_val _

/-- `blkSO3` is multiplicative. -/
private lemma blkSO3_mul (A B : Matrix (Fin 3) (Fin 3) ℝ) :
    blkSO3 (A * B) = blkSO3 A * blkSO3 B := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [blkSO3, Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_four]

/-- `R_z(α) R_z(-α) = 1`. -/
private lemma rotZ_inv (α : ℝ) :
    VortexFilament.rotZ α * VortexFilament.rotZ (-α) = 1 := by
  rw [← VortexFilament.rotZ_add, add_neg_cancel, VortexFilament.rotZ_zero]

/-- `R_y(α) R_y(-α) = 1`. -/
private lemma rotY_inv (α : ℝ) :
    VortexFilament.rotY α * VortexFilament.rotY (-α) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [VortexFilament.rotY, Matrix.mul_apply, Fin.sum_univ_three, Real.cos_neg,
      Real.sin_neg] <;>
    nlinarith [Real.cos_sq_add_sin_sq α]

/-- Polar coordinates in the plane: `(a, b) = r (cos φ, sin φ)` with `r = √(a² + b²)`. -/
private lemma exists_polar (a b : ℝ) :
    ∃ φ : ℝ, Real.sqrt (a ^ 2 + b ^ 2) * Real.cos φ = a ∧
      Real.sqrt (a ^ 2 + b ^ 2) * Real.sin φ = b := by
  have hnorm : ‖(a : ℂ) + (b : ℂ) * I‖ = Real.sqrt (a ^ 2 + b ^ 2) := by
    rw [Complex.norm_def, Complex.normSq_apply]; simp [sq]
  refine ⟨Complex.arg ((a : ℂ) + (b : ℂ) * I), ?_, ?_⟩
  · have h := Complex.norm_mul_cos_arg ((a : ℂ) + (b : ℂ) * I)
    rw [hnorm] at h; simpa using h
  · have h := Complex.norm_mul_sin_arg ((a : ℂ) + (b : ℂ) * I)
    rw [hnorm] at h; simpa using h

/-- A rotation in `SO(3)` fixing the third basis vector is a rotation about the `z` axis. -/
private lemma so3_eq_rotZ_of_col2_e2 {Q : Matrix (Fin 3) (Fin 3) ℝ}
    (hQ : Q ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (hQ02 : Q 0 2 = 0) (hQ12 : Q 1 2 = 0) (hQ22 : Q 2 2 = 1) :
    ∃ ψ : ℝ, Q = VortexFilament.rotZ ψ := by
  have hQO := Matrix.mem_unitaryGroup_iff.mp hQ.left
  have hQO' := Matrix.mem_unitaryGroup_iff'.mp hQ.left
  -- The third row is a unit vector ending in `1`, so its other entries vanish.
  have hrow := congrFun (congrFun hQO 2) 2
  simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
    star_trivial, Fin.sum_univ_three, Matrix.one_apply_eq, hQ22] at hrow
  have hQ20 : Q 2 0 = 0 := by nlinarith [sq_nonneg (Q 2 0), sq_nonneg (Q 2 1)]
  have hQ21 : Q 2 1 = 0 := by nlinarith [sq_nonneg (Q 2 0), sq_nonneg (Q 2 1)]
  -- The upper left `2 × 2` block is a planar rotation.
  have hQcol0 : Q 0 0 ^ 2 + Q 1 0 ^ 2 = 1 := by
    have h := congrFun (congrFun hQO' 0) 0
    simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
      star_trivial, Fin.sum_univ_three, Matrix.one_apply_eq, hQ20] at h
    nlinarith
  have hQorth : Q 0 0 * Q 0 1 + Q 1 0 * Q 1 1 = 0 := by
    have h := congrFun (congrFun hQO' 0) 1
    simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
      star_trivial, Fin.sum_univ_three, Matrix.one_apply_ne (by decide : (0 : Fin 3) ≠ 1),
      hQ20, hQ21] at h
    nlinarith
  have hQdet : Q 0 0 * Q 1 1 - Q 0 1 * Q 1 0 = 1 := by
    have hd : Q.det = 1 := hQ.right
    rw [Matrix.det_fin_three] at hd
    simp only [hQ02, hQ12, hQ20, hQ21, hQ22] at hd
    linarith
  have hQ11 : Q 1 1 = Q 0 0 := by
    linear_combination Q 0 0 * hQdet + Q 1 0 * hQorth - Q 1 1 * hQcol0
  have hQ01 : Q 0 1 = -Q 1 0 := by
    linear_combination -Q 1 0 * hQdet + Q 0 0 * hQorth - Q 0 1 * hQcol0
  obtain ⟨ψ, hcos, hsin⟩ := exists_polar (Q 0 0) (Q 1 0)
  rw [hQcol0, Real.sqrt_one, one_mul] at hcos hsin
  refine ⟨ψ, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [VortexFilament.rotZ, hQ02, hQ12, hQ20, hQ21, hQ22, hQ11, hQ01, hcos, hsin]

/-- A matrix whose third column `w` is a unit vector can be multiplied on the left by
`R_y(-θ) R_z(-φ)` so that the third column becomes `e₃`. Here `(θ, φ)` are the spherical
coordinates of `w`. -/
private lemma exists_rotY_rotZ_col2 (R : Matrix (Fin 3) (Fin 3) ℝ)
    (hR : R 0 2 ^ 2 + R 1 2 ^ 2 + R 2 2 ^ 2 = 1) :
    ∃ φ θ : ℝ,
      (VortexFilament.rotY (-θ) * (VortexFilament.rotZ (-φ) * R)) 0 2 = 0 ∧
      (VortexFilament.rotY (-θ) * (VortexFilament.rotZ (-φ) * R)) 1 2 = 0 ∧
      (VortexFilament.rotY (-θ) * (VortexFilament.rotZ (-φ) * R)) 2 2 = 1 := by
  obtain ⟨φ, hφc, hφs⟩ := exists_polar (R 0 2) (R 1 2)
  generalize hr : Real.sqrt (R 0 2 ^ 2 + R 1 2 ^ 2) = r at hφc hφs
  have hr2 : r ^ 2 = R 0 2 ^ 2 + R 1 2 ^ 2 := by
    rw [← hr]; exact Real.sq_sqrt (by positivity)
  obtain ⟨θ, hθc, hθs⟩ := exists_polar (R 2 2) r
  have h1 : R 2 2 ^ 2 + r ^ 2 = 1 := by rw [hr2]; linarith
  rw [h1, Real.sqrt_one, one_mul] at hθc hθs
  refine ⟨φ, θ, ?_, ?_, ?_⟩ <;>
    simp only [VortexFilament.rotY, VortexFilament.rotZ, Matrix.mul_apply,
      Fin.sum_univ_three, Matrix.of_apply, Real.cos_neg, Real.sin_neg, neg_neg]
  · -- Evaluate the `(0, 2)` entry of the product.
    change Real.cos θ * (Real.cos φ * R 0 2 + Real.sin φ * R 1 2 + 0 * R 2 2) +
      0 * (-Real.sin φ * R 0 2 + Real.cos φ * R 1 2 + 0 * R 2 2) +
      (-Real.sin θ) * (0 * R 0 2 + 0 * R 1 2 + 1 * R 2 2) = 0
    rw [← hφc, ← hφs, ← hθc, ← hθs]
    linear_combination (Real.cos θ * Real.sin θ) * Real.cos_sq_add_sin_sq φ
  · -- Evaluate the `(1, 2)` entry of the product.
    change 0 * (Real.cos φ * R 0 2 + Real.sin φ * R 1 2 + 0 * R 2 2) +
      1 * (-Real.sin φ * R 0 2 + Real.cos φ * R 1 2 + 0 * R 2 2) +
      0 * (0 * R 0 2 + 0 * R 1 2 + 1 * R 2 2) = 0
    rw [← hφc, ← hφs]
    ring
  · -- Evaluate the `(2, 2)` entry of the product.
    change Real.sin θ * (Real.cos φ * R 0 2 + Real.sin φ * R 1 2 + 0 * R 2 2) +
      0 * (-Real.sin φ * R 0 2 + Real.cos φ * R 1 2 + 0 * R 2 2) +
      Real.cos θ * (0 * R 0 2 + 0 * R 1 2 + 1 * R 2 2) = 1
    rw [← hφc, ← hφs, ← hθc, ← hθs]
    linear_combination Real.sin θ ^ 2 * Real.cos_sq_add_sin_sq φ + Real.cos_sq_add_sin_sq θ

/-- Euler angles: every `R ∈ SO(3)` is a product `R_z(φ) R_y(θ) R_z(ψ)`. -/
private lemma so3_euler_angles (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    ∃ φ θ ψ : ℝ,
      R.val = VortexFilament.rotZ φ *
        (VortexFilament.rotY θ * VortexFilament.rotZ ψ) := by
  have hcol : R.val 0 2 ^ 2 + R.val 1 2 ^ 2 + R.val 2 2 ^ 2 = 1 := by
    have h22 := congrFun (congrFun (Matrix.mem_unitaryGroup_iff'.mp R.property.left) 2) 2
    simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
      star_trivial, Fin.sum_univ_three, Matrix.one_apply_eq] at h22
    simpa [sq] using h22
  obtain ⟨φ, θ, hQ02, hQ12, hQ22⟩ := exists_rotY_rotZ_col2 R.val hcol
  have hQ : VortexFilament.rotY (-θ) * (VortexFilament.rotZ (-φ) * R.val) ∈
      Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
    (Matrix.specialOrthogonalGroup (Fin 3) ℝ).mul_mem
      (VortexFilament.rotY_mem_specialOrthogonalGroup (-θ))
      ((Matrix.specialOrthogonalGroup (Fin 3) ℝ).mul_mem
        (VortexFilament.rotZ_mem_specialOrthogonalGroup (-φ)) R.property)
  obtain ⟨ψ, hψ⟩ := so3_eq_rotZ_of_col2_e2 hQ hQ02 hQ12 hQ22
  refine ⟨φ, θ, ψ, ?_⟩
  rw [← hψ, ← Matrix.mul_assoc (VortexFilament.rotY θ), rotY_inv, Matrix.one_mul,
    ← Matrix.mul_assoc, rotZ_inv, Matrix.one_mul]

/-- Every spatial rotation `R ∈ SO(3)` is `ρ(U)` for some `U ∈ SU(2)`: write `R` in Euler
angles as `R_z(φ) R_y(θ) R_z(ψ)` and use Eqs. (11.4a) and (11.4b). -/
theorem exists_su2_rho_eq_blockSO3 (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    ∃ U : Matrix.specialUnitaryGroup (Fin 2) ℂ,
      rhoMatrix (su2ToSL2 U) = blkSO3 R.val := by
  obtain ⟨φ, θ, ψ, hR_eq⟩ := so3_euler_angles R
  let U1 : Matrix.specialUnitaryGroup (Fin 2) ℂ := ⟨(sl2RotZ φ).val, sl2RotZ_mem_SU2 φ⟩
  let U2 : Matrix.specialUnitaryGroup (Fin 2) ℂ := ⟨(sl2RotY θ).val, sl2RotY_mem_SU2 θ⟩
  let U3 : Matrix.specialUnitaryGroup (Fin 2) ℂ := ⟨(sl2RotZ ψ).val, sl2RotZ_mem_SU2 ψ⟩
  refine ⟨U1 * (U2 * U3), ?_⟩
  have hSL : su2ToSL2 (U1 * (U2 * U3)) = sl2RotZ φ * (sl2RotY θ * sl2RotZ ψ) := by
    ext i j; rfl
  have hRZ : ∀ α, rhoMatrix (sl2RotZ α) = blkSO3 (VortexFilament.rotZ α) := fun α ↦ by
    rw [rhoMatrix_sl2RotZ]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [blkSO3, VortexFilament.rotZ]
  have hRY : ∀ α, rhoMatrix (sl2RotY α) = blkSO3 (VortexFilament.rotY α) := fun α ↦ by
    rw [rhoMatrix_sl2RotY]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [blkSO3, VortexFilament.rotY]
  rw [hSL, rhoMatrix_mul, rhoMatrix_mul, hRZ φ, hRY θ, hRZ ψ,
    ← blkSO3_mul, ← blkSO3_mul, ← hR_eq]

/-- For a unit timelike vector `(t, x, y, z)` with `t > 0` there is `P ∈ SL(2, ℂ)` with
`P P* = !![t + z, x + i y; x - i y, t - z]`, namely the positive Hermitian matrix
`P = (2 (t + 1))^(-1/2) * !![t + z + 1, x + i y; x - i y, t - z + 1]`. -/
private lemma exists_sl2_mul_conjTranspose_eq {t x y z : ℝ} (ht : 0 < t)
    (h : t ^ 2 - x ^ 2 - y ^ 2 - z ^ 2 = 1) :
    ∃ P : SL(2, ℂ), P.val * P.valᴴ =
      !![((t + z : ℝ) : ℂ), (x : ℂ) + (y : ℂ) * I;
         (x : ℂ) - (y : ℂ) * I, ((t - z : ℝ) : ℂ)] := by
  let c : ℝ := Real.sqrt (2 * (t + 1))
  have hc_ne : (c : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by linarith)).ne'
  have hc_sq : (c : ℂ) ^ 2 = 2 * ((t : ℂ) + 1) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by linarith)]
    push_cast; ring
  let Pmat : Matrix (Fin 2) (Fin 2) ℂ :=
    (c : ℂ)⁻¹ • !![((t + z + 1 : ℝ) : ℂ), (x : ℂ) + (y : ℂ) * I;
                   (x : ℂ) - (y : ℂ) * I, ((t - z + 1 : ℝ) : ℂ)]
  have hC : (t : ℂ) ^ 2 - (x : ℂ) ^ 2 - (y : ℂ) ^ 2 - (z : ℂ) ^ 2 = 1 := by
    exact_mod_cast h
  have hP_det : Pmat.det = 1 := by
    simp only [Pmat, Matrix.det_fin_two, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    push_cast
    field_simp [hc_ne]
    rw [hc_sq]
    ring_nf
    rw [Complex.I_sq]
    linear_combination hC
  refine ⟨⟨Pmat, hP_det⟩, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Pmat, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
      Complex.conj_ofReal] <;>
    field_simp [hc_ne] <;>
    rw [hc_sq]
  · linear_combination -hC - (y : ℂ) ^ 2 * Complex.I_sq
  · ring
  · ring
  · linear_combination -hC - (y : ℂ) ^ 2 * Complex.I_sq

/-- For every `Λ ∈ SO₀(1, 3)` there is `P ∈ SL(2, ℂ)` such that `ρ(P)` and `Λ` have the same
first column. -/
private lemma exists_sl2_boost_col0 (Λ : LorentzSO0) :
    ∃ P : SL(2, ℂ), ∀ i : Fin 4, rhoMatrix P i 0 = Λ.val.val i 0 := by
  obtain ⟨hη, hpos⟩ := mem_lorentzSO0_iff.mp Λ.property
  obtain ⟨P, hP⟩ := exists_sl2_mul_conjTranspose_eq hpos (lorentz_col_zero_sq hη)
  refine ⟨P, fun i ↦ ?_⟩
  have hcol : rhoLin P (Pi.single 0 1) =
      ![Λ.val.val 0 0, Λ.val.val 1 0, Λ.val.val 2 0, Λ.val.val 3 0] := by
    apply iota.injective
    ext r s
    rw [iota_rhoLin, iota_single_zero, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hP]
    fin_cases r <;> fin_cases s <;> simp [iota, iotaFun, sub_eq_add_neg]
  rw [rhoMatrix_apply, hcol]
  fin_cases i <;> rfl

/-- A Lorentz matrix whose time-time entry is `1` has first row `(1, 0, 0, 0)`. -/
private lemma lorentz_row0_of_zero_zero_eq_one {A : Matrix (Fin 4) (Fin 4) ℝ}
    (hA : Aᵀ * etaMatrix 1 3 * A = etaMatrix 1 3) (h00 : A 0 0 = 1) :
    ∀ j : Fin 4, A 0 j = if j = 0 then 1 else 0 := by
  have hrow := lorentz_row_zero_sq hA
  rw [h00] at hrow
  have h1 : A 0 1 = 0 := (pow_eq_zero_iff two_ne_zero).mp
    (by linarith [sq_nonneg (A 0 1), sq_nonneg (A 0 2), sq_nonneg (A 0 3)])
  have h2 : A 0 2 = 0 := (pow_eq_zero_iff two_ne_zero).mp
    (by linarith [sq_nonneg (A 0 1), sq_nonneg (A 0 2), sq_nonneg (A 0 3)])
  have h3 : A 0 3 = 0 := (pow_eq_zero_iff two_ne_zero).mp
    (by linarith [sq_nonneg (A 0 1), sq_nonneg (A 0 2), sq_nonneg (A 0 3)])
  intro j
  fin_cases j <;> simp [h00, h1, h2, h3]

/-- An element of `SO₀(1, 3)` fixing the time axis is a spatial rotation. -/
private lemma lorentz_block_of_col0_e0 (Λ' : LorentzSO0)
    (hcol : ∀ i : Fin 4, Λ'.val.val i 0 = if i = 0 then 1 else 0) :
    ∃ R : Matrix.specialOrthogonalGroup (Fin 3) ℝ, Λ'.val.val = blkSO3 R.val := by
  have hη := (mem_lorentzSO0_iff.mp Λ'.property).left
  have hrow := lorentz_row0_of_zero_zero_eq_one hη (by simpa using hcol 0)
  let Rmat : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦ Λ'.val.val i.succ j.succ
  have hR_mem : Rmat ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
    rw [Matrix.mem_specialOrthogonalGroup_iff]
    refine ⟨Matrix.mem_unitaryGroup_iff'.mpr ?_, ?_⟩
    · -- Orthogonality of the spatial block is the spatial part of `Λ'ᵀ η Λ' = η`.
      ext i j
      have hij := congrFun (congrFun hη i.succ) j.succ
      simp only [Matrix.mul_apply, Matrix.transpose_apply, etaMatrix, Matrix.diagonal_apply,
        Fin.sum_univ_succ, Fin.sum_univ_zero, etaDiag, hrow] at hij
      have h0i : i.succ ≠ 0 := Fin.succ_ne_zero i
      have h0j : j.succ ≠ 0 := Fin.succ_ne_zero j
      simp only [h0i, h0j, ↓reduceIte, mul_zero, zero_mul, zero_add] at hij
      have hdiag : (if i.succ = j.succ then (if (i.succ : ℕ) < 1 then (1 : ℝ) else -1) else 0) =
          -(if i = j then (1 : ℝ) else 0) := by
        by_cases h : i = j
        · subst h; simp
        · simp [h, Fin.succ_inj]
      rw [hdiag] at hij
      simp only [Rmat, Matrix.of_apply, Matrix.mul_apply, Matrix.star_eq_conjTranspose,
        Matrix.conjTranspose_apply, star_trivial, Fin.sum_univ_three, Matrix.one_apply,
        Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
      -- Simplify `Fin.succ 2 = 3` in the 3-term spatial dot product.
      change Λ'.val.val 1 i.succ * Λ'.val.val 1 j.succ +
          Λ'.val.val 2 i.succ * Λ'.val.val 2 j.succ +
          Λ'.val.val 3 i.succ * Λ'.val.val 3 j.succ = if i = j then 1 else 0
      norm_num at hij
      linarith
    · -- Expanding `det Λ' = 1` along the first column gives `det R = 1`.
      have hdet4 := Λ'.val.property
      rw [Matrix.det_succ_column_zero] at hdet4
      simp only [Fin.sum_univ_four, hcol, Fin.isValue, ↓reduceIte,
        Fin.val_zero, pow_zero, one_mul] at hdet4
      norm_num at hdet4
      exact hdet4
  refine ⟨⟨Rmat, hR_mem⟩, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [blkSO3, Rmat, hcol, hrow]

/-- Proposition 11.1, surjectivity: `ρ : SL(2, ℂ) → SO₀(1, 3)` is onto. Given `Λ`, choose `P`
so that `ρ(P)` and `Λ` have the same first column. Then `ρ(P)⁻¹ Λ` fixes the time axis, so it
is a spatial rotation `ρ(U)` with `U ∈ SU(2)`, and `Λ = ρ(P U)`. -/
theorem rhoLorentz_surjective : Function.Surjective rhoLorentz := by
  intro Λ
  obtain ⟨P, hP⟩ := exists_sl2_boost_col0 Λ
  let Λ' : LorentzSO0 := (rhoLorentz P)⁻¹ * Λ
  have hcol : ∀ i : Fin 4, Λ'.val.val i 0 = if i = 0 then 1 else 0 := by
    intro i
    have hinv : (rhoLorentz P)⁻¹.val.val * rhoMatrix P = 1 :=
      congrArg (fun g : LorentzSO0 ↦ g.val.val) (inv_mul_cancel (rhoLorentz P))
    calc Λ'.val.val i 0
        = ∑ k, (rhoLorentz P)⁻¹.val.val i k * Λ.val.val k 0 := rfl
      _ = ((rhoLorentz P)⁻¹.val.val * rhoMatrix P) i 0 := by simp only [Matrix.mul_apply, hP]
      _ = if i = 0 then 1 else 0 := by rw [hinv, Matrix.one_apply]
  obtain ⟨R, hR⟩ := lorentz_block_of_col0_e0 Λ' hcol
  obtain ⟨U, hU⟩ := exists_su2_rho_eq_blockSO3 R
  have hU_eq : rhoLorentz (su2ToSL2 U) = Λ' :=
    Subtype.ext (Subtype.ext (hU.trans hR.symm))
  refine ⟨P * su2ToSL2 U, ?_⟩
  rw [map_mul, hU_eq]
  simp [Λ']

/-! ### `ρ` is a covering map -/

/-- Each entry of `A` is bounded by the time-time entry of `ρ(A)`: `|Aᵢⱼ|² ≤ 2 ρ(A)₀₀`. -/
private lemma norm_sq_entry_le (A : SL(2, ℂ)) (i j : Fin 2) :
    ‖A i j‖ ^ 2 ≤ 2 * rhoMatrix A 0 0 := by
  rw [rhoMatrix_zero_zero, Complex.sq_norm]
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one] <;>
    linarith [Complex.normSq_nonneg (A 0 0), Complex.normSq_nonneg (A 0 1),
      Complex.normSq_nonneg (A 1 0), Complex.normSq_nonneg (A 1 1)]

/-- A sequence of `2 × 2` complex matrices with uniformly bounded entries has a convergent
subsequence. -/
private lemma exists_tendsto_subseq_of_entry_bound {A : ℕ → Matrix (Fin 2) (Fin 2) ℂ} {R : ℝ}
    (hA : ∀ n i j, ‖A n i j‖ ≤ R) :
    ∃ (B : Matrix (Fin 2) (Fin 2) ℂ) (φ : ℕ → ℕ),
      StrictMono φ ∧ Tendsto (A ∘ φ) atTop (𝓝 B) := by
  let K : Set (Matrix (Fin 2) (Fin 2) ℂ) :=
    Matrix.of '' (Set.pi Set.univ fun _ ↦ Set.pi Set.univ fun _ ↦ Metric.closedBall (0 : ℂ) R)
  have hK : IsCompact K := by
    have hcp : IsCompact (Set.pi Set.univ fun _ : Fin 2 ↦
        Set.pi Set.univ fun _ : Fin 2 ↦ Metric.closedBall (0 : ℂ) R) :=
      isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_closedBall 0 R
    exact hcp.image (continuous_matrix fun i j ↦
      (continuous_apply j).comp (continuous_apply i))
  have hmem : ∀ n, A n ∈ K := fun n ↦
    ⟨fun i j ↦ A n i j, fun i _ j _ ↦ mem_closedBall_zero_iff.mpr (hA n i j), rfl⟩
  obtain ⟨B, _, φ, hφ, hlim⟩ := hK.tendsto_subseq hmem
  exact ⟨B, φ, hφ, hlim⟩

/-- `ρ : SL(2, ℂ) → SO₀(1, 3)` is a closed map. If `ρ(Aₙ)` converges, then the time-time entries
`ρ(Aₙ)₀₀ = (1 / 2) ∑ᵢⱼ |(Aₙ)ᵢⱼ|²` are bounded, so a subsequence of `Aₙ` converges. -/
theorem rhoLorentz_isClosedMap : IsClosedMap rhoLorentz := by
  intro F hF
  rw [← isSeqClosed_iff_isClosed]
  intro y y₀ hy_mem hy_lim
  have hy_ex : ∀ n, ∃ A, A ∈ F ∧ rhoLorentz A = y n := fun n ↦ hy_mem n
  choose A hAF hAy using hy_ex
  -- The time-time entries of `ρ(A n)` converge, so they are bounded above.
  have h00_lim : Tendsto (fun n ↦ (rhoMatrix (A n)) 0 0) atTop (𝓝 (y₀.val.val 0 0)) := by
    have hcont00 : Continuous fun g : LorentzSO0 ↦ g.val.val 0 0 :=
      (continuous_apply_apply 0 0).comp
        (continuous_induced_dom.comp continuous_subtype_val)
    have hfun : (fun n ↦ (rhoMatrix (A n)) 0 0) = (fun g : LorentzSO0 ↦ g.val.val 0 0) ∘ y :=
      funext fun n ↦ by simp only [Function.comp_apply, ← hAy n, coe_rhoLorentz]
    rw [hfun]
    exact (hcont00.tendsto y₀).comp hy_lim
  obtain ⟨C, hC⟩ := h00_lim.bddAbove_range
  -- Hence the entries of `A n` are bounded, and a subsequence converges to some `B`.
  have hbound : ∀ n i j, ‖(A n).val i j‖ ≤ Real.sqrt (2 * C) := fun n i j ↦ by
    have hn : rhoMatrix (A n) 0 0 ≤ C := hC ⟨n, rfl⟩
    exact Real.le_sqrt_of_sq_le ((norm_sq_entry_le (A n) i j).trans (by linarith))
  obtain ⟨Bmat, φ, hφ_mono, hφ_lim⟩ := exists_tendsto_subseq_of_entry_bound hbound
  have hB_det : Bmat.det = 1 := by
    have hdet_lim : Tendsto (fun n ↦ (A (φ n)).val.det) atTop (𝓝 Bmat.det) :=
      (continuous_id.matrix_det.tendsto Bmat).comp hφ_lim
    have hconst : (fun n ↦ (A (φ n)).val.det) = fun _ ↦ 1 := by
      ext n; exact (A (φ n)).property
    rw [hconst] at hdet_lim
    exact tendsto_nhds_unique hdet_lim tendsto_const_nhds
  -- The limit `B` lies in `SL(2, ℂ)`, in the closed set `F`, and `ρ(B) = y₀`.
  let B : SL(2, ℂ) := ⟨Bmat, hB_det⟩
  have hB_lim : Tendsto (fun n ↦ A (φ n)) atTop (𝓝 B) :=
    tendsto_subtype_rng.mpr hφ_lim
  have hBF : B ∈ F := hF.mem_of_tendsto hB_lim (Eventually.of_forall fun n ↦ hAF (φ n))
  have hBy : rhoLorentz B = y₀ := by
    have h1 : Tendsto (fun n ↦ rhoLorentz (A (φ n))) atTop (𝓝 (rhoLorentz B)) :=
      (rhoLorentz.continuous.tendsto B).comp hB_lim
    have h2 : Tendsto (fun n ↦ rhoLorentz (A (φ n))) atTop (𝓝 y₀) := by
      simp only [hAy]
      exact hy_lim.comp hφ_mono.tendsto_atTop
    exact tendsto_nhds_unique h1 h2
  exact ⟨B, hBF, hBy⟩

/-- **Proposition 11.1**: `ρ : SL(2, ℂ) → SO₀(1, 3)` is a covering map, being a surjective
quotient homomorphism with discrete kernel `{1, -1}`. -/
theorem rhoLorentz_isCoveringMap : IsCoveringMap rhoLorentz := by
  have hquot : IsQuotientMap rhoLorentz :=
    rhoLorentz_isClosedMap.isQuotientMap rhoLorentz.continuous rhoLorentz_surjective
  have hfin : (rhoLorentz.toMonoidHom.ker : Set (SL(2, ℂ))).Finite := by
    have hsub : (rhoLorentz.toMonoidHom.ker : Set (SL(2, ℂ))) =
        {1, -1} := by
      ext A
      simp [MonoidHom.mem_ker, rhoLorentz_ker]
    rw [hsub]
    exact Set.toFinite _
  have hdisc : DiscreteTopology rhoLorentz.toMonoidHom.ker := by
    have : Finite rhoLorentz.toMonoidHom.ker := hfin.to_subtype
    infer_instance
  exact (IsQuotientMap.isQuotientCoveringMap_of_isDiscrete_ker_monoidHom
    (f := rhoLorentz.toMonoidHom) hquot (isDiscrete_iff_discreteTopology.mpr hdisc)).isCoveringMap

/-- `A ≠ -A` in `SL(2, ℂ)`. -/
private lemma sl2_ne_neg (A : SL(2, ℂ)) : A ≠ -A := by
  intro h
  have h0 := congrArg (fun M : SL(2, ℂ) ↦ M.val) h
  have hdet := A.property
  have hzero : A.val = 0 := by
    ext i j
    have hij := congrFun (congrFun h0 i) j
    simp only [Matrix.SpecialLinearGroup.coe_neg, Matrix.neg_apply] at hij
    exact CharZero.eq_neg_self_iff.mp hij
  rw [hzero, Matrix.det_zero] at hdet
  norm_num at hdet

/-- **Proposition 11.1**: `ρ : SL(2, ℂ) → SO₀(1, 3)` is two-to-one. The fibre over `ρ(A)` is
`{A, -A}`. -/
theorem rhoLorentz_fiber_card (g : LorentzSO0) :
    Nat.card (rhoLorentz ⁻¹' {g}) = 2 := by
  obtain ⟨A, rfl⟩ := rhoLorentz_surjective g
  have hfib : (rhoLorentz ⁻¹' {rhoLorentz A} : Set SL(2, ℂ)) = {A, -A} := by
    ext B
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_insert_iff]
    constructor
    · intro h
      have hker : rhoLorentz (B * A⁻¹) = 1 := by
        rw [map_mul, map_inv, h, mul_inv_cancel]
      rcases (rhoLorentz_ker (B * A⁻¹)).mp hker with h1 | hneg
      · exact Or.inl (mul_inv_eq_one.mp h1)
      · right
        have := congrArg (· * A) hneg
        simpa [mul_assoc] using this
    · rintro (rfl | rfl)
      · rfl
      · exact rhoLorentz_neg A
  rw [hfib, Nat.card_coe_set_eq, Set.ncard_pair (sl2_ne_neg A)]

end Papers.arxiv_math_ph_0106007
