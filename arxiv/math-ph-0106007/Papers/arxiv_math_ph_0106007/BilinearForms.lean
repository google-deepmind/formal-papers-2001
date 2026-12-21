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

public import Mathlib.Geometry.Manifold.Algebra.SMul
public import Mathlib.Geometry.Manifold.Instances.UnitsOfNormedAlgebra
public import Papers.arxiv_math_ph_0106007.IndefiniteOrthogonalGroups
public import TauCeti.Analysis.Matrix.Normed
public import TauCeti.Analysis.Matrix.Polar.SpecialLinear

import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# The representation of `GL(n, ℝ)` on bilinear forms

A metric tensor is a section of the bundle associated to the frame bundle by the representation
of `GL(n, ℝ)` on valence `(0, 2)` tensors (Definition 4.1 and Subsection 5.4 of
`arXiv:math-ph/0106007v2`). This module sets up that representation.

* `BilinFormSpace n` is the space of `n × n` real matrices, regarded as bilinear forms on `ℝⁿ`.
  It is a one-field structure rather than `Matrix (Fin n) (Fin n) ℝ` itself because
  `GL(n, ℝ)` already acts on matrices by left multiplication, which is not the action we want.
* `GL(n, ℝ)` acts on `BilinFormSpace n` by `g • M = (g⁻¹)ᵀ M g⁻¹` (`BilinFormSpace.smul_val`).
  The action is linear, continuous and smooth, and restricts to `O(p, q)` and `SO(p, q)`.
* `BilinFormSpace.eta p q` is the standard form `η` of signature `(p, q)`. It is fixed by
  `O(p, q)` and by `SO(p, q)` (`indefOrthogonal_eta_invariant` and
  `indefSpecialOrthogonal_eta_invariant` in `MetricConnections`); this invariance is what makes
  the metric tensor parallel in the Corollary to Proposition 5.8.
-/

public section

noncomputable section

open Matrix
open scoped ContDiff Manifold Matrix.Norms.Operator

attribute [local instance] Matrix.linftyOpTopologicalSpace

namespace Papers.arxiv_math_ph_0106007

/-- The space of real bilinear forms on `ℝⁿ`, that is, of valence `(0, 2)` tensors, each given
by its `n × n` matrix. It carries the `L∞` operator norm and the action
`g • M = (g⁻¹)ᵀ * M * g⁻¹` of `GL(n, ℝ)`. -/
@[ext]
structure BilinFormSpace (n : ℕ) where
  /-- The matrix of the bilinear form. -/
  val : Matrix (Fin n) (Fin n) ℝ

namespace BilinFormSpace

variable {n : ℕ}

/-! ### The normed space structure -/

instance : NormedAddCommGroup (BilinFormSpace n) where
  add M₁ M₂ := ⟨M₁.val + M₂.val⟩
  zero := ⟨0⟩
  neg M := ⟨-M.val⟩
  sub M₁ M₂ := ⟨M₁.val - M₂.val⟩
  nsmul k M := ⟨k • M.val⟩
  zsmul k M := ⟨k • M.val⟩
  norm M := ‖M.val‖
  dist M₁ M₂ := dist M₁.val M₂.val
  edist M₁ M₂ := edist M₁.val M₂.val
  add_assoc _ _ _ := BilinFormSpace.ext (add_assoc _ _ _)
  zero_add _ := BilinFormSpace.ext (zero_add _)
  add_zero _ := BilinFormSpace.ext (add_zero _)
  neg_add_cancel _ := BilinFormSpace.ext (neg_add_cancel _)
  add_comm _ _ := BilinFormSpace.ext (add_comm _ _)
  nsmul_zero _ := BilinFormSpace.ext (zero_nsmul _)
  nsmul_succ _ _ := BilinFormSpace.ext (succ_nsmul _ _)
  zsmul_zero' _ := BilinFormSpace.ext (zero_zsmul _)
  zsmul_succ' k M := BilinFormSpace.ext (SubNegMonoid.zsmul_succ' k M.val)
  zsmul_neg' k M := BilinFormSpace.ext (SubNegMonoid.zsmul_neg' k M.val)
  sub_eq_add_neg _ _ := BilinFormSpace.ext (sub_eq_add_neg _ _)
  dist_self _ := dist_self _
  dist_comm _ _ := dist_comm _ _
  dist_triangle _ _ _ := dist_triangle _ _ _
  edist_dist _ _ := edist_dist _ _
  eq_of_dist_eq_zero h := BilinFormSpace.ext (eq_of_dist_eq_zero h)
  dist_eq x y := by
    rw [dist_comm, dist_eq_norm, sub_eq_neg_add]
    rfl

instance : NormedSpace ℝ (BilinFormSpace n) where
  smul r M := ⟨r • M.val⟩
  one_smul _ := BilinFormSpace.ext (one_smul _ _)
  mul_smul _ _ _ := BilinFormSpace.ext (mul_smul _ _ _)
  smul_zero _ := BilinFormSpace.ext (smul_zero _)
  smul_add _ _ _ := BilinFormSpace.ext (smul_add _ _ _)
  add_smul _ _ _ := BilinFormSpace.ext (add_smul _ _ _)
  zero_smul _ := BilinFormSpace.ext (zero_smul _ _)
  norm_smul_le r M := norm_smul_le r M.val

@[simp]
theorem zero_val : (0 : BilinFormSpace n).val = 0 := by
  rfl

@[simp]
theorem add_val (M₁ M₂ : BilinFormSpace n) : (M₁ + M₂).val = M₁.val + M₂.val := by
  rfl

@[simp]
theorem real_smul_val (r : ℝ) (M : BilinFormSpace n) : (r • M).val = r • M.val := by
  rfl

/-- The matrix of a bilinear form, as an isometric linear equivalence
`BilinFormSpace n ≃L[ℝ] Matrix (Fin n) (Fin n) ℝ`. -/
@[expose] def toMatrixCLE (n : ℕ) : BilinFormSpace n ≃L[ℝ] Matrix (Fin n) (Fin n) ℝ where
  toFun := BilinFormSpace.val
  invFun := BilinFormSpace.mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  continuous_toFun :=
    (isometry_iff_dist_eq (f := BilinFormSpace.val (n := n)).mpr fun _ _ ↦ rfl).continuous
  continuous_invFun :=
    (isometry_iff_dist_eq (f := BilinFormSpace.mk (n := n)).mpr fun _ _ ↦ rfl).continuous

@[simp]
theorem toMatrixCLE_apply (M : BilinFormSpace n) : toMatrixCLE n M = M.val := by
  rfl

@[simp]
theorem toMatrixCLE_symm_apply (A : Matrix (Fin n) (Fin n) ℝ) : (toMatrixCLE n).symm A = ⟨A⟩ := by
  rfl

/-- Matrix transposition as a continuous `ℝ`-linear map on `Matrix (Fin n) (Fin n) ℝ`. -/
@[expose] def transposeCLM (n : ℕ) : Matrix (Fin n) (Fin n) ℝ →L[ℝ] Matrix (Fin n) (Fin n) ℝ where
  toLinearMap := (Matrix.transposeLinearEquiv (Fin n) (Fin n) ℝ ℝ).toLinearMap
  cont := LinearMap.continuous_of_finiteDimensional _

@[simp]
theorem transposeCLM_apply (A : Matrix (Fin n) (Fin n) ℝ) : transposeCLM n A = Aᵀ := by
  rfl

/-- The congruence `(A, M) ↦ Aᵀ * M * A` is jointly continuous. All three group actions below
are obtained from it by substituting `A = g⁻¹`. -/
private theorem continuous_congr {G : Type*} [TopologicalSpace G]
    {f : G → Matrix (Fin n) (Fin n) ℝ} (hf : Continuous f) :
    Continuous fun x : G × BilinFormSpace n ↦
      (⟨(f x.fst)ᵀ * x.snd.val * f x.fst⟩ : BilinFormSpace n) := by
  have hA : Continuous fun x : G × BilinFormSpace n ↦ f x.fst := hf.comp continuous_fst
  have hM : Continuous fun x : G × BilinFormSpace n ↦ x.snd.val :=
    (toMatrixCLE n).continuous.comp continuous_snd
  exact (toMatrixCLE n).symm.continuous.comp
    ((((transposeCLM n).continuous.comp hA).mul hM).mul hA)

/-! ### The action of `GL(n, ℝ)` -/

/-- The action of `GL(n, ℝ)` on bilinear forms: `(g • M)_{ab} = (g⁻¹)^c_a (g⁻¹)^d_b M_{cd}`,
that is, `g • M = (g⁻¹)ᵀ * M * g⁻¹`. -/
instance instSMulGL : SMul (Matrix.GeneralLinearGroup (Fin n) ℝ) (BilinFormSpace n) where
  smul g M := ⟨(g⁻¹.val)ᵀ * M.val * g⁻¹.val⟩

@[simp]
theorem smul_val (g : Matrix.GeneralLinearGroup (Fin n) ℝ) (M : BilinFormSpace n) :
    (g • M).val = (g⁻¹.val)ᵀ * M.val * g⁻¹.val := by
  rfl

instance instDistribMulActionGL :
    DistribMulAction (Matrix.GeneralLinearGroup (Fin n) ℝ) (BilinFormSpace n) where
  one_smul M := by ext : 1; simp
  mul_smul g h M := by ext : 1; simp [Matrix.mul_assoc]
  smul_zero g := by ext : 1; simp
  smul_add g M₁ M₂ := by ext : 1; simp [Matrix.mul_add, Matrix.add_mul]

instance instSMulCommClassGL :
    SMulCommClass (Matrix.GeneralLinearGroup (Fin n) ℝ) ℝ (BilinFormSpace n) where
  smul_comm g r M := by ext : 1; simp

instance instContinuousSMulGL :
    ContinuousSMul (Matrix.GeneralLinearGroup (Fin n) ℝ) (BilinFormSpace n) where
  continuous_smul :=
    continuous_congr (f := fun g : Matrix.GeneralLinearGroup (Fin n) ℝ ↦ g⁻¹.val)
      (Units.continuous_val.comp continuous_inv)

/-- The action of `GL(n, ℝ)` on `BilinFormSpace n` is smooth. -/
instance instContMDiffSMulGL : ContMDiffSMul 𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ) 𝓘(ℝ, BilinFormSpace n) ∞
    (Matrix.GeneralLinearGroup (Fin n) ℝ) (BilinFormSpace n) where
  contMDiff_smul := by
    let IGL := 𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ)
    -- The factors `g⁻¹`, `(g⁻¹)ᵀ` and `M` of `(g⁻¹)ᵀ * M * g⁻¹` are smooth in `(g, M)`.
    have hinv : ContMDiff (IGL.prod 𝓘(ℝ, BilinFormSpace n)) IGL ∞
        (fun x : Matrix.GeneralLinearGroup (Fin n) ℝ × BilinFormSpace n ↦ x.fst⁻¹.val) :=
      (Units.contMDiff_val (𝕜 := ℝ)).comp
        ((contMDiff_inv (I := IGL) (n := ∞) (G := Matrix.GeneralLinearGroup (Fin n) ℝ)).comp
          contMDiff_fst)
    have htr : ContMDiff (IGL.prod 𝓘(ℝ, BilinFormSpace n)) IGL ∞
        (fun x : Matrix.GeneralLinearGroup (Fin n) ℝ × BilinFormSpace n ↦ (x.fst⁻¹.val)ᵀ) :=
      (transposeCLM n).contMDiff.comp hinv
    have hM : ContMDiff (IGL.prod 𝓘(ℝ, BilinFormSpace n)) IGL ∞
        (fun x : Matrix.GeneralLinearGroup (Fin n) ℝ × BilinFormSpace n ↦ x.snd.val) :=
      (toMatrixCLE n).toContinuousLinearMap.contMDiff.comp contMDiff_snd
    -- Matrix multiplication is smooth.
    have hmul : ContMDiff 𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ) IGL ∞
        (fun x : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ ↦ x.fst * x.snd) :=
      contMDiff_iff_contDiff.mpr contDiff_mul
    exact (toMatrixCLE n).symm.toContinuousLinearMap.contMDiff.comp
      (hmul.comp ((hmul.comp (htr.prodMk_space hM)).prodMk_space hinv))

/-! ### The restricted actions of `O(p, q)` and `SO(p, q)` -/

section Indefinite

variable {p q : ℕ}

/-- The action of `O(p, q) ≤ GL(p + q, ℝ)` on bilinear forms, by restriction. -/
instance instDistribMulActionO :
    DistribMulAction (IndefOrthogonalGroup p q) (BilinFormSpace (p + q)) :=
  DistribMulAction.compHom (BilinFormSpace (p + q)) (IndefOrthogonalGroup p q).subtype

@[simp]
theorem indefOrthogonal_smul_val (g : IndefOrthogonalGroup p q) (M : BilinFormSpace (p + q)) :
    (g • M).val = (g⁻¹.val.val)ᵀ * M.val * g⁻¹.val.val := by
  rfl

instance instSMulCommClassO :
    SMulCommClass (IndefOrthogonalGroup p q) ℝ (BilinFormSpace (p + q)) where
  smul_comm g r M := smul_comm g.val r M

instance instContinuousSMulO :
    ContinuousSMul (IndefOrthogonalGroup p q) (BilinFormSpace (p + q)) where
  continuous_smul :=
    continuous_congr (f := fun g : IndefOrthogonalGroup p q ↦ g⁻¹.val.val)
      (Units.continuous_val.comp (continuous_subtype_val.comp continuous_inv))

/-- The action of `SO(p, q) ≤ SL(p + q, ℝ)` on bilinear forms: `g • M = (g⁻¹)ᵀ * M * g⁻¹`. -/
instance instSMulSO : SMul (IndefSpecialOrthogonalGroup p q) (BilinFormSpace (p + q)) where
  smul g M := ⟨(g⁻¹.val.val)ᵀ * M.val * g⁻¹.val.val⟩

@[simp]
theorem indefSpecialOrthogonal_smul_val (g : IndefSpecialOrthogonalGroup p q)
    (M : BilinFormSpace (p + q)) :
    (g • M).val = (g⁻¹.val.val)ᵀ * M.val * g⁻¹.val.val := by
  rfl

instance instDistribMulActionSO :
    DistribMulAction (IndefSpecialOrthogonalGroup p q) (BilinFormSpace (p + q)) where
  one_smul M := by ext : 1; simp
  mul_smul g h M := by ext : 1; simp [Matrix.mul_assoc]
  smul_zero g := by ext : 1; simp
  smul_add g M₁ M₂ := by ext : 1; simp [Matrix.mul_add, Matrix.add_mul]

instance instSMulCommClassSO :
    SMulCommClass (IndefSpecialOrthogonalGroup p q) ℝ (BilinFormSpace (p + q)) where
  smul_comm g r M := by ext : 1; simp

instance instContinuousSMulSO :
    ContinuousSMul (IndefSpecialOrthogonalGroup p q) (BilinFormSpace (p + q)) where
  continuous_smul :=
    continuous_congr (f := fun g : IndefSpecialOrthogonalGroup p q ↦ g⁻¹.val.val)
      (continuous_induced_dom.comp (continuous_subtype_val.comp continuous_inv))

/-- The standard bilinear form `η` of signature `(p, q)`, with matrix `etaMatrix p q`. -/
@[expose] def eta (p q : ℕ) : BilinFormSpace (p + q) := ⟨etaMatrix p q⟩

@[simp]
theorem eta_val (p q : ℕ) : (eta p q).val = etaMatrix p q := by
  rfl

end Indefinite

end BilinFormSpace

end Papers.arxiv_math_ph_0106007
