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

public import Mathlib.Geometry.Manifold.VectorBundle.Tangent
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import TauCeti.Geometry.Manifold.Orientation.TopForm
public import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Basic
public import Papers.arxiv_math_ph_0106007.LorentzCovering
public import Papers.arxiv_math_ph_0106007.PrincipalBundleFoundations

import Mathlib.Geometry.Manifold.Algebra.Structures
import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear
import TauCeti.Topology.Algebra.Module.FiniteDimension

/-!
# Metrics, orientations and frames (Subsections 4.1 to 4.3)

This module formalises, one tangent space at a time, the first three subsections of Section 4 of
`arXiv:math-ph/0106007v2`: a metric tensor of signature `(p, q)` on an `n`-manifold `M`, with
`n = p + q`, is the same thing as a reduction of the frame bundle `FM` to `O(p, q)`, and a metric
together with an orientation is the same thing as a reduction to `SO(p, q)`.

Everything here is fibrewise linear algebra. The smooth bundle structure on `FM` is constructed in
`LinearFrameBundle`, and the smoothness of the tensor fields obtained from a reduction is proved
in `SmoothFrameReductions`.

## Main definitions

* `LinearFrame I n M m`: a frame at `m`, that is a linear isomorphism `ℝⁿ ≃ T_m M`, with the right
  action `(f · g)(v) = f(g v)` of `GL(n, ℝ)`. This is the fibre of `FM` (Subsection 1.3).
* `PseudoRiemannianMetric I p q M` (**Definition 4.1**): a smooth symmetric nondegenerate
  `(0, 2)` tensor field with an orthonormal frame of signature `(p, q)` at every point.
* `ManifoldOrientation I n M` (the Definition of Subsection 4.1): a class of nowhere vanishing
  smooth `n`-forms up to multiplication by positive smooth functions.
  `ManifoldOrientation.toTauCetiOrientation` compares this with `TauCeti.Manifold.Orientation`.
* `OrthonormalFrame I g m` and `OrientedOrthonormalFrame I g ori m`: the fibres of the bundles
  `OM` and `SOM` of orthonormal and of positively oriented orthonormal frames.
* `metricBilinOfReduction` and `volumeFormOfReduction`: the bilinear form and the volume form on
  `T_m M` determined by a frame of a reduction.

## Main results

* `linearFrame_action_free`, `linearFrame_smul_transition`: `GL(n, ℝ)` acts freely and
  transitively on the frames at a point.
* `volumeForm_comp_mulVec`: an `n`-form evaluated on the frame `f · h` is `det h` times its
  value on `f`.
* From a metric to a reduction (Subsection 4.3): `isOrthonormalFrame_op_smul`,
  `orthonormalFrame_action_free`, `orthonormalFrame_action_transitive`, and the oriented versions
  `orientedOrthonormalFrame_action_free`, `orientedOrthonormalFrame_action_transitive`.
* From a reduction to a metric (Subsection 4.3): `metricBilinOfReduction_op_smul`,
  `metricBilinOfReduction_props`, `volumeFormOfReduction_op_smul`,
  `volumeFormOfReduction_ne_zero`.
* `flatPseudoRiemannianMetric`, `flatMinkowskiOrientation`: flat `ℝ^{p+q}` carries a metric of
  signature `(p, q)` and an orientation, so the definitions are not vacuous.
-/

public section

noncomputable section

open Bundle Matrix MulOpposite
open scoped Manifold ContDiff

namespace Papers.arxiv_math_ph_0106007

/-! ### Linear frames and the right action of `GL(n, ℝ)` -/

section LinearFrames

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  [TopologicalSpace M] [ChartedSpace H M]

/-- The continuous linear automorphism `v ↦ g v` of `ℝⁿ` given by `g ∈ GL(n, ℝ)`. -/
def glMulVecCLE {n : ℕ} (g : Matrix.GeneralLinearGroup (Fin n) ℝ) :
    (Fin n → ℝ) ≃L[ℝ] (Fin n → ℝ) :=
  (Matrix.toLin'OfInv (M := g⁻¹.val) (M' := g.val)
    (by rw [← Units.val_mul, inv_mul_cancel, Units.val_one])
    (by rw [← Units.val_mul, mul_inv_cancel, Units.val_one])).toContinuousLinearEquiv

@[simp]
theorem glMulVecCLE_apply {n : ℕ} (g : Matrix.GeneralLinearGroup (Fin n) ℝ) (v : Fin n → ℝ) :
    glMulVecCLE g v = g.val.mulVec v := by
  rfl

@[simp]
theorem glMulVecCLE_symm_apply {n : ℕ} (g : Matrix.GeneralLinearGroup (Fin n) ℝ) (v : Fin n → ℝ) :
    (glMulVecCLE g).symm v = g⁻¹.val.mulVec v := by
  rfl

/-- A linear frame at `m : M` is a continuous linear isomorphism `ℝⁿ ≃ T_m M`. Its values on the
standard basis vectors form a basis of `T_m M`. -/
abbrev LinearFrame (n : ℕ) (M : Type*) [TopologicalSpace M] [ChartedSpace H M] (m : M) : Type _ :=
  (Fin n → ℝ) ≃L[ℝ] TangentSpace I m

/-- The right action of `GL(n, ℝ)` on the frames at `m`, given by `(f · g)(v) = f(g v)`. -/
scoped instance instMulActionLinearFrame (n : ℕ) (m : M) :
    MulAction (Matrix.GeneralLinearGroup (Fin n) ℝ)ᵐᵒᵖ (LinearFrame I n M m) where
  smul g f := (glMulVecCLE g.unop).trans f
  one_smul f := by
    ext v
    -- Unfold right identity action on `LinearFrame`.
    change f (glMulVecCLE (1 : Matrix.GeneralLinearGroup (Fin n) ℝ) v) = f v
    rw [glMulVecCLE_apply, Units.val_one, Matrix.one_mulVec]
  mul_smul a b f := by
    ext v
    -- Unfold associativity of right `GL(n, ℝ)` action on `LinearFrame`.
    change f (glMulVecCLE (b.unop * a.unop) v) = f (glMulVecCLE b.unop (glMulVecCLE a.unop v))
    rw [glMulVecCLE_apply, glMulVecCLE_apply, glMulVecCLE_apply, Units.val_mul,
      Matrix.mulVec_mulVec]

@[simp]
theorem linearFrame_op_smul_apply {n : ℕ} {m : M} (g : Matrix.GeneralLinearGroup (Fin n) ℝ)
    (f : LinearFrame I n M m) (v : Fin n → ℝ) :
    (op g • f) v = f (g.val.mulVec v) := by
  rfl

@[simp]
theorem linearFrame_op_smul_symm_apply {n : ℕ} {m : M} (g : Matrix.GeneralLinearGroup (Fin n) ℝ)
    (f : LinearFrame I n M m) (u : TangentSpace I m) :
    (op g • f).symm u = g⁻¹.val.mulVec (f.symm u) := by
  rfl

/-- The matrix `g ∈ GL(n, ℝ)` of `f₁⁻¹ ∘ f₂`, for two frames `f₁, f₂` at the same point. It is the
unique `g` with `f₁ · g = f₂`; see `linearFrame_smul_transition` and `linearFrame_action_free`. -/
def linearFrameTransition {n : ℕ} {m : M} (f₁ f₂ : LinearFrame I n M m) :
    Matrix.GeneralLinearGroup (Fin n) ℝ :=
  let e : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ) := (f₂.trans f₁.symm).toLinearEquiv
  let A : Matrix (Fin n) (Fin n) ℝ := LinearMap.toMatrix' e.toLinearMap
  let B : Matrix (Fin n) (Fin n) ℝ := LinearMap.toMatrix' e.symm.toLinearMap
  { val := A
    inv := B
    val_inv := by
      rw [← LinearMap.toMatrix'_comp]
      have h : e.toLinearMap.comp e.symm.toLinearMap = LinearMap.id :=
        LinearMap.ext fun v ↦ e.apply_symm_apply v
      rw [h, LinearMap.toMatrix'_id]
    inv_val := by
      rw [← LinearMap.toMatrix'_comp]
      have h : e.symm.toLinearMap.comp e.toLinearMap = LinearMap.id :=
        LinearMap.ext fun v ↦ e.symm_apply_apply v
      rw [h, LinearMap.toMatrix'_id] }

/-- `GL(n, ℝ)` acts transitively on the frames at a point: `f₁ · g = f₂` for
`g = linearFrameTransition I f₁ f₂`. -/
theorem linearFrame_smul_transition {n : ℕ} {m : M} (f₁ f₂ : LinearFrame I n M m) :
    op (linearFrameTransition I f₁ f₂) • f₁ = f₂ := by
  ext v
  rw [linearFrame_op_smul_apply]
  have hmul : (linearFrameTransition I f₁ f₂).val.mulVec v = f₁.symm (f₂ v) := by
    dsimp only [linearFrameTransition]
    rw [← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']
    rfl
  rw [hmul, f₁.apply_symm_apply]

/-- `GL(n, ℝ)` acts freely on the frames at a point: if `f · g = f` then `g = 1`. -/
theorem linearFrame_action_free {n : ℕ} {m : M} (f : LinearFrame I n M m)
    {g : Matrix.GeneralLinearGroup (Fin n) ℝ} (h : op g • f = f) : g = 1 := by
  apply Units.ext
  ext i j
  have hv := congrArg (fun φ : LinearFrame I n M m ↦ φ (Pi.single j 1)) h
  rw [linearFrame_op_smul_apply] at hv
  have hinj : g.val.mulVec (Pi.single j 1) = Pi.single j 1 := f.injective hv
  have hij := congrFun hinj i
  rw [Matrix.mulVec_single] at hij
  simp only [Pi.smul_apply, op_smul_eq_mul, mul_one, Matrix.col_apply, Pi.single_apply] at hij
  rw [hij, Units.val_one, Matrix.one_apply]

end LinearFrames

/-! ### Subsection 4.1: metric tensors (Definition 4.1) and orientations -/

section MetricAndOrientation

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H)

/-- **Definition 4.1**: a metric tensor of signature `(p, q)` on a smooth manifold `M` is a
smooth symmetric nondegenerate `(0, 2)` tensor field `g`
(`TauCeti.Manifold.ContMDiffNondegenerateMetric`) such that every tangent space has a basis in
which `g` is the diagonal matrix `η` with `p` entries `+1` and `q` entries `-1`. -/
structure PseudoRiemannianMetric (p q : ℕ) (M : Type*)
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] where
  /-- The underlying smooth symmetric nondegenerate `(0, 2)` tensor field. -/
  metric : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M)
  /-- Every tangent space has a frame in which the metric is `η` (Definition 4.1, part 3). -/
  exists_orthonormalFrame : ∀ m : M,
    ∃ f : LinearFrame I (p + q) M m,
      ∀ i j : Fin (p + q),
        metric m (f (Pi.single i 1)) (f (Pi.single j 1)) = etaMatrix p q i j

variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- A frame `f` at `m` is orthonormal for the metric `g` of signature `(p, q)` if
`g(f e_i, f e_j) = η_{ij}` for all `i, j`. -/
@[expose] def IsOrthonormalFrame [IsManifold I ∞ M] {p q : ℕ}
    (g : PseudoRiemannianMetric I p q M) {m : M} (f : LinearFrame I (p + q) M m) : Prop :=
  ∀ i j : Fin (p + q), g.metric m (f (Pi.single i 1)) (f (Pi.single j 1)) = etaMatrix p q i j

/-- The form `η` is the bilinear form of the matrix `etaMatrix p q`. -/
private theorem etaForm_eq_toBilin' (p q : ℕ) (u v : Fin (p + q) → ℝ) :
    etaForm p q u v = Matrix.toBilin' (etaMatrix p q) u v := by
  rw [etaForm_eq_dotProduct, Matrix.toBilin'_apply']

/-- `η(e_i, e_j) = η_{ij}`. -/
private theorem etaForm_single_single (p q : ℕ) (i j : Fin (p + q)) :
    etaForm p q (Pi.single i 1) (Pi.single j 1) = etaMatrix p q i j := by
  rw [etaForm_eq_toBilin', Matrix.toBilin'_single]

/-- A frame `f` is orthonormal if and only if it is an isometry from `(ℝ^{p+q}, η)` to
`(T_m M, g)`: `g(f u, f v) = η(u, v)` for all `u, v`. -/
theorem isOrthonormalFrame_iff_etaForm [IsManifold I ∞ M] {p q : ℕ}
    (g : PseudoRiemannianMetric I p q M) {m : M} (f : LinearFrame I (p + q) M m) :
    IsOrthonormalFrame I g f ↔
      ∀ u v : Fin (p + q) → ℝ, g.metric m (f u) (f v) = etaForm p q u v := by
  refine ⟨fun hf u v ↦ ?_, fun h i j ↦ by rw [h, etaForm_single_single]⟩
  -- Two bilinear forms on `ℝ^{p+q}` that agree on the standard basis are equal.
  have h : (g.metric m).toBilinForm.comp f.toLinearMap f.toLinearMap =
      Matrix.toBilin' (etaMatrix p q) :=
    LinearMap.BilinForm.ext_basis (Pi.basisFun ℝ (Fin (p + q))) fun i j ↦ by
      rw [Pi.basisFun_apply, Pi.basisFun_apply, Matrix.toBilin'_single]
      exact hf i j
  rw [etaForm_eq_toBilin', ← h]
  rfl

/-- The equivalence relation on nowhere vanishing smooth `n`-forms used to define orientations
(Subsection 4.1): `vol₁ ∼ vol₂` if `vol₂ = c • vol₁` for a positive smooth function `c`. -/
def VolumeFormEquiv (n : ℕ) (M : Type*) [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I 1 M] :
    Setoid {vol : TauCeti.RoughForm I M ℝ n //
      TauCeti.IsSmoothForm I ∞ vol ∧ ∀ m, vol m ≠ 0} where
  r vol₁ vol₂ :=
    ∃ c : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ c ∧ (∀ m, 0 < c m) ∧
      ∀ m, vol₂.val m = c m • vol₁.val m
  iseqv :=
    { refl := fun _ ↦ ⟨fun _ ↦ 1, contMDiff_const, fun _ ↦ zero_lt_one,
        fun _ ↦ (one_smul ℝ _).symm⟩
      symm := fun ⟨c, hc_smooth, hc, h⟩ ↦
        ⟨fun m ↦ (c m)⁻¹,
          fun m ↦ ((contDiffAt_inv ℝ (hc m).ne').contMDiffAt.of_le le_top).comp m (hc_smooth m),
          fun m ↦ inv_pos.mpr (hc m),
          fun m ↦ by rw [h m, inv_smul_smul₀ (hc m).ne']⟩
      trans := fun ⟨c₁, hc₁_smooth, hc₁, h₁⟩ ⟨c₂, hc₂_smooth, hc₂, h₂⟩ ↦
        ⟨fun m ↦ c₂ m * c₁ m, hc₂_smooth.mul hc₁_smooth, fun m ↦ mul_pos (hc₂ m) (hc₁ m),
          fun m ↦ by rw [h₂ m, h₁ m, mul_smul]⟩ }

/-- **Definition of Subsection 4.1**: an orientation on a smooth `n`-manifold `M` is an
equivalence class `[vol]` of nowhere vanishing smooth `n`-forms, two forms being equivalent when
they differ by a positive smooth function. -/
abbrev ManifoldOrientation (n : ℕ) (M : Type*) [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I 1 M] : Type _ :=
  Quotient (VolumeFormEquiv I n M)

/-- An alternating `n`-form evaluated on the frame `f · h`, for `h ∈ GL(n, ℝ)`, is `det h` times
its value on the frame `f`. -/
theorem volumeForm_comp_mulVec {n : ℕ} {m : M}
    (vol : ContinuousAlternatingMap ℝ (TangentSpace I m) ℝ (Fin n))
    (f : LinearFrame I n M m) (h : Matrix.GeneralLinearGroup (Fin n) ℝ) :
    vol (fun j ↦ (op h • f) (Pi.single j 1)) =
      h.val.det * vol (fun j ↦ f (Pi.single j 1)) := by
  -- Pull `vol` back to `ℝⁿ` along `f`; there an alternating `n`-form composed with a linear
  -- map is multiplied by the determinant of that map.
  let pulled : ContinuousAlternatingMap ℝ (Fin n → ℝ) ℝ (Fin n) :=
    vol.compContinuousLinearMap f.toContinuousLinearMap
  have hdet := pulled.compContinuousLinearMap_apply_basis (Pi.basisFun ℝ (Fin n))
    (glMulVecCLE h).toContinuousLinearMap
  have hdet_mat : (glMulVecCLE h).toContinuousLinearMap.toLinearMap.det = h.val.det := by
    have hlin : (glMulVecCLE h).toContinuousLinearMap.toLinearMap = Matrix.toLin' h.val := by
      ext v i; rfl
    rw [hlin, LinearMap.det_toLin']
  rw [hdet_mat] at hdet
  have hbasis : ∀ j : Fin n, Pi.basisFun ℝ (Fin n) j = Pi.single j (1 : ℝ) := fun j ↦ by
    rw [Pi.basisFun_apply]
  have hlhs : vol (fun j ↦ (op h • f) (Pi.single j 1)) =
      (pulled.compContinuousLinearMap (glMulVecCLE h).toContinuousLinearMap)
        (Pi.basisFun ℝ (Fin n)) := by
    simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply, pulled]
    congr 1; funext j; dsimp only [Function.comp_apply]; rw [hbasis j]; rfl
  have hrhs : vol (fun j ↦ f (Pi.single j 1)) = pulled (Pi.basisFun ℝ (Fin n)) := by
    simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply, pulled]
    congr 1; funext j; dsimp only [Function.comp_apply]; rw [hbasis j]; rfl
  rw [hlhs, hrhs]
  exact hdet

/-- A frame `f` at `m` is positively oriented for the orientation `[vol]` if
`vol_m(f e_1, ..., f e_n) > 0`. This does not depend on the representative `vol`. -/
def ManifoldOrientation.IsPositivelyOriented [IsManifold I 1 M] {n : ℕ}
    (ori : ManifoldOrientation I n M) {m : M} (f : LinearFrame I n M m) : Prop :=
  Quotient.liftOn ori (fun vol ↦ 0 < vol.val m (fun i ↦ f (Pi.single i 1)))
    fun vol₁ vol₂ ⟨c, _, hc, h⟩ ↦ by
      apply propext
      rw [h m]
      exact (mul_pos_iff_of_pos_left (hc m)).symm

@[simp]
theorem ManifoldOrientation.isPositivelyOriented_mk [IsManifold I 1 M] {n : ℕ}
    (vol : {vol : TauCeti.RoughForm I M ℝ n //
      TauCeti.IsSmoothForm I ∞ vol ∧ ∀ m, vol m ≠ 0}) {m : M}
    (f : LinearFrame I n M m) :
    ManifoldOrientation.IsPositivelyOriented I (Quotient.mk _ vol) f ↔
      0 < vol.val m (fun i ↦ f (Pi.single i 1)) :=
  Iff.rfl

/-- For `h ∈ GL(n, ℝ)` with `det h > 0`, the frame `f · h` is positively oriented if and only if
`f` is. -/
theorem ManifoldOrientation.isPositivelyOriented_op_smul [IsManifold I 1 M] {n : ℕ}
    (ori : ManifoldOrientation I n M) {m : M} (f : LinearFrame I n M m)
    {h : Matrix.GeneralLinearGroup (Fin n) ℝ} (hdet : 0 < h.val.det) :
    ori.IsPositivelyOriented I (op h • f) ↔ ori.IsPositivelyOriented I f := by
  refine Quotient.inductionOn ori fun vol ↦ ?_
  simp only [isPositivelyOriented_mk, volumeForm_comp_mulVec]
  exact mul_pos_iff_of_pos_left hdet

/-- The `TauCeti.Manifold.Orientation` determined by a `ManifoldOrientation`: the orientation
`TauCeti.Manifold.Orientation.ofTopForm` of any representative volume form, which does not depend
on the representative. -/
def ManifoldOrientation.toTauCetiOrientation [FiniteDimensional ℝ E] [IsManifold I 1 M] {n : ℕ}
    (hn : Module.finrank ℝ E = n) (ori : ManifoldOrientation I n M) :
    TauCeti.Manifold.Orientation I M (Fin n) :=
  Quotient.liftOn ori
    (fun vol ↦ TauCeti.Manifold.Orientation.ofTopForm (I := I) hn vol.val
      (vol.property.left.of_le (by simp)) vol.property.right)
    fun vol₁ vol₂ ⟨c, _, hc, h⟩ ↦ by
      ext x
      let b : Module.Basis (Fin n) ℝ (TangentSpace I x) :=
        (trivializationAt E (TangentSpace I) x).basisAt (Module.finBasisOfFinrankEq ℝ E hn)
          (FiberBundle.mem_baseSet_trivializationAt' x)
      have h1 := TauCeti.Manifold.Orientation.orientation_eq_ite_orientationAt_ofTopForm
        (I := I) hn (vol₁.property.left.of_le (by simp)) vol₁.property.right b
      have h2 := TauCeti.Manifold.Orientation.orientation_eq_ite_orientationAt_ofTopForm
        (I := I) hn (vol₂.property.left.of_le (by simp)) vol₂.property.right b
      have hpos : 0 < vol₂.val x b ↔ 0 < vol₁.val x b := by
        rw [h x, ContinuousAlternatingMap.smul_apply, smul_eq_mul, mul_pos_iff_of_pos_left (hc x)]
      by_cases hp : 0 < vol₁.val x b
      · rw [ite_eq_left hp] at h1
        rw [ite_eq_left (hpos.mpr hp)] at h2
        exact h1.symm.trans h2
      · rw [ite_eq_right hp] at h1
        rw [ite_eq_right (mt hpos.mp hp)] at h2
        have hneg := h1.symm.trans h2
        simpa using congrArg Neg.neg hneg

/-- A frame `f` at `m` is positively oriented for `ori` if and only if the basis `(f e_i)` of
`T_m M` has the orientation that `ori.toTauCetiOrientation` assigns to `m`. -/
theorem ManifoldOrientation.toTauCetiOrientation_basis_iff [FiniteDimensional ℝ E]
    [IsManifold I 1 M] {n : ℕ} (hn : Module.finrank ℝ E = n)
    (ori : ManifoldOrientation I n M) {m : M} (f : LinearFrame I n M m) :
    ((Pi.basisFun ℝ (Fin n)).map f.toLinearEquiv).orientation =
        (ori.toTauCetiOrientation I hn).orientationAt m ↔
      ori.IsPositivelyOriented I f := by
  refine Quotient.inductionOn ori fun vol ↦ ?_
  -- Unfold `ManifoldOrientation.toTauCetiOrientation` on a quotient representative.
  change _ = (TauCeti.Manifold.Orientation.ofTopForm (I := I) hn vol.val
    (vol.property.left.of_le (by simp)) vol.property.right).orientationAt m ↔ _
  rw [TauCeti.Manifold.Orientation.orientation_eq_orientationAt_ofTopForm_iff,
    isPositivelyOriented_mk]
  have hfun : ⇑((Pi.basisFun ℝ (Fin n)).map f.toLinearEquiv) =
      fun i : Fin n ↦ f (Pi.single i 1) := by
    funext i
    simp [Module.Basis.map_apply, Pi.basisFun_apply]
  rw [hfun]

end MetricAndOrientation

/-! ### Subsection 4.3: from a metric and an orientation to orthonormal frames -/

section OrthonormalFrames

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  [TopologicalSpace M] [ChartedSpace H M]

/-- A matrix `A` with `Aᵀ η A = η` preserves the form `η`. -/
private theorem etaForm_mulVec_of_eq {p q : ℕ} (A : Matrix (Fin (p + q)) (Fin (p + q)) ℝ)
    (hA : Aᵀ * etaMatrix p q * A = etaMatrix p q) (u v : Fin (p + q) → ℝ) :
    etaForm p q (A.mulVec u) (A.mulVec v) = etaForm p q u v := by
  rw [etaForm_eq_dotProduct, etaForm_eq_dotProduct]
  calc A.mulVec u ⬝ᵥ (etaMatrix p q).mulVec (A.mulVec v)
      = (A.mulVec u) ᵥ* etaMatrix p q ⬝ᵥ A.mulVec v := Matrix.dotProduct_mulVec _ _ _
    _ = (u ᵥ* Aᵀ) ᵥ* etaMatrix p q ⬝ᵥ A.mulVec v := by rw [Matrix.vecMul_transpose]
    _ = u ᵥ* (Aᵀ * etaMatrix p q) ⬝ᵥ A.mulVec v := by rw [Matrix.vecMul_vecMul]
    _ = (u ᵥ* (Aᵀ * etaMatrix p q)) ᵥ* A ⬝ᵥ v := Matrix.dotProduct_mulVec _ _ _
    _ = u ᵥ* (Aᵀ * etaMatrix p q * A) ⬝ᵥ v := by rw [Matrix.vecMul_vecMul]
    _ = u ᵥ* etaMatrix p q ⬝ᵥ v := by rw [hA]
    _ = u ⬝ᵥ (etaMatrix p q).mulVec v := (Matrix.dotProduct_mulVec _ _ _).symm

/-- The entries of `Aᵀ η A` are the values of `η` on the columns of `A`. -/
private theorem etaForm_mulVec_single_single {p q : ℕ}
    (A : Matrix (Fin (p + q)) (Fin (p + q)) ℝ) (i j : Fin (p + q)) :
    etaForm p q (A.mulVec (Pi.single i 1)) (A.mulVec (Pi.single j 1)) =
      (Aᵀ * etaMatrix p q * A) i j := by
  simp only [etaForm, Matrix.mulVec_single, Pi.smul_apply, op_smul_eq_mul,
    mul_one, Matrix.col_apply, Matrix.mul_apply, Matrix.transpose_apply,
    etaMatrix, Matrix.diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]
  exact Finset.sum_congr rfl fun r _ ↦ by ring

/-- An element of `O(p, q)` has determinant `±1`. -/
private theorem det_sq_eq_one_of_mem_indefOrthogonalGroup {p q : ℕ}
    (h : IndefOrthogonalGroup p q) : h.val.val.det ^ 2 = 1 := by
  have hdet := congrArg Matrix.det ((mem_indefOrthogonalGroup_iff).mp h.property)
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose] at hdet
  have heta : (etaMatrix p q).det ≠ 0 := fun h0 ↦ by
    simpa [h0] using congrArg Matrix.det (etaMatrix_sq p q)
  exact mul_right_cancel₀ heta (by linear_combination hdet)

/-- **Subsection 4.3**: the right action of `h ∈ O(p, q)` takes orthonormal frames to orthonormal
frames. -/
theorem isOrthonormalFrame_op_smul [IsManifold I ∞ M] {p q : ℕ}
    (g : PseudoRiemannianMetric I p q M) {m : M} {f : LinearFrame I (p + q) M m}
    (hf : IsOrthonormalFrame I g f) (h : IndefOrthogonalGroup p q) :
    IsOrthonormalFrame I g (op h.val • f) := by
  rw [isOrthonormalFrame_iff_etaForm] at hf ⊢
  intro u v
  rw [linearFrame_op_smul_apply, linearFrame_op_smul_apply, hf]
  exact etaForm_mulVec_of_eq h.val.val ((mem_indefOrthogonalGroup_iff).mp h.property) u v

/-- The fibre at `m` of the bundle `OM` of orthonormal frames of the metric `g`. -/
abbrev OrthonormalFrame [IsManifold I ∞ M] {p q : ℕ}
    (g : PseudoRiemannianMetric I p q M) (m : M) : Type _ :=
  {f : LinearFrame I (p + q) M m // IsOrthonormalFrame I g f}

/-- The right action of `O(p, q)` on orthonormal frames, restricting that of `GL(p + q, ℝ)` on
all frames. -/
scoped instance instMulActionOrthonormalFrame [IsManifold I ∞ M] {p q : ℕ}
    (g : PseudoRiemannianMetric I p q M) (m : M) :
    MulAction (IndefOrthogonalGroup p q)ᵐᵒᵖ (OrthonormalFrame I g m) where
  smul h f := ⟨op h.unop.val • f.val, isOrthonormalFrame_op_smul I g f.property h.unop⟩
  one_smul f := Subtype.ext (by
    -- Unfold right identity action of `O(p, q)` on orthonormal frames.
    change op (1 : Matrix.GeneralLinearGroup (Fin (p + q)) ℝ) • f.val = f.val
    rw [op_one, one_smul])
  mul_smul a b f := Subtype.ext (by
    -- Unfold associativity of right `O(p, q)`-action on orthonormal frames.
    change op (b.unop.val * a.unop.val) • f.val = op a.unop.val • op b.unop.val • f.val
    rw [op_mul, mul_smul])

/-- **Subsection 4.3**: `O(p, q)` acts freely on the orthonormal frames at a point. -/
theorem orthonormalFrame_action_free [IsManifold I ∞ M] {p q : ℕ}
    (g : PseudoRiemannianMetric I p q M) {m : M} (f : OrthonormalFrame I g m)
    {h : IndefOrthogonalGroup p q} (hh : op h • f = f) : h = 1 :=
  Subtype.ext (linearFrame_action_free I f.val (congrArg Subtype.val hh))

/-- **Subsection 4.3**: `O(p, q)` acts transitively on the orthonormal frames at a point. The
matrix `k` taking one orthonormal frame to another satisfies `kᵀ η k = η`, since both frames are
isometries from `(ℝ^{p+q}, η)`. -/
theorem orthonormalFrame_action_transitive [IsManifold I ∞ M] {p q : ℕ}
    (g : PseudoRiemannianMetric I p q M) {m : M} (f₁ f₂ : OrthonormalFrame I g m) :
    ∃ h : IndefOrthogonalGroup p q, op h • f₁ = f₂ := by
  let k : Matrix.GeneralLinearGroup (Fin (p + q)) ℝ := linearFrameTransition I f₁.val f₂.val
  have hk : op k • f₁.val = f₂.val := linearFrame_smul_transition I f₁.val f₂.val
  have hf : ∀ v, f₁.val (k.val.mulVec v) = f₂.val v := fun v ↦ by
    rw [← linearFrame_op_smul_apply, hk]
  refine ⟨⟨k, (mem_indefOrthogonalGroup_iff).mpr ?_⟩, Subtype.ext hk⟩
  ext i j
  rw [← etaForm_mulVec_single_single,
    ← (isOrthonormalFrame_iff_etaForm I g f₁.val).mp f₁.property, hf, hf]
  exact f₂.property i j

/-- The fibre at `m` of the bundle of positively oriented orthonormal frames of the metric `g`
and the orientation `ori`. -/
abbrev OrientedOrthonormalFrame [IsManifold I ∞ M] {p q : ℕ}
    (g : PseudoRiemannianMetric I p q M) (ori : ManifoldOrientation I (p + q) M) (m : M) :
    Type _ :=
  {f : LinearFrame I (p + q) M m //
    IsOrthonormalFrame I g f ∧ ori.IsPositivelyOriented I f}

/-- The right action of `SO(p, q)` on positively oriented orthonormal frames. -/
scoped instance instMulActionOrientedOrthonormalFrame [IsManifold I ∞ M] {p q : ℕ}
    (g : PseudoRiemannianMetric I p q M) (ori : ManifoldOrientation I (p + q) M) (m : M) :
    MulAction (IndefSpecialOrthogonalGroup p q)ᵐᵒᵖ (OrientedOrthonormalFrame I g ori m) where
  smul h f :=
    ⟨op (Matrix.SpecialLinearGroup.toGL h.unop.val) • f.val,
      isOrthonormalFrame_op_smul I g f.property.left
        ⟨Matrix.SpecialLinearGroup.toGL h.unop.val,
          (mem_indefOrthogonalGroup_iff).mpr
            ((mem_indefSpecialOrthogonalGroup_iff).mp h.unop.property)⟩,
      (ori.isPositivelyOriented_op_smul I f.val (by
        have hdet : (Matrix.SpecialLinearGroup.toGL h.unop.val).val.det = 1 := h.unop.val.property
        linarith)).mpr f.property.right⟩
  one_smul f := Subtype.ext (by
    -- Unfold right identity action of `SO(p, q)` on oriented orthonormal frames.
    change op (Matrix.SpecialLinearGroup.toGL (1 : Matrix.SpecialLinearGroup (Fin (p + q)) ℝ)) •
      f.val = f.val
    rw [map_one, op_one, one_smul])
  mul_smul a b f := Subtype.ext (by
    -- Unfold right multiplication action of `SO(p, q)` on oriented orthonormal frames.
    change op (Matrix.SpecialLinearGroup.toGL (b.unop.val * a.unop.val)) • f.val =
      op (Matrix.SpecialLinearGroup.toGL a.unop.val) •
        op (Matrix.SpecialLinearGroup.toGL b.unop.val) • f.val
    rw [map_mul, op_mul, mul_smul])

/-- **Subsection 4.3**: `SO(p, q)` acts freely on the positively oriented orthonormal frames at a
point. -/
theorem orientedOrthonormalFrame_action_free [IsManifold I ∞ M] {p q : ℕ}
    (g : PseudoRiemannianMetric I p q M) (ori : ManifoldOrientation I (p + q) M) {m : M}
    (f : OrientedOrthonormalFrame I g ori m)
    {h : IndefSpecialOrthogonalGroup p q} (hh : op h • f = f) : h = 1 := by
  have hgl : Matrix.SpecialLinearGroup.toGL h.val = 1 :=
    linearFrame_action_free I f.val (congrArg Subtype.val hh)
  apply Subtype.ext
  apply Subtype.ext
  exact congrArg Units.val hgl

/-- **Subsection 4.3**: `SO(p, q)` acts transitively on the positively oriented orthonormal frames
at a point. The element of `O(p, q)` taking one such frame to another has determinant `±1`, and
the sign is positive because both frames are positively oriented. -/
theorem orientedOrthonormalFrame_action_transitive [IsManifold I ∞ M] {p q : ℕ}
    (g : PseudoRiemannianMetric I p q M) (ori : ManifoldOrientation I (p + q) M) {m : M}
    (f₁ f₂ : OrientedOrthonormalFrame I g ori m) :
    ∃ h : IndefSpecialOrthogonalGroup p q, op h • f₁ = f₂ := by
  obtain ⟨h, hh⟩ := orthonormalFrame_action_transitive I g
    ⟨f₁.val, f₁.property.left⟩ ⟨f₂.val, f₂.property.left⟩
  have hval : op h.val • f₁.val = f₂.val := congrArg Subtype.val hh
  have hdet_pos : 0 < h.val.val.det := by
    obtain ⟨vol, rfl⟩ := Quotient.exists_rep ori
    have hpos1 : 0 < vol.val m (fun i ↦ f₁.val (Pi.single i 1)) := f₁.property.right
    have hpos2 : 0 < vol.val m (fun i ↦ f₂.val (Pi.single i 1)) := f₂.property.right
    rw [← hval, volumeForm_comp_mulVec] at hpos2
    exact pos_of_mul_pos_left hpos2 hpos1.le
  have hdet_one : h.val.val.det = 1 :=
    (sq_eq_one_iff.mp (det_sq_eq_one_of_mem_indefOrthogonalGroup h)).resolve_right
      fun hm1 ↦ by linarith
  let hSL : Matrix.SpecialLinearGroup (Fin (p + q)) ℝ := ⟨h.val.val, hdet_one⟩
  have hSL_mem : hSL ∈ IndefSpecialOrthogonalGroup p q :=
    (mem_indefSpecialOrthogonalGroup_iff).mpr ((mem_indefOrthogonalGroup_iff).mp h.property)
  have htoGL : Matrix.SpecialLinearGroup.toGL hSL = h.val := Units.ext rfl
  exact ⟨⟨hSL, hSL_mem⟩, Subtype.ext (by
    -- Unfold right `SO(p, q)` action on the underlying linear frame.
    change op (Matrix.SpecialLinearGroup.toGL hSL) • f₁.val = f₂.val
    rw [htoGL, hval])⟩

end OrthonormalFrames

/-! ### Subsection 4.3: from a reduction of the frame bundle to a metric and an orientation

Here `OM` is any family of sets with a fibrewise map `r : OM m → LinearFrame I (p + q) M m`,
thought of as a reduction of the frame bundle. The constructions are pointwise; smoothness of
the resulting tensor fields is proved in `SmoothFrameReductions`. -/

section OfReduction

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  [TopologicalSpace M] [ChartedSpace H M]

/-- The form `η` of signature `(p, q)` as a continuous bilinear map on `ℝ^{p+q}`. -/
def etaContinuousBilin (p q : ℕ) :
    (Fin (p + q) → ℝ) →L[ℝ] (Fin (p + q) → ℝ) →L[ℝ] ℝ :=
  (Matrix.toBilin' (etaMatrix p q)).toContinuousBilinearMap

@[simp]
theorem etaContinuousBilin_apply (p q : ℕ) (u v : Fin (p + q) → ℝ) :
    etaContinuousBilin p q u v = etaForm p q u v :=
  (etaForm_eq_toBilin' p q u v).symm

/-- **Subsection 4.3**: the bilinear form on `T_m M` determined by a frame `r f` of a reduction,
`g_m(u, v) = η((r f)⁻¹ u, (r f)⁻¹ v)`. It is the form for which `r f` is orthonormal, and it does
not depend on `f` when the reduction is to `O(p, q)` (`metricBilinOfReduction_op_smul`). -/
def metricBilinOfReduction {p q : ℕ} {OM : M → Type*}
    (r : ∀ m, OM m → LinearFrame I (p + q) M m)
    {m : M} (f : OM m) :
    TangentSpace I m →L[ℝ] TangentSpace I m →L[ℝ] ℝ :=
  haveI : FiniteDimensional ℝ (TangentSpace I m) :=
    Module.Finite.equiv (r m f).toLinearEquiv
  let φ : TangentSpace I m →L[ℝ] (Fin (p + q) → ℝ) := (r m f).symm.toContinuousLinearMap
  let L : TangentSpace I m →ₗ[ℝ] (TangentSpace I m →L[ℝ] ℝ) :=
    { toFun := fun u ↦ (etaContinuousBilin p q (φ u)).comp φ
      map_add' := fun u₁ u₂ ↦ by
        ext v
        simp only [map_add, ContinuousLinearMap.add_comp, add_apply]
      map_smul' := fun c u ↦ by
        ext v
        simp only [map_smul, ContinuousLinearMap.smul_comp, smul_apply,
          RingHom.id_apply] }
  { toLinearMap := L
    cont := LinearMap.continuous_of_finiteDimensional L }

@[simp]
theorem metricBilinOfReduction_apply {p q : ℕ} {OM : M → Type*}
    (r : ∀ m, OM m → LinearFrame I (p + q) M m)
    {m : M} (f : OM m) (u v : TangentSpace I m) :
    metricBilinOfReduction I r f u v = etaForm p q ((r m f).symm u) ((r m f).symm v) :=
  etaContinuousBilin_apply p q _ _

/-- **Subsection 4.3**: the form `metricBilinOfReduction I r f` is unchanged when `f` is replaced
by `f · h` for `h ∈ O(p, q)`, so an `O(p, q)`-reduction determines a bilinear form on each
tangent space. -/
theorem metricBilinOfReduction_op_smul {p q : ℕ} {OM : M → Type*}
    [∀ m, MulAction (IndefOrthogonalGroup p q)ᵐᵒᵖ (OM m)]
    (r : ∀ m, OM m → LinearFrame I (p + q) M m)
    (hr : ∀ m (f : OM m) (h : IndefOrthogonalGroup p q), r m (op h • f) = op h.val • r m f)
    {m : M} (f : OM m) (h : IndefOrthogonalGroup p q) :
    metricBilinOfReduction I r (op h • f) = metricBilinOfReduction I r f := by
  ext u v
  rw [metricBilinOfReduction_apply, metricBilinOfReduction_apply, hr m f h,
    linearFrame_op_smul_symm_apply, linearFrame_op_smul_symm_apply]
  exact etaForm_mulVec_of_eq (h.val⁻¹).val ((mem_indefOrthogonalGroup_iff).mp (h⁻¹).property)
    ((r m f).symm u) ((r m f).symm v)

/-- The form `η` is symmetric. -/
private theorem etaForm_comm (p q : ℕ) (u v : Fin (p + q) → ℝ) :
    etaForm p q u v = etaForm p q v u :=
  Finset.sum_congr rfl fun i _ ↦ by ring

/-- `η(u, e_i) = η_{ii} u_i`. -/
private theorem etaForm_single_right (p q : ℕ) (u : Fin (p + q) → ℝ) (i : Fin (p + q)) :
    etaForm p q u (Pi.single i 1) = etaDiag p q i * u i := by
  simp only [etaForm, Pi.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- **Subsection 4.3**: the form `metricBilinOfReduction I r f` is symmetric and nondegenerate,
and the frame `r f` is `(p, q)`-orthonormal for it. -/
theorem metricBilinOfReduction_props {p q : ℕ} {OM : M → Type*}
    (r : ∀ m, OM m → LinearFrame I (p + q) M m)
    {m : M} (f : OM m) :
    (metricBilinOfReduction I r f).toBilinForm.IsSymm ∧
    (metricBilinOfReduction I r f).toBilinForm.Nondegenerate ∧
    (∀ i j : Fin (p + q),
      metricBilinOfReduction I r f (r m f (Pi.single i 1)) (r m f (Pi.single j 1)) =
        etaMatrix p q i j) := by
  have hsymm : ∀ u v : TangentSpace I m,
      metricBilinOfReduction I r f u v = metricBilinOfReduction I r f v u := fun u v ↦ by
    rw [metricBilinOfReduction_apply, metricBilinOfReduction_apply, etaForm_comm]
  -- If `g(u, v) = 0` for all `v`, test against `v = r f (e_i)` to get `η_{ii} u_i = 0`.
  have hsep : ∀ u : TangentSpace I m,
      (∀ v : TangentSpace I m, metricBilinOfReduction I r f u v = 0) → u = 0 := fun u hu ↦ by
    apply (r m f).symm.injective
    rw [map_zero]
    ext i
    have hi := hu (r m f (Pi.single i 1))
    rw [metricBilinOfReduction_apply, (r m f).symm_apply_apply, etaForm_single_right] at hi
    have he : etaDiag p q i ≠ 0 := fun h0 ↦ by simpa [h0] using etaDiag_mul_self p q i
    exact (mul_eq_zero.mp hi).resolve_left he
  refine ⟨⟨hsymm⟩, ⟨hsep, fun v hv ↦ hsep v fun u ↦ (hsymm v u).trans (hv u)⟩, fun i j ↦ ?_⟩
  rw [metricBilinOfReduction_apply, (r m f).symm_apply_apply, (r m f).symm_apply_apply,
    etaForm_single_single]

/-- The determinant as a continuous alternating `n`-form on `ℝⁿ`:
`(v₁, ..., v_n) ↦ det (v_i)_j`. -/
private def detContinuousAlt (n : ℕ) :
    ContinuousAlternatingMap ℝ (Fin n → ℝ) ℝ (Fin n) :=
  AlternatingMap.toContinuousAlternatingMap (Matrix.detRowAlternating (R := ℝ) (n := Fin n))

private theorem detContinuousAlt_apply (n : ℕ) (v : Fin n → Fin n → ℝ) :
    detContinuousAlt n v = Matrix.det (Matrix.of v) :=
  congrFun (AlternatingMap.coe_toContinuousAlternatingMap _) v

/-- The determinant form takes the value `1` on the standard basis. -/
private theorem detContinuousAlt_single (n : ℕ) :
    detContinuousAlt n (fun i : Fin n ↦ Pi.single i 1) = 1 := by
  have hmat : (Matrix.of fun i j : Fin n ↦ (Pi.single i (1 : ℝ) : Fin n → ℝ) j) = 1 := by
    ext i j
    rw [Matrix.of_apply, Pi.single_apply, Matrix.one_apply]
    simp only [eq_comm]
  exact (detContinuousAlt_apply n _).trans ((congrArg Matrix.det hmat).trans Matrix.det_one)

/-- **Subsection 4.3**: the alternating `(p + q)`-form on `T_m M` determined by a frame `r f` of
a reduction, `vol_m(v₁, ..., v_n) = det ((r f)⁻¹ v_i)_j`. It takes the value `1` on the frame
`r f`, and it does not depend on `f` when the reduction is to `SO(p, q)`
(`volumeFormOfReduction_op_smul`). -/
def volumeFormOfReduction {p q : ℕ} {OM : M → Type*}
    (r : ∀ m, OM m → LinearFrame I (p + q) M m)
    {m : M} (f : OM m) :
    ContinuousAlternatingMap ℝ (TangentSpace I m) ℝ (Fin (p + q)) :=
  (detContinuousAlt (p + q)).compContinuousLinearMap (r m f).symm.toContinuousLinearMap

@[simp]
theorem volumeFormOfReduction_apply {p q : ℕ} {OM : M → Type*}
    (r : ∀ m, OM m → LinearFrame I (p + q) M m)
    {m : M} (f : OM m) (v : Fin (p + q) → TangentSpace I m) :
    volumeFormOfReduction I r f v = Matrix.det (Matrix.of fun i j ↦ ((r m f).symm (v i)) j) :=
  detContinuousAlt_apply (p + q) fun i ↦ (r m f).symm (v i)

/-- **Subsection 4.3**: the form `volumeFormOfReduction I r f` is unchanged when `f` is replaced
by `f · h` for `h ∈ SO(p, q)`, since `det h⁻¹ = 1`. So an `SO(p, q)`-reduction determines a
volume form on each tangent space. -/
theorem volumeFormOfReduction_op_smul {p q : ℕ} {OM : M → Type*}
    [∀ m, MulAction (IndefSpecialOrthogonalGroup p q)ᵐᵒᵖ (OM m)]
    (r : ∀ m, OM m → LinearFrame I (p + q) M m)
    (hr : ∀ m (f : OM m) (h : IndefSpecialOrthogonalGroup p q),
      r m (op h • f) = op (Matrix.SpecialLinearGroup.toGL h.val) • r m f)
    {m : M} (f : OM m) (h : IndefSpecialOrthogonalGroup p q) :
    volumeFormOfReduction I r (op h • f) = volumeFormOfReduction I r f := by
  ext v
  rw [volumeFormOfReduction_apply, volumeFormOfReduction_apply, hr m f h]
  -- The rows `(r (f · h))⁻¹ v_i` are `h⁻¹ ((r f)⁻¹ v_i)`, so the matrix is multiplied by `(h⁻¹)ᵀ`.
  have hmat : (Matrix.of fun i j ↦
        ((op (Matrix.SpecialLinearGroup.toGL h.val) • r m f).symm (v i)) j) =
      (Matrix.of fun i j ↦ ((r m f).symm (v i)) j) *
        (Matrix.SpecialLinearGroup.toGL h.val)⁻¹.valᵀ := by
    ext i j
    rw [Matrix.of_apply, linearFrame_op_smul_symm_apply, Matrix.mul_apply]
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply]
    exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  have hdet : (Matrix.SpecialLinearGroup.toGL h.val)⁻¹.val.det = 1 := by
    rw [← map_inv]
    exact (h.val⁻¹).property
  rw [hmat, Matrix.det_mul, Matrix.det_transpose, hdet, mul_one]

/-- The form `volumeFormOfReduction I r f` takes the value `1` on the frame `r f`. -/
theorem volumeFormOfReduction_apply_frame {p q : ℕ} {OM : M → Type*}
    (r : ∀ m, OM m → LinearFrame I (p + q) M m)
    {m : M} (f : OM m) :
    volumeFormOfReduction I r f (fun i ↦ r m f (Pi.single i 1)) = 1 := by
  have hrows : (fun i ↦ (r m f).symm (r m f (Pi.single i 1))) = fun i ↦ Pi.single i 1 :=
    funext fun i ↦ (r m f).symm_apply_apply _
  exact (congrArg (detContinuousAlt (p + q)) hrows).trans (detContinuousAlt_single (p + q))

/-- The form `volumeFormOfReduction I r f` is nonzero. -/
theorem volumeFormOfReduction_ne_zero {p q : ℕ} {OM : M → Type*}
    (r : ∀ m, OM m → LinearFrame I (p + q) M m)
    {m : M} (f : OM m) :
    volumeFormOfReduction I r f ≠ 0 := by
  intro h0
  have h1 := volumeFormOfReduction_apply_frame I r f
  rw [h0] at h1
  exact zero_ne_one h1

end OfReduction

/-! ### Non-vacuity witnesses: flat space `(ℝ^{p+q}, η)` -/

section FlatWitnesses

/-- On a vector space `F`, regarded as a manifold modelled on itself, the trivialisations of the
tangent bundle are the identity on fibres. -/
private theorem trivializationAt_symm_model {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (x y w : F) :
    (trivializationAt F (TangentSpace 𝓘(ℝ, F)) x).symm y w = w := by
  have hy : y ∈ (trivializationAt F (TangentSpace 𝓘(ℝ, F)) x).baseSet := Set.mem_univ y
  exact (Trivialization.symmL_apply (trivializationAt F (TangentSpace 𝓘(ℝ, F)) x) hy w).symm.trans
    (congrArg (fun L : F →L[ℝ] F ↦ L w) (TangentBundle.symmL_model_space (𝕜 := ℝ) x y))

/-- Non-vacuity witness for `PseudoRiemannianMetric`: flat `ℝ^{p + q}` with the constant bilinear
form `η` of signature `(p, q)`. The standard basis is an orthonormal frame at every point. -/
def flatPseudoRiemannianMetric (p q : ℕ) :
    PseudoRiemannianMetric 𝓘(ℝ, Fin (p + q) → ℝ) p q (Fin (p + q) → ℝ) :=
  let η : (Fin (p + q) → ℝ) →L[ℝ] (Fin (p + q) → ℝ) →L[ℝ] ℝ := etaContinuousBilin p q
  let s : ∀ x : Fin (p + q) → ℝ,
      TangentSpace 𝓘(ℝ, Fin (p + q) → ℝ) x →L[ℝ]
        TangentSpace 𝓘(ℝ, Fin (p + q) → ℝ) x →L[ℝ] ℝ :=
    fun _ ↦ η
  -- `η` is the form attached to the identity frame, so the pointwise properties are those of
  -- `metricBilinOfReduction`.
  have hprops : ∀ m : Fin (p + q) → ℝ,
      (s m).toBilinForm.IsSymm ∧ (s m).toBilinForm.Nondegenerate ∧
        ∀ i j : Fin (p + q), s m (Pi.single i 1) (Pi.single j 1) = etaMatrix p q i j := fun m ↦ by
    have hp := metricBilinOfReduction_props 𝓘(ℝ, Fin (p + q) → ℝ)
      (OM := fun _ ↦ Unit) (fun _ _ ↦ ContinuousLinearEquiv.refl ℝ (Fin (p + q) → ℝ))
      (m := m) ()
    have heq : metricBilinOfReduction 𝓘(ℝ, Fin (p + q) → ℝ)
        (OM := fun _ ↦ Unit) (fun _ _ ↦ ContinuousLinearEquiv.refl ℝ (Fin (p + q) → ℝ))
        (m := m) () = s m := by
      ext u v
      rfl
    rw [heq] at hp
    exact hp
  { metric :=
      { toContMDiffSection :=
          { toFun := s
            contMDiff_toFun := fun x ↦ by
              -- In the trivialisation at `x` the section is the constant `η`.
              rw [contMDiffAt_section_iff]
              refine (contMDiffAt_const (c := η)).congr_of_eventuallyEq ?_
              refine Filter.Eventually.of_forall fun y ↦ ?_
              ext u v
              have hy : y ∈ (trivializationAt (Fin (p + q) → ℝ)
                  (fun z : Fin (p + q) → ℝ ↦ TangentSpace 𝓘(ℝ, Fin (p + q) → ℝ) z) x).baseSet :=
                Set.mem_univ y
              have hcoord := TauCeti.Manifold.tangentBilinFormInCoordinates_apply
                (I := 𝓘(ℝ, Fin (p + q) → ℝ)) x hy (s y) u v
              -- Unfold the hom-bundle trivialization into `inCoordinates`.
              change ContinuousLinearMap.inCoordinates (Fin (p + q) → ℝ)
                (TangentSpace 𝓘(ℝ, Fin (p + q) → ℝ)) ((Fin (p + q) → ℝ) →L[ℝ] ℝ)
                (fun z ↦ TangentSpace 𝓘(ℝ, Fin (p + q) → ℝ) z →L[ℝ] ℝ) x y x y (s y) u v = η u v
              rw [← TauCeti.Manifold.tangentBilinFormInCoordinates_def, hcoord,
                trivializationAt_symm_model, trivializationAt_symm_model]
              rfl }
        symm := fun m ↦ (hprops m).left
        nondegenerate := fun m ↦ (hprops m).right.left }
    exists_orthonormalFrame := fun m ↦
      ⟨ContinuousLinearEquiv.refl ℝ (Fin (p + q) → ℝ), (hprops m).right.right⟩ }

/-- Non-vacuity witness for `ManifoldOrientation`: flat `ℝ^{p + q}` with the class of the constant
determinant form. -/
def flatMinkowskiOrientation (p q : ℕ) :
    ManifoldOrientation 𝓘(ℝ, Fin (p + q) → ℝ) (p + q) (Fin (p + q) → ℝ) :=
  Quotient.mk _
    ⟨fun _ ↦ detContinuousAlt (p + q),
      (TauCeti.isSmoothForm_iff_forall_contMDiffAt_trivializationAt_apply (n := ∞)).mpr
        fun x v ↦ by
          -- In the trivialisation at `x` the form is constant.
          refine (contMDiffAt_const (c := detContinuousAlt (p + q) v)).congr_of_eventuallyEq ?_
          refine Filter.Eventually.of_forall fun y ↦ ?_
          dsimp only
          congr 1
          funext i
          have hy : y ∈ (trivializationAt (Fin (p + q) → ℝ)
              (TangentSpace 𝓘(ℝ, Fin (p + q) → ℝ)) x).baseSet := Set.mem_univ y
          exact (Trivialization.symmL_apply
            (trivializationAt (Fin (p + q) → ℝ) (TangentSpace 𝓘(ℝ, Fin (p + q) → ℝ)) x) hy
            (v i)).trans (trivializationAt_symm_model x y (v i)),
      fun m h0 ↦ by
        have h1 := detContinuousAlt_single (p + q)
        dsimp only at h0
        rw [h0] at h1
        exact zero_ne_one h1⟩

end FlatWitnesses

end Papers.arxiv_math_ph_0106007
