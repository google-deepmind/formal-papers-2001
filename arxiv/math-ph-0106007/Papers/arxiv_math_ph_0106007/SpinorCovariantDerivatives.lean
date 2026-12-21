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

public import Mathlib.Analysis.Matrix.Normed
public import Papers.arxiv_math_ph_0106007.CovariantDerivatives
public import Papers.arxiv_math_ph_0106007.MatrixLieGroups
public import Papers.arxiv_math_ph_0106007.SpinorAlgebraAndDirac
public import Papers.arxiv_math_ph_0106007.SpinorConnections

/-!
# The `SL(2, ℂ)` spinor connection

This module formalizes Section 13 of the thesis. A spinor structure `u : Q → ΛM` and a
connection `A` on the Lorentz frame bundle `ΛM` give a connection `Â = A.liftToSpinor u` on the
spinor bundle `Q` (Proposition 9.1), and hence covariant derivatives of world tensors and of
spin tensors. Covariant derivatives are the associated-bundle derivative `covariantDeriv` of
the module `CovariantDerivatives`.

## Main results

* `worldTensor_spinor_covariantDeriv_compat`: Proposition 13.1. If `t^{BB'}` is the spinor
  field corresponding to a tangent vector field `t^b` under the identification of
  Proposition 12.2 (`worldTensorEmbeddingLinearEquiv`), then `∇_a t^{BB'}` is the spinor field
  corresponding to `∇_a t^b`.
* `worldTensor_spinor_parallelTransport_deriv_compat`: the same statement for derivatives along
  horizontal curves, that is for parallel transport.
* `covariantDeriv_spinorEps_eq_zero`: Proposition 13.2, `∇_a ε_{BC} = 0` for every connection
  on `Q`; `spinorEps_parallelTransport` is the parallel-transport form, and
  `sl2_preserves_epsMat` is the invariance of `ε_{BC}` behind both.
* `SpinorBilinSpace`: the space of spinors `M_{BC}` with two lower indices, on which
  `SL(2, ℂ)` acts by `s · M = (s⁻¹)ᵀ M s⁻¹`.

## Non-vacuity

`flatMinkowskiSmoothSpinorMap` is the spinor structure `ℝ⁴ × SL(2, ℂ) → ℝ⁴ × SO₀(1, 3)`,
`(x, s) ↦ (x, ρ(s))`, on flat Minkowski space.
`flatMinkowski_worldTensor_spinor_covariantDeriv_witness` and
`flatMinkowski_spinorEps_covariantDeriv_witness` instantiate Propositions 13.1 and 13.2 there
with the flat connection, which shows that their hypotheses can be satisfied together.
-/

public section

noncomputable section

open Bundle Function Manifold Matrix MulOpposite Set Topology
open TauCeti TauCeti.AssociatedBundle TauCeti.Lie TauCeti.PrincipalBundle
open scoped ContDiff Manifold Matrix MatrixGroups

namespace Papers.arxiv_math_ph_0106007

section Section13

variable {B : Type*}
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B]
  {EG_SL2 : Type*} [NormedAddCommGroup EG_SL2] [NormedSpace ℝ EG_SL2]
  {HG_SL2 : Type*} [TopologicalSpace HG_SL2] {IG_SL2 : ModelWithCorners ℝ EG_SL2 HG_SL2}
  [ChartedSpace HG_SL2 SL(2, ℂ)] [LieGroup IG_SL2 ∞ SL(2, ℂ)]
  {EG_SO0 : Type*} [NormedAddCommGroup EG_SO0] [NormedSpace ℝ EG_SO0]
  {HG_SO0 : Type*} [TopologicalSpace HG_SO0] {IG_SO0 : ModelWithCorners ℝ EG_SO0 HG_SO0}
  [ChartedSpace HG_SO0 LorentzSO0] [LieGroup IG_SO0 ∞ LorentzSO0]

/-! ### Proposition 13.1

The spinor structure is given both as a smooth map `u` of total spaces and by its fibre maps
`u_fib b : Q b → ΛM b` (the form used in Proposition 12.2); `hu_fib` says that these agree. The
world vector field is a section `t` of `ΛM ×_{SO₀(1,3)} ℝ⁴` and the corresponding spinor field
is `fun y ↦ worldTensorEmbeddingLinearEquiv ΛM Q u_fib hu_equiv y (t y)`. -/

section Proposition131

/- The Lorentz frame bundle `ΛM` and the spinor bundle `Q`, as smooth principal bundles. -/
variable {ΛM : B → Type*} [TopologicalSpace (TotalSpace LorentzSO0 ΛM)]
  [∀ b, TopologicalSpace (ΛM b)] [FiberBundle LorentzSO0 ΛM]
  [∀ b, MulAction LorentzSO0ᵐᵒᵖ (ΛM b)] [PrincipalBundle LorentzSO0 ΛM]
  [ContMDiffFiberBundle ∞ LorentzSO0 ΛM IB IG_SO0]
  {Q : B → Type*} [TopologicalSpace (TotalSpace SL(2, ℂ) Q)]
  [∀ b, TopologicalSpace (Q b)] [FiberBundle SL(2, ℂ) Q]
  [∀ b, MulAction SL(2, ℂ)ᵐᵒᵖ (Q b)] [PrincipalBundle SL(2, ℂ) Q]
  [ContMDiffFiberBundle ∞ SL(2, ℂ) Q IB IG_SL2]

variable (u : SmoothSpinorMap IB IG_SL2 IG_SO0 rhoLorentz.toMonoidHom Q ΛM)
  (u_fib : ∀ b, Q b → ΛM b)
  (hu_fib : ∀ q : ManifoldTotalSpace SL(2, ℂ) Q,
    (ManifoldTotalSpace.homeomorph LorentzSO0 ΛM).symm (u.toFun q) =
      ⟨manifoldProj Q q, u_fib (manifoldProj Q q)
        ((ManifoldTotalSpace.homeomorph SL(2, ℂ) Q).symm q).snd⟩)
  (hu_equiv : ∀ b (q : Q b) (s : SL(2, ℂ)), u_fib b (op s • q) = op (rhoLorentz s) • u_fib b q)
  (A : PrincipalConnectionForm (G := LorentzSO0) IB IG_SO0 ΛM)
  (t : ∀ b, AssociatedBundle LorentzSO0 ΛM (Fin 4 → ℝ) b)
  (ht : ∀ p, MDifferentiableAt (IB.prod IG_SO0) 𝓘(ℝ, Fin 4 → ℝ) (sectionFunctionM t) p)

omit [IsManifold IB ∞ B] [LieGroup IG_SL2 ∞ SL(2, ℂ)] [LieGroup IG_SO0 ∞ LorentzSO0]
  [ContMDiffFiberBundle ∞ LorentzSO0 ΛM IB IG_SO0] [ContMDiffFiberBundle ∞ SL(2, ℂ) Q IB IG_SL2] in
include hu_fib in
/-- The frame function of the spinor field corresponding to `t` is
`(ȷ ∘ ι) ∘ sectionFunctionM t ∘ u`. -/
private lemma sectionFunctionM_worldToSpinor :
    sectionFunctionM (fun y ↦ worldTensorEmbeddingLinearEquiv ΛM Q u_fib hu_equiv y (t y)) =
      worldToRealSpinTensorCLE ∘ sectionFunctionM t ∘ u.toFun := by
  funext q
  let bq := manifoldProj Q q
  let q' := ((ManifoldTotalSpace.homeomorph SL(2, ℂ) Q).symm q).snd
  refine (sectionFunctionM_eq_iff
    (fun y ↦ worldTensorEmbeddingLinearEquiv ΛM Q u_fib hu_equiv y (t y)) q _).mpr ?_
  have ht_mk : AssociatedBundle.mk LorentzSO0 (u_fib bq q') (sectionFunctionM t (u.toFun q)) =
      t bq := by
    have h1 := mk_sectionFunctionM t (u.toFun q)
    have haux : ∀ (x : TotalSpace LorentzSO0 ΛM) (hx : x = ⟨bq, u_fib bq q'⟩) (v : Fin 4 → ℝ),
        AssociatedBundle.mk LorentzSO0 x.snd v = t x.proj →
        AssociatedBundle.mk LorentzSO0 (u_fib bq q') v = t bq := by
      rintro _ rfl _ h; exact h
    exact haux _ (hu_fib q) _ h1
  simp only [Function.comp_apply, worldToRealSpinTensorCLE_apply]
  rw [← ht_mk, worldTensorEmbeddingLinearEquiv_mk]

omit [IsManifold IB ∞ B] [LieGroup IG_SL2 ∞ SL(2, ℂ)] [LieGroup IG_SO0 ∞ LorentzSO0]
  [ContMDiffFiberBundle ∞ LorentzSO0 ΛM IB IG_SO0] [ContMDiffFiberBundle ∞ SL(2, ℂ) Q IB IG_SL2] in
include hu_fib ht in
/-- The frame function of the spinor field corresponding to a differentiable vector field `t`
is differentiable. -/
private lemma mdifferentiableAt_sectionFunctionM_worldToSpinor
    (q : ManifoldTotalSpace SL(2, ℂ) Q) :
    MDifferentiableAt (IB.prod IG_SL2) 𝓘(ℝ, RealSpinTensor)
      (sectionFunctionM fun y ↦ worldTensorEmbeddingLinearEquiv ΛM Q u_fib hu_equiv y (t y))
      q := by
  rw [sectionFunctionM_worldToSpinor u u_fib hu_fib hu_equiv t]
  exact worldToRealSpinTensorCLE.toContinuousLinearMap.hasMFDerivAt.mdifferentiableAt.comp q
    ((ht (u.toFun q)).comp q (u.contMDiff.mdifferentiable (by simp) q))

include hu_fib ht in
/-- Chain rule for the frame functions: differentiating the spinor frame function along the
horizontal lift of `w` at `q` gives `ȷ ∘ ι` of the derivative of the world frame function along
the horizontal lift of `w` at `u q`. This uses `u_* (σ̂_q w) = σ_{u q} w` (Proposition 9.4). -/
private lemma mfderivVal_sectionFunctionM_worldToSpinor
    (q : ManifoldTotalSpace SL(2, ℂ) Q) (w : TangentSpace IB (manifoldProj Q q)) :
    mfderivVal (IB.prod IG_SL2)
        (sectionFunctionM fun y ↦ worldTensorEmbeddingLinearEquiv ΛM Q u_fib hu_equiv y (t y)) q
        ((A.liftToSpinor u).horizontalLift q w) =
      worldToRealSpinTensorCLE
        (mfderivVal (IB.prod IG_SO0) (sectionFunctionM t) (u.toFun q)
          (A.horizontalLift (u.toFun q) (u.proj_eq q ▸ w))) := by
  have hd1 := worldToRealSpinTensorCLE.toContinuousLinearMap.hasMFDerivAt
    (x := sectionFunctionM t (u.toFun q))
  have hd2 := (ht (u.toFun q)).hasMFDerivAt
  have hd3 := (u.contMDiff.mdifferentiable (by simp) q).hasMFDerivAt
  have hc := hd1.comp q (hd2.comp q hd3)
  have hf_comp :
      (worldToRealSpinTensorCLE.toContinuousLinearMap : (Fin 4 → ℝ) → RealSpinTensor) ∘
        sectionFunctionM t ∘ u.toFun =
      sectionFunctionM fun y ↦ worldTensorEmbeddingLinearEquiv ΛM Q u_fib hu_equiv y (t y) :=
    (sectionFunctionM_worldToSpinor u u_fib hu_fib hu_equiv t).symm
  rw [hf_comp] at hc
  have hval := congrArg
    (fun f ↦ (f ((A.liftToSpinor u).horizontalLift q w) : RealSpinTensor)) hc.mfderiv
  rw [mfderivVal_eq, mfderivVal_eq]
  refine hval.trans ?_
  -- Evaluate the composition of continuous linear maps at the horizontal lift.
  change worldToRealSpinTensorCLE
      (mfderiv (IB.prod IG_SO0) 𝓘(ℝ, Fin 4 → ℝ) (sectionFunctionM t) (u.toFun q)
        (mfderiv (IB.prod IG_SL2) (IB.prod IG_SO0) u.toFun q
          ((A.liftToSpinor u).horizontalLift q w))) = _
  rw [spinor_horizontalLift_comp u A q w]

/-- `covariantDeriv_eq_mk` at a frame `x` whose base point and fibre coordinate are given by an
equation `x = (b, p)` in the total space. -/
private lemma covariantDeriv_eq_mk_of_eq (x : ManifoldTotalSpace LorentzSO0 ΛM)
    (hx : MDifferentiableAt (IB.prod IG_SO0) 𝓘(ℝ, Fin 4 → ℝ) (sectionFunctionM t) x)
    {b : B} {p : ΛM b} (hxp : (ManifoldTotalSpace.homeomorph LorentzSO0 ΛM).symm x = ⟨b, p⟩)
    (hb : manifoldProj ΛM x = b) (w : TangentSpace IB b) :
    covariantDeriv A t b w =
      AssociatedBundle.mk LorentzSO0 p
        (mfderivVal (IB.prod IG_SO0) (sectionFunctionM t) x (A.horizontalLift x (hb ▸ w))) := by
  subst hb
  obtain rfl : ((ManifoldTotalSpace.homeomorph LorentzSO0 ΛM).symm x).snd = p :=
    TotalSpace.mk_inj.mp hxp
  exact covariantDeriv_eq_mk A t x hx w

include hu_fib ht in
/-- **Proposition 13.1**: let `u : Q → ΛM` be a spinor structure, `A` a connection on `ΛM` and
`Â = A.liftToSpinor u` the corresponding spinor connection on `Q` (Proposition 9.1). If `t^b` is
a differentiable tangent vector field and `t^{BB'}` the corresponding spinor field under
Proposition 12.2, then `∇_a t^{BB'}` is the spinor field corresponding to `∇_a t^b`. Here it is
stated at a point `b` and for a tangent vector `w` at `b`:
the image of `∇_w t` under `worldTensorEmbeddingLinearEquiv` is `∇̂_w` of the spinor field. -/
theorem worldTensor_spinor_covariantDeriv_compat (b : B) (w : TangentSpace IB b) :
    let tSpin : ∀ y, AssociatedBundle SL(2, ℂ) Q RealSpinTensor y :=
      fun y ↦ worldTensorEmbeddingLinearEquiv ΛM Q u_fib hu_equiv y (t y)
    worldTensorEmbeddingLinearEquiv ΛM Q u_fib hu_equiv b (covariantDeriv A t b w) =
      covariantDeriv (A.liftToSpinor u) tSpin b w := by
  intro tSpin
  -- Choose a spinor frame `q` over `b`; then `u q` is a Lorentz frame over `b`.
  obtain ⟨q, rfl⟩ : ∃ q : ManifoldTotalSpace SL(2, ℂ) Q, manifoldProj Q q = b :=
    ⟨ManifoldTotalSpace.homeomorph SL(2, ℂ) Q
      ⟨b, (FiberBundle.homeomorphAt SL(2, ℂ) Q b).symm 1⟩,
      by simp only [manifoldProj, Homeomorph.symm_apply_apply]⟩
  -- Write both covariant derivatives in these frames and apply the chain rule.
  rw [covariantDeriv_eq_mk_of_eq A t (u.toFun q) (ht _) (hu_fib q) (u.proj_eq q) w,
    worldTensorEmbeddingLinearEquiv_mk,
    covariantDeriv_eq_mk (A.liftToSpinor u) tSpin q
      (mdifferentiableAt_sectionFunctionM_worldToSpinor u u_fib hu_fib hu_equiv t ht q) w,
    mfderivVal_sectionFunctionM_worldToSpinor u u_fib hu_fib hu_equiv A t ht q w,
    worldToRealSpinTensorCLE_apply]

include hu_fib ht in
/-- **Proposition 13.1**, for parallel transport: along a curve `αQ` in `Q` that is horizontal
for `Â = A.liftToSpinor u` at time `τ`, the derivative of the spinor field `t^{BB'}` in the
moving frame `αQ` is the spinor corresponding to the covariant derivative of `t^b` along the
projected curve `π ∘ αQ`. -/
theorem worldTensor_spinor_parallelTransport_deriv_compat
    (αQ : ℝ → ManifoldTotalSpace SL(2, ℂ) Q) (τ : ℝ)
    (hαQ_diff : MDifferentiableAt 𝓘(ℝ, ℝ) (IB.prod IG_SL2) αQ τ)
    (hαQ_hor : (A.liftToSpinor u).toFun (αQ τ)
      (mfderiv 𝓘(ℝ, ℝ) (IB.prod IG_SL2) αQ τ 1) = 0) :
    let tSpin : ∀ y, AssociatedBundle SL(2, ℂ) Q RealSpinTensor y :=
      fun y ↦ worldTensorEmbeddingLinearEquiv ΛM Q u_fib hu_equiv y (t y)
    AssociatedBundle.mk SL(2, ℂ)
        ((ManifoldTotalSpace.homeomorph SL(2, ℂ) Q).symm (αQ τ)).snd
        (deriv (sectionFunctionM tSpin ∘ αQ) τ) =
      worldTensorEmbeddingLinearEquiv ΛM Q u_fib hu_equiv (manifoldProj Q (αQ τ))
        (covariantDeriv A t (manifoldProj Q (αQ τ))
          (mfderiv 𝓘(ℝ, ℝ) IB (manifoldProj Q ∘ αQ) τ 1)) := by
  intro tSpin
  rw [deriv_sectionFunctionM_along_horizontalCurve (A.liftToSpinor u) tSpin αQ τ hαQ_diff hαQ_hor
    (mdifferentiableAt_sectionFunctionM_worldToSpinor u u_fib hu_fib hu_equiv t ht (αQ τ))]
  exact (worldTensor_spinor_covariantDeriv_compat u u_fib hu_fib hu_equiv A t ht
    (manifoldProj Q (αQ τ)) (mfderiv 𝓘(ℝ, ℝ) IB (manifoldProj Q ∘ αQ) τ 1)).symm

end Proposition131

/-! ### Proposition 13.2

The invariant spinor `ε_{BC}` lives in the space `SpinorBilinSpace` of spinors with two lower
indices. Its invariance under `SL(2, ℂ)` makes it a section of every associated bundle
`Q ×_{SL(2,ℂ)} SpinorBilinSpace`, and that section is covariantly constant. -/

/-- The space of spinors `M_{BC}` with two lower indices, as `2 × 2` complex matrices. It
carries the action `s · M = (s⁻¹)ᵀ M s⁻¹` of `SL(2, ℂ)`, which is why it is a separate type
rather than `Matrix (Fin 2) (Fin 2) ℂ`. -/
@[ext]
structure SpinorBilinSpace where
  /-- The matrix of components `M_{BC}`. -/
  val : Matrix (Fin 2) (Fin 2) ℂ

namespace SpinorBilinSpace

open scoped Matrix.Norms.Elementwise

instance : NormedAddCommGroup SpinorBilinSpace where
  add M₁ M₂ := ⟨M₁.val + M₂.val⟩
  zero := ⟨0⟩
  neg M := ⟨-M.val⟩
  sub M₁ M₂ := ⟨M₁.val - M₂.val⟩
  nsmul k M := ⟨k • M.val⟩
  zsmul k M := ⟨k • M.val⟩
  norm M := ‖M.val‖
  dist M₁ M₂ := dist M₁.val M₂.val
  edist M₁ M₂ := edist M₁.val M₂.val
  add_assoc _ _ _ := SpinorBilinSpace.ext (add_assoc _ _ _)
  zero_add _ := SpinorBilinSpace.ext (zero_add _)
  add_zero _ := SpinorBilinSpace.ext (add_zero _)
  neg_add_cancel _ := SpinorBilinSpace.ext (neg_add_cancel _)
  add_comm _ _ := SpinorBilinSpace.ext (add_comm _ _)
  nsmul_zero _ := SpinorBilinSpace.ext (zero_nsmul _)
  nsmul_succ _ _ := SpinorBilinSpace.ext (succ_nsmul _ _)
  zsmul_zero' _ := SpinorBilinSpace.ext (zero_zsmul _)
  zsmul_succ' k M := SpinorBilinSpace.ext (SubNegMonoid.zsmul_succ' k M.val)
  zsmul_neg' k M := SpinorBilinSpace.ext (SubNegMonoid.zsmul_neg' k M.val)
  sub_eq_add_neg _ _ := SpinorBilinSpace.ext (sub_eq_add_neg _ _)
  dist_self _ := dist_self _
  dist_comm _ _ := dist_comm _ _
  dist_triangle _ _ _ := dist_triangle _ _ _
  edist_dist _ _ := edist_dist _ _
  eq_of_dist_eq_zero h := SpinorBilinSpace.ext (eq_of_dist_eq_zero h)
  dist_eq x y := by
    rw [dist_comm, dist_eq_norm, sub_eq_neg_add]
    rfl

instance : NormedSpace ℝ SpinorBilinSpace where
  smul r M := ⟨r • M.val⟩
  one_smul _ := SpinorBilinSpace.ext (one_smul _ _)
  mul_smul _ _ _ := SpinorBilinSpace.ext (mul_smul _ _ _)
  smul_zero _ := SpinorBilinSpace.ext (smul_zero _)
  smul_add _ _ _ := SpinorBilinSpace.ext (smul_add _ _ _)
  add_smul _ _ _ := SpinorBilinSpace.ext (add_smul _ _ _)
  zero_smul _ := SpinorBilinSpace.ext (zero_smul _ _)
  norm_smul_le r M := norm_smul_le r M.val

/-- The action of `SL(2, ℂ)` on spinors with two lower indices:
`(s · M)_{BC} = (s⁻¹)^D{}_B (s⁻¹)^E{}_C M_{DE}`, that is `s · M = (s⁻¹)ᵀ M s⁻¹`. -/
instance : SMul SL(2, ℂ) SpinorBilinSpace where
  smul s M := ⟨(s⁻¹.val)ᵀ * M.val * s⁻¹.val⟩

theorem smul_val (s : SL(2, ℂ)) (M : SpinorBilinSpace) :
    (s • M).val = (s⁻¹.val)ᵀ * M.val * s⁻¹.val :=
  rfl

private lemma zero_val : (0 : SpinorBilinSpace).val = 0 := rfl

private lemma add_val (M₁ M₂ : SpinorBilinSpace) : (M₁ + M₂).val = M₁.val + M₂.val := rfl

private lemma real_smul_val (r : ℝ) (M : SpinorBilinSpace) : (r • M).val = r • M.val := rfl

instance : DistribMulAction SL(2, ℂ) SpinorBilinSpace where
  one_smul M := SpinorBilinSpace.ext (by simp [smul_val])
  mul_smul s t M := SpinorBilinSpace.ext (by
    simp only [smul_val, _root_.mul_inv_rev, Matrix.SpecialLinearGroup.coe_mul,
      Matrix.transpose_mul, Matrix.mul_assoc])
  smul_zero s := SpinorBilinSpace.ext (by simp [smul_val, zero_val])
  smul_add s M₁ M₂ := SpinorBilinSpace.ext (by
    simp only [smul_val, add_val, Matrix.mul_add, Matrix.add_mul])

instance : SMulCommClass SL(2, ℂ) ℝ SpinorBilinSpace where
  smul_comm s r M := SpinorBilinSpace.ext (by
    simp only [smul_val, real_smul_val, Matrix.mul_smul, Matrix.smul_mul])

instance : ContinuousSMul SL(2, ℂ) SpinorBilinSpace where
  continuous_smul := by
    have hinv : Continuous fun s : SL(2, ℂ) ↦ (s⁻¹.val : Matrix (Fin 2) (Fin 2) ℂ) :=
      continuous_induced_dom.comp continuous_inv
    have hM : Continuous fun M : SpinorBilinSpace ↦ M.val :=
      (isometry_iff_dist_eq (f := SpinorBilinSpace.val).mpr fun _ _ ↦ rfl).continuous
    have htr : Continuous fun A : Matrix (Fin 2) (Fin 2) ℂ ↦ Aᵀ :=
      continuous_matrix fun i j ↦ continuous_apply_apply j i
    have hmul : Continuous fun p : SL(2, ℂ) × SpinorBilinSpace ↦
        (p.fst⁻¹.val)ᵀ * p.snd.val * p.fst⁻¹.val :=
      (((htr.comp (hinv.comp continuous_fst)).mul (hM.comp continuous_snd)).mul
        (hinv.comp continuous_fst))
    have hcont : Continuous (fun A : Matrix (Fin 2) (Fin 2) ℂ ↦ (⟨A⟩ : SpinorBilinSpace)) :=
      (isometry_iff_dist_eq (f := SpinorBilinSpace.mk).mpr fun _ _ ↦ rfl).continuous
    exact hcont.comp hmul

/-- The spinor `ε_{BC}`, as an element of `SpinorBilinSpace`. -/
def eps : SpinorBilinSpace := ⟨epsMat⟩

end SpinorBilinSpace

/-- `ε_{BC}` is invariant under `SL(2, ℂ)`: `(s⁻¹)ᵀ ε s⁻¹ = ε`. This is Equation (12.2),
`epsForm_sl2_invariant`, evaluated on basis vectors. -/
theorem sl2_preserves_epsMat (s : SL(2, ℂ)) :
    s • SpinorBilinSpace.eps = SpinorBilinSpace.eps := by
  apply SpinorBilinSpace.ext
  ext i j
  rw [SpinorBilinSpace.smul_val]
  -- Evaluate `epsForm_sl2_invariant` for `s⁻¹` on the basis vectors `e_i`, `e_j`.
  have hinv := epsForm_sl2_invariant s⁻¹ (Pi.single i (1 : ℂ)) (Pi.single j (1 : ℂ))
  rw [epsForm_eq_matrix, epsForm_eq_matrix] at hinv
  have hL : ∑ A : Fin 2, ∑ B : Fin 2,
      epsMat A B * (s⁻¹.val *ᵥ Pi.single i 1) A * (s⁻¹.val *ᵥ Pi.single j 1) B =
      ((s⁻¹.val)ᵀ * epsMat * s⁻¹.val) i j := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.mulVec_single, op_one, one_smul,
      Matrix.col_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun A _ ↦ Finset.sum_congr rfl fun B _ ↦ ?_
    ring
  have hR : ∑ A : Fin 2, ∑ B : Fin 2,
      epsMat A B * (Pi.single (M := fun _ ↦ ℂ) i 1 A) *
        (Pi.single (M := fun _ ↦ ℂ) j 1 B) = epsMat i j := by
    simp [Pi.single_apply]
  exact hL.symm.trans (hinv.trans hR)

section Proposition132

variable {Q : B → Type*} [TopologicalSpace (TotalSpace SL(2, ℂ) Q)]
  [∀ b, TopologicalSpace (Q b)] [FiberBundle SL(2, ℂ) Q]
  [∀ b, MulAction SL(2, ℂ)ᵐᵒᵖ (Q b)] [PrincipalBundle SL(2, ℂ) Q]
  [ContMDiffFiberBundle ∞ SL(2, ℂ) Q IB IG_SL2]

/-- **Proposition 13.2**: `∇_a ε_{BC} = 0` for the covariant derivative of any connection `Â` on
a principal `SL(2, ℂ)`-bundle `Q`. Here `ε_{BC}` is the section of the associated bundle
`Q ×_{SL(2,ℂ)} SpinorBilinSpace` with constant value `ε` in every frame. -/
theorem covariantDeriv_spinorEps_eq_zero
    (Ahat : PrincipalConnectionForm (G := SL(2, ℂ)) IB IG_SL2 Q)
    (b : B) (w : TangentSpace IB b) :
    covariantDeriv Ahat
      (invariantAssociatedSection (P := Q) SpinorBilinSpace.eps sl2_preserves_epsMat) b w = 0 :=
  covariantDeriv_invariantAssociatedSection Ahat SpinorBilinSpace.eps sl2_preserves_epsMat b w

/-- **Proposition 13.2**, for parallel transport: along every horizontal curve `αQ` of a
connection `Â` on `Q`, parallel transport carries `ε_{BC}` to itself. -/
theorem spinorEps_parallelTransport
    (Ahat : PrincipalConnectionForm (G := SL(2, ℂ)) IB IG_SL2 Q)
    (αQ : ℝ → ManifoldTotalSpace SL(2, ℂ) Q)
    (hαQ_diff : ∀ t, MDifferentiableAt 𝓘(ℝ, ℝ) (IB.prod IG_SL2) αQ t)
    (hαQ_hor : ∀ t, Ahat.toFun (αQ t) (mfderiv 𝓘(ℝ, ℝ) (IB.prod IG_SL2) αQ t 1) = 0) (t : ℝ) :
    invariantAssociatedSection (P := Q) SpinorBilinSpace.eps sl2_preserves_epsMat
        (manifoldProj Q (αQ t)) =
      AssociatedBundle.mk SL(2, ℂ)
        ((ManifoldTotalSpace.homeomorph SL(2, ℂ) Q).symm (αQ t)).snd
        (sectionFunctionM
          (invariantAssociatedSection (P := Q) SpinorBilinSpace.eps sl2_preserves_epsMat) (αQ 0)) :=
  invariantAssociatedSection_parallelTransport Ahat SpinorBilinSpace.eps sl2_preserves_epsMat
    αQ hαQ_diff hαQ_hor t

end Proposition132

end Section13

/-! ### Flat Minkowski space: witnesses for Propositions 13.1 and 13.2 -/

section ConcreteWitnesses

/-- The product of the identity with a local diffeomorphism is a local diffeomorphism. -/
private lemma isLocalDiffeomorph_prodMap_id
    {E₁ H₁ M₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [TopologicalSpace H₁]
    {I₁ : ModelWithCorners ℝ E₁ H₁} [TopologicalSpace M₁] [ChartedSpace H₁ M₁]
    {E₂ H₂ M₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [TopologicalSpace H₂]
    {I₂ : ModelWithCorners ℝ E₂ H₂} [TopologicalSpace M₂] [ChartedSpace H₂ M₂]
    {E₃ H₃ M₃ : Type*} [NormedAddCommGroup E₃] [NormedSpace ℝ E₃] [TopologicalSpace H₃]
    {I₃ : ModelWithCorners ℝ E₃ H₃} [TopologicalSpace M₃] [ChartedSpace H₃ M₃]
    {f : M₂ → M₃} (hf : IsLocalDiffeomorph I₂ I₃ ∞ f) :
    IsLocalDiffeomorph (I₁.prod I₂) (I₁.prod I₃) ∞ (Prod.map (id : M₁ → M₁) f) := by
  intro p
  -- A local inverse `g` of `f` near `p.snd`, defined on `V` with values in `U`.
  let g := (hf p.snd).localInverse
  have hmaps : ∀ y ∈ g.target, f y ∈ g.source := fun y hy ↦ by
    have hfy : f y = g.symm y := by
      have h := (hf p.snd).localInverse_right_inv (g.map_target hy)
      rwa [g.right_inv hy] at h
    exact hfy ▸ g.map_target hy
  -- `id × f` restricts to a diffeomorphism from `M₁ × U` to `M₁ × V`, with inverse `id × g`.
  let Ψ : PartialDiffeomorph (I₁.prod I₂) (I₁.prod I₃) (M₁ × M₂) (M₁ × M₃) ∞ :=
    { toFun := Prod.map id f
      invFun := Prod.map id g
      source := Set.univ ×ˢ g.target
      target := Set.univ ×ˢ g.source
      map_source' := fun _ hq ↦ ⟨Set.mem_univ _, hmaps _ hq.right⟩
      map_target' := fun _ hq ↦ ⟨Set.mem_univ _, g.map_source hq.right⟩
      left_inv' := fun _ hq ↦ Prod.ext rfl ((hf p.snd).localInverse_left_inv hq.right)
      right_inv' := fun _ hq ↦ Prod.ext rfl ((hf p.snd).localInverse_right_inv hq.right)
      open_source := isOpen_univ.prod g.open_target
      open_target := isOpen_univ.prod g.open_source
      contMDiffOn_toFun := contMDiffOn_id.prodMap hf.contMDiff.contMDiffOn
      contMDiffOn_invFun := contMDiffOn_id.prodMap g.contMDiffOn_toFun }
  exact Ψ.isLocalDiffeomorphAt (I₁.prod I₂) (I₁.prod I₃) ∞
    ⟨Set.mem_univ _, (hf p.snd).localInverse_mem_target⟩

/-- The diffeomorphism from the total space of the trivial `SL(2, ℂ)`-bundle over `ℝ⁴` to
`ℝ⁴ × SL(2, ℂ)`. -/
private abbrev flatSpinTriv :=
  ManifoldTotalSpace.diffeomorphProd (∞ : ℕ∞ω) (Fin 4 → ℝ) SL(2, ℂ)
    𝓘(ℝ, Fin 4 → ℝ) 𝓘(ℝ, sl2CLieModel)

/-- The diffeomorphism from the total space of the trivial `SO₀(1, 3)`-bundle over `ℝ⁴` to
`ℝ⁴ × SO₀(1, 3)`. -/
private abbrev flatFrameTriv :=
  ManifoldTotalSpace.diffeomorphProd (∞ : ℕ∞ω) (Fin 4 → ℝ) LorentzSO0
    𝓘(ℝ, Fin 4 → ℝ) 𝓘(ℝ, lorentzSO0LieModel)

/-- The map `(x, s) ↦ (x, ρ(s))` between the total spaces of the trivial bundles. -/
private def flatSpinorFun :
    ManifoldTotalSpace SL(2, ℂ) (Bundle.Trivial (Fin 4 → ℝ) SL(2, ℂ)) →
      ManifoldTotalSpace LorentzSO0 (Bundle.Trivial (Fin 4 → ℝ) LorentzSO0) :=
  flatFrameTriv.symm ∘ Prod.map id rhoLorentz ∘ flatSpinTriv

private lemma flatSpinorFun_homeomorph (b : Fin 4 → ℝ) (s : SL(2, ℂ)) :
    flatSpinorFun (ManifoldTotalSpace.homeomorph SL(2, ℂ)
        (Bundle.Trivial (Fin 4 → ℝ) SL(2, ℂ)) ⟨b, s⟩) =
      ManifoldTotalSpace.homeomorph LorentzSO0 (Bundle.Trivial (Fin 4 → ℝ) LorentzSO0)
        ⟨b, rhoLorentz s⟩ := by
  simp only [flatSpinorFun, Function.comp_apply, ManifoldTotalSpace.diffeomorphProd_homeomorph,
    ManifoldTotalSpace.diffeomorphProd_symm_apply, Prod.map_apply, id_eq]

/-- The spinor structure `ℝ⁴ × SL(2, ℂ) → ℝ⁴ × SO₀(1, 3)`, `(x, s) ↦ (x, ρ(s))`, on flat
Minkowski space, as a smooth spinor map over `ρ = rhoLorentz`. It is a local diffeomorphism
because `ρ` is one (`isLocalDiffeomorph_rhoLorentz`). -/
def flatMinkowskiSmoothSpinorMap :
    SmoothSpinorMap 𝓘(ℝ, Fin 4 → ℝ) 𝓘(ℝ, sl2CLieModel) 𝓘(ℝ, lorentzSO0LieModel)
      rhoLorentz.toMonoidHom
      (Bundle.Trivial (Fin 4 → ℝ) SL(2, ℂ))
      (Bundle.Trivial (Fin 4 → ℝ) LorentzSO0) where
  toFun := flatSpinorFun
  isLocalDiffeomorph q :=
    IsLocalDiffeomorphAt.comp _ _ (flatSpinTriv.isLocalDiffeomorph q)
      (IsLocalDiffeomorphAt.comp _ _
        (isLocalDiffeomorph_prodMap_id isLocalDiffeomorph_rhoLorentz (flatSpinTriv q))
        (flatFrameTriv.symm.isLocalDiffeomorph _))
  surjective p := by
    obtain ⟨⟨b, g⟩, rfl⟩ := (ManifoldTotalSpace.homeomorph LorentzSO0
      (Bundle.Trivial (Fin 4 → ℝ) LorentzSO0)).surjective p
    obtain ⟨s, rfl⟩ := rhoLorentz_surjective g
    exact ⟨_, flatSpinorFun_homeomorph b s⟩
  rho_isLocalDiffeomorph := isLocalDiffeomorph_rhoLorentz
  rho_surjective := rhoLorentz_surjective
  proj_eq q := by
    obtain ⟨⟨b, s⟩, rfl⟩ := (ManifoldTotalSpace.homeomorph SL(2, ℂ)
      (Bundle.Trivial (Fin 4 → ℝ) SL(2, ℂ))).surjective q
    simp only [flatSpinorFun_homeomorph, manifoldProj, Homeomorph.symm_apply_apply]
  equivariant q s := by
    obtain ⟨⟨b, t⟩, rfl⟩ := (ManifoldTotalSpace.homeomorph SL(2, ℂ)
      (Bundle.Trivial (Fin 4 → ℝ) SL(2, ℂ))).surjective q
    have hρ : rhoLorentz (op s • t) = op (rhoLorentz s) • rhoLorentz t := map_mul rhoLorentz t s
    rw [ManifoldTotalSpace.smul_homeomorph, flatSpinorFun_homeomorph, flatSpinorFun_homeomorph,
      ManifoldTotalSpace.smul_homeomorph, hρ]
    rfl

private lemma flatMinkowskiSmoothSpinorMap_homeomorph (b : Fin 4 → ℝ) (s : SL(2, ℂ)) :
    flatMinkowskiSmoothSpinorMap.toFun (ManifoldTotalSpace.homeomorph SL(2, ℂ)
        (Bundle.Trivial (Fin 4 → ℝ) SL(2, ℂ)) ⟨b, s⟩) =
      ManifoldTotalSpace.homeomorph LorentzSO0 (Bundle.Trivial (Fin 4 → ℝ) LorentzSO0)
        ⟨b, rhoLorentz s⟩ :=
  flatSpinorFun_homeomorph b s

/-- On the trivial frame bundle `ℝ⁴ × SO₀(1, 3)`, the constant vector field with value `v₀` in
the frame `1` has frame function `(x, g) ↦ g⁻¹ v₀`. -/
private lemma sectionFunctionM_flatConst (v₀ : Fin 4 → ℝ) :
    sectionFunctionM (fun m : Fin 4 → ℝ ↦ AssociatedBundle.mk LorentzSO0
        (1 : Bundle.Trivial (Fin 4 → ℝ) LorentzSO0 m) v₀) =
      fun p ↦ (flatFrameTriv p).snd⁻¹.val.val *ᵥ v₀ := by
  funext p
  obtain ⟨⟨m, g⟩, rfl⟩ := (ManifoldTotalSpace.homeomorph LorentzSO0
    (Bundle.Trivial (Fin 4 → ℝ) LorentzSO0)).surjective p
  refine (sectionFunctionM_eq_iff _ _ _).mpr ?_
  rw [ManifoldTotalSpace.diffeomorphProd_homeomorph]
  have hsm : (g : Bundle.Trivial (Fin 4 → ℝ) LorentzSO0 m) = op g • 1 :=
    (one_mul g).symm
  have hmk : AssociatedBundle.mk LorentzSO0
      (op g • (1 : Bundle.Trivial (Fin 4 → ℝ) LorentzSO0 m)) (g⁻¹ • v₀) =
      AssociatedBundle.mk LorentzSO0 (1 : Bundle.Trivial (Fin 4 → ℝ) LorentzSO0 m) v₀ := by
    rw [AssociatedBundle.mk_smul, smul_inv_smul]
  rw [← hsm] at hmk
  have hact : g⁻¹.val.val *ᵥ v₀ = g⁻¹ • v₀ := rfl
  rw [hact]
  simp only [manifoldProj]
  rw [Homeomorph.symm_apply_apply]
  exact hmk

/-- The constant vector field on flat Minkowski space has a differentiable frame function. -/
private lemma mdifferentiableAt_sectionFunctionM_flatConst (v₀ : Fin 4 → ℝ)
    (p : ManifoldTotalSpace LorentzSO0 (Bundle.Trivial (Fin 4 → ℝ) LorentzSO0)) :
    MDifferentiableAt (𝓘(ℝ, Fin 4 → ℝ).prod 𝓘(ℝ, lorentzSO0LieModel)) 𝓘(ℝ, Fin 4 → ℝ)
      (sectionFunctionM fun m : Fin 4 → ℝ ↦ AssociatedBundle.mk LorentzSO0
        (1 : Bundle.Trivial (Fin 4 → ℝ) LorentzSO0 m) v₀) p := by
  rw [sectionFunctionM_flatConst]
  have hinv : ContMDiff (𝓘(ℝ, Fin 4 → ℝ).prod 𝓘(ℝ, lorentzSO0LieModel))
      𝓘(ℝ, lorentzSO0LieModel) ∞ (fun p ↦ (flatFrameTriv p).snd⁻¹) :=
    (contMDiff_snd.comp flatFrameTriv.contMDiff).inv
  exact ((contMDiff_lorentzSO0_smul v₀).comp hinv).mdifferentiable (by simp) p

/-- Non-vacuity of Proposition 13.1: on flat Minkowski space `ℝ⁴`, with the spinor structure
`flatMinkowskiSmoothSpinorMap`, the flat connection and a constant vector field, all hypotheses
of `worldTensor_spinor_covariantDeriv_compat` hold, and so does its conclusion. -/
theorem flatMinkowski_worldTensor_spinor_covariantDeriv_witness
    (v₀ : Fin 4 → ℝ) (b w : Fin 4 → ℝ) :
    let ΛM := Bundle.Trivial (Fin 4 → ℝ) LorentzSO0
    let Q := Bundle.Trivial (Fin 4 → ℝ) SL(2, ℂ)
    let u := flatMinkowskiSmoothSpinorMap
    let u_fib : ∀ m, Q m → ΛM m := fun _ s ↦ rhoLorentz s
    let hu_equiv : ∀ m (q : Q m) (s : SL(2, ℂ)),
      u_fib m (op s • q) = op (rhoLorentz s) • u_fib m q := fun _ _ _ ↦ map_mul rhoLorentz _ _
    let A := trivialBundleFlatConnection 𝓘(ℝ, Fin 4 → ℝ) 𝓘(ℝ, lorentzSO0LieModel)
      (B := Fin 4 → ℝ) (G := LorentzSO0)
    let t : ∀ m, AssociatedBundle LorentzSO0 ΛM (Fin 4 → ℝ) m :=
      fun m ↦ AssociatedBundle.mk LorentzSO0 (1 : ΛM m) v₀
    let tSpin : ∀ m, AssociatedBundle SL(2, ℂ) Q RealSpinTensor m :=
      fun m ↦ worldTensorEmbeddingLinearEquiv ΛM Q u_fib hu_equiv m (t m)
    worldTensorEmbeddingLinearEquiv ΛM Q u_fib hu_equiv b (covariantDeriv A t b w) =
      covariantDeriv (A.liftToSpinor u) tSpin b w := by
  intro ΛM Q u u_fib hu_equiv A t tSpin
  -- The fibre maps of `u` are `ρ`.
  have hu_fib : ∀ q : ManifoldTotalSpace SL(2, ℂ) Q,
      (ManifoldTotalSpace.homeomorph LorentzSO0 ΛM).symm (u.toFun q) =
        ⟨manifoldProj Q q, u_fib (manifoldProj Q q)
          ((ManifoldTotalSpace.homeomorph SL(2, ℂ) Q).symm q).snd⟩ := by
    intro q
    obtain ⟨⟨m, s⟩, rfl⟩ := (ManifoldTotalSpace.homeomorph SL(2, ℂ) Q).surjective q
    rw [show u.toFun _ = _ from flatMinkowskiSmoothSpinorMap_homeomorph m s]
    simp only [manifoldProj, u_fib]
    rw [Homeomorph.symm_apply_apply, Homeomorph.symm_apply_apply]
  exact worldTensor_spinor_covariantDeriv_compat u u_fib hu_fib hu_equiv A t
    (mdifferentiableAt_sectionFunctionM_flatConst v₀) b w

/-- Non-vacuity of Proposition 13.2: on flat Minkowski space `ℝ⁴`, the trivial
`SL(2, ℂ)`-bundle with the flat connection satisfies the hypotheses of
`covariantDeriv_spinorEps_eq_zero`. -/
theorem flatMinkowski_spinorEps_covariantDeriv_witness (b w : Fin 4 → ℝ) :
    covariantDeriv
      (trivialBundleFlatConnection 𝓘(ℝ, Fin 4 → ℝ) 𝓘(ℝ, sl2CLieModel)
        (B := Fin 4 → ℝ) (G := SL(2, ℂ)))
      (invariantAssociatedSection (P := Bundle.Trivial (Fin 4 → ℝ) SL(2, ℂ))
        SpinorBilinSpace.eps sl2_preserves_epsMat)
      b w = 0 :=
  covariantDeriv_spinorEps_eq_zero _ b w

end ConcreteWitnesses

end Papers.arxiv_math_ph_0106007
