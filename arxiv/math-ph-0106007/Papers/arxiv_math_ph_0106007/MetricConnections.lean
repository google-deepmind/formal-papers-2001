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

public import Papers.arxiv_math_ph_0106007.BilinearForms
public import Papers.arxiv_math_ph_0106007.CovariantDerivatives
public import Papers.arxiv_math_ph_0106007.MatrixLieGroups
public import Papers.arxiv_math_ph_0106007.SmoothFrameReductions

import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.LinearAlgebra.Projection
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Geometry.Lie.InvariantVectorField.Basic

/-!
# Metric connections

This file formalizes Subsection 5.4 of the thesis. A connection on the frame bundle is a
*metric connection* if the metric tensor is covariantly constant, `∇_a g_{bc} = 0`.

The metric tensor is a section of the bundle associated to the `GL(n, ℝ)`-bundle `P` of frames
by the representation of `GL(n, ℝ)` on bilinear forms (`BilinFormSpace`, see
`BilinearForms`). A metric of signature `(p, q)` corresponds to an `O(p, q)`-reduction
`r : R → P`, where `R` is the bundle of orthonormal frames; `metricSectionOfReduction r` is the
metric tensor recovered from the reduction.

## Main results

* `covariantDeriv_metricTensor_eq_zero`, `covariantDeriv_orientedMetricTensor_eq_zero` and
  `metricTensor_parallelTransport`: the Corollary to Proposition 5.8. On a principal
  `O(p, q)`-bundle (or `SO(p, q)`-bundle) the metric tensor is the invariant tensor field
  defined by `η`, so it is covariantly constant for every connection and is preserved by
  parallel transport.
* `glBilin_repDeriv`: the infinitesimal action of `𝔤𝔩(n, ℝ)` on bilinear forms is
  `X · M = -(Xᵀ M + M X)`, and `glBilin_repDeriv_eta_eq_zero_iff`: it annihilates `η` exactly
  when `X ∈ 𝔬(p, q)`.
* `metric_connection_iff_so_valued`: Proposition 5.7 in Lie algebra form. A connection on `P`
  is a metric connection if and only if it is `𝔬(p, q)`-valued along the reduction.
* `metric_connection_of_extendOfReduction` and
  `metric_connection_iff_exists_reductionConnection`: Proposition 5.7. A connection on `P` is a
  metric connection if and only if it is the extension (Proposition C.4) of a connection on the
  bundle `R` of orthonormal frames.
* `connectionForm_eq_of_comp_reduction`: a connection on `P` is determined by its values on
  tangent vectors pushed forward from `R`.
* `flat_metricTensor_covariantDeriv_witness` and `flat_minkowski_metricConnection_witness`:
  instances of the results above on flat space, showing that their hypotheses can be
  satisfied.

## Implementation notes

Covariant derivatives (Subsection 5.3) are computed through frame functions: a section `s` of
an associated bundle corresponds to an equivariant function `sectionFunctionM s` on the total
space, and `∇_w s = 0` at `π y` if and only if the derivative of this function vanishes on the
horizontal lift of `w` at `y`. The frame function of the metric is constantly `η` along the
reduction, which is what drives both directions of Proposition 5.7.
-/

public section

noncomputable section

open Bundle Function Manifold Matrix MulOpposite Set Topology
open TauCeti TauCeti.AssociatedBundle TauCeti.Lie TauCeti.PrincipalBundle
open scoped ContDiff Manifold Matrix MatrixGroups Matrix.Norms.Operator RightActions

attribute [local instance] Matrix.linftyOpTopologicalSpace

namespace Papers.arxiv_math_ph_0106007

/-- The model with corners of `GL(n, ℝ)`, an open subset of the space of `n × n` matrices. -/
local notation "𝓘GL(" n ")" => 𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ)

variable {p q : ℕ} {B : Type*}
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B]

/-! ### The Corollary to Proposition 5.8: an `OM` connection is metric -/

section CorollaryProp58

/-- `O(p, q)` fixes the standard form `η` of signature `(p, q)`. -/
theorem indefOrthogonal_eta_invariant {p q : ℕ} (g : IndefOrthogonalGroup p q) :
    g • BilinFormSpace.eta p q = BilinFormSpace.eta p q :=
  BilinFormSpace.ext (mem_indefOrthogonalGroup_iff.mp g⁻¹.property)

/-- `SO(p, q)` fixes the standard form `η` of signature `(p, q)`. -/
theorem indefSpecialOrthogonal_eta_invariant {p q : ℕ} (g : IndefSpecialOrthogonalGroup p q) :
    g • BilinFormSpace.eta p q = BilinFormSpace.eta p q :=
  BilinFormSpace.ext (mem_indefSpecialOrthogonalGroup_iff.mp g⁻¹.property)

variable {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}

section Orthogonal

variable [ChartedSpace HG (IndefOrthogonalGroup p q)] [LieGroup IG ∞ (IndefOrthogonalGroup p q)]
  {P : B → Type*} [TopologicalSpace (TotalSpace (IndefOrthogonalGroup p q) P)]
  [∀ b, TopologicalSpace (P b)] [FiberBundle (IndefOrthogonalGroup p q) P]
  [∀ b, MulAction (IndefOrthogonalGroup p q)ᵐᵒᵖ (P b)]
  [PrincipalBundle (IndefOrthogonalGroup p q) P]
  [ContMDiffFiberBundle ∞ (IndefOrthogonalGroup p q) P IB IG]

/-- **Corollary to Proposition 5.8**: on a principal `O(p, q)`-bundle `P`, such as the bundle
`OM` of orthonormal frames of a metric of signature `(p, q)`, the metric tensor `g_{bc}` is the
invariant tensor field defined by `η_{bc}`, and so `∇_a g_{bc} = 0` for every connection on
`P`. -/
theorem covariantDeriv_metricTensor_eq_zero
    (A : PrincipalConnectionForm (G := IndefOrthogonalGroup p q) IB IG P)
    (b : B) (w : TangentSpace IB b) :
    covariantDeriv A
      (invariantAssociatedSection (P := P) (BilinFormSpace.eta p q) indefOrthogonal_eta_invariant)
      b w = 0 :=
  covariantDeriv_invariantAssociatedSection A (BilinFormSpace.eta p q)
    indefOrthogonal_eta_invariant b w

/-- **Corollary to Proposition 5.8**, in terms of parallel transport: along every `C¹`
horizontal curve `αP` of a connection on a principal `O(p, q)`-bundle, parallel transport
preserves the metric tensor. -/
theorem metricTensor_parallelTransport
    (A : PrincipalConnectionForm (G := IndefOrthogonalGroup p q) IB IG P)
    (αP : ℝ → ManifoldTotalSpace (IndefOrthogonalGroup p q) P)
    (hαP_diff : ∀ t, MDifferentiableAt 𝓘(ℝ, ℝ) (IB.prod IG) αP t)
    (hαP_hor : ∀ t, A.toFun (αP t) (mfderiv 𝓘(ℝ, ℝ) (IB.prod IG) αP t 1) = 0) (t : ℝ) :
    invariantAssociatedSection (P := P) (BilinFormSpace.eta p q) indefOrthogonal_eta_invariant
        (manifoldProj P (αP t)) =
      AssociatedBundle.mk (IndefOrthogonalGroup p q)
        ((ManifoldTotalSpace.homeomorph (IndefOrthogonalGroup p q) P).symm (αP t)).snd
        (sectionFunctionM
          (invariantAssociatedSection (P := P) (BilinFormSpace.eta p q)
            indefOrthogonal_eta_invariant) (αP 0)) :=
  invariantAssociatedSection_parallelTransport A (BilinFormSpace.eta p q)
    indefOrthogonal_eta_invariant αP hαP_diff hαP_hor t

end Orthogonal

/-- **Corollary to Proposition 5.8** for oriented frames: on a principal `SO(p, q)`-bundle `P`,
the metric tensor satisfies `∇_a g_{bc} = 0` for every connection on `P`. -/
theorem covariantDeriv_orientedMetricTensor_eq_zero
    [ChartedSpace HG (IndefSpecialOrthogonalGroup p q)]
    [LieGroup IG ∞ (IndefSpecialOrthogonalGroup p q)]
    {P : B → Type*} [TopologicalSpace (TotalSpace (IndefSpecialOrthogonalGroup p q) P)]
    [∀ b, TopologicalSpace (P b)] [FiberBundle (IndefSpecialOrthogonalGroup p q) P]
    [∀ b, MulAction (IndefSpecialOrthogonalGroup p q)ᵐᵒᵖ (P b)]
    [PrincipalBundle (IndefSpecialOrthogonalGroup p q) P]
    [ContMDiffFiberBundle ∞ (IndefSpecialOrthogonalGroup p q) P IB IG]
    (A : PrincipalConnectionForm (G := IndefSpecialOrthogonalGroup p q) IB IG P)
    (b : B) (w : TangentSpace IB b) :
    covariantDeriv A
      (invariantAssociatedSection (P := P) (BilinFormSpace.eta p q)
        indefSpecialOrthogonal_eta_invariant) b w = 0 :=
  covariantDeriv_invariantAssociatedSection A (BilinFormSpace.eta p q)
    indefSpecialOrthogonal_eta_invariant b w

end CorollaryProp58

/-! ### The infinitesimal action of `𝔤𝔩(n, ℝ)` on bilinear forms -/

section InfinitesimalAction

variable {n : ℕ}

/-- The inclusion `GL (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ` has manifold derivative `id` at the
identity. -/
theorem hasMFDerivAt_gl_val_one (n : ℕ) :
    HasMFDerivAt 𝓘GL(n) 𝓘GL(n)
      (fun g : GL (Fin n) ℝ ↦ g.val) 1
      (ContinuousLinearMap.id ℝ (Matrix (Fin n) (Fin n) ℝ)) := by
  refine ⟨(Units.contMDiff_val (𝕜 := ℝ) (n := ∞)).continuous.continuousAt, ?_⟩
  -- In the charts, which are the inclusion and the identity, the map is the identity near `1`.
  have hev : (fun A : Matrix (Fin n) (Fin n) ℝ ↦
      extChartAt 𝓘GL(n) (1 : Matrix (Fin n) (Fin n) ℝ)
        (((extChartAt 𝓘GL(n) (1 : GL (Fin n) ℝ)).symm A).val)) =ᶠ[
          𝓝 (1 : Matrix (Fin n) (Fin n) ℝ)] id := by
    have hopen : IsOpen (Set.range (Units.val : GL (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ)) :=
      Units.isOpenEmbedding_val.isOpen_range
    filter_upwards [hopen.mem_nhds ⟨1, rfl⟩] with A ⟨g, hg⟩
    subst hg
    have hsymm : (extChartAt 𝓘GL(n) (1 : GL (Fin n) ℝ)).symm g.val = g := by
      have h1 : extChartAt 𝓘GL(n) (1 : GL (Fin n) ℝ) g = g.val := rfl
      rw [← h1]
      exact (extChartAt 𝓘GL(n) (1 : GL (Fin n) ℝ)).left_inv (by simp)
    simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, id_eq, hsymm]
  exact ((hasFDerivAt_id (1 : Matrix (Fin n) (Fin n) ℝ)).congr_of_eventuallyEq
    hev).hasFDerivWithinAt

/-- The congruence `A ↦ Aᵀ * M * A` has derivative `X ↦ M * X + Xᵀ * M` at `A = 1`. -/
private theorem exists_hasFDerivAt_congr_one (M : Matrix (Fin n) (Fin n) ℝ) :
    ∃ D : Matrix (Fin n) (Fin n) ℝ →L[ℝ] Matrix (Fin n) (Fin n) ℝ,
      HasFDerivAt (fun A : Matrix (Fin n) (Fin n) ℝ ↦ Aᵀ * M * A) D 1 ∧
        ∀ X, D X = M * X + Xᵀ * M := by
  let L : Matrix (Fin n) (Fin n) ℝ →L[ℝ] Matrix (Fin n) (Fin n) ℝ :=
    ((ContinuousLinearMap.mul ℝ (Matrix (Fin n) (Fin n) ℝ)).flip M).comp
      (BilinFormSpace.transposeCLM n)
  have hL : ∀ A, L A = Aᵀ * M := fun A ↦ by
    simp only [L, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
      ContinuousLinearMap.mul_apply', BilinFormSpace.transposeCLM_apply]
  have hD := L.hasFDerivAt.mul' (hasFDerivAt_id (1 : Matrix (Fin n) (Fin n) ℝ))
  refine ⟨_, hD.congr_of_eventuallyEq (.of_forall fun A ↦ (congrArg (· * A) (hL A)).symm),
    fun X ↦ ?_⟩
  -- Evaluate the product-rule derivative `L 1 • id + L <• 1` at `X`.
  change L 1 * X + L X * 1 = M * X + Xᵀ * M
  rw [hL, hL, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]

/-- Inversion followed by the inclusion `GL (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ` has the same
derivative at `1` as inversion. -/
private theorem hasMFDerivAt_gl_inv_val_one (n : ℕ) :
    HasMFDerivAt 𝓘GL(n) 𝓘GL(n)
      (fun g : GL (Fin n) ℝ ↦ g⁻¹.val) 1
      (mfderiv 𝓘GL(n) 𝓘GL(n)
        (fun g : GL (Fin n) ℝ ↦ g⁻¹) 1) := by
  let IGL := 𝓘GL(n)
  have hinv_diff : MDifferentiableAt IGL IGL (fun g : GL (Fin n) ℝ ↦ g⁻¹) 1 :=
    (contMDiff_inv (I := IGL) (n := ∞) (G := GL (Fin n) ℝ)).mdifferentiable (by simp) 1
  have hcomp := (hasMFDerivAt_gl_val_one n).comp (1 : GL (Fin n) ℝ)
    (by simpa only [inv_one] using hinv_diff.hasMFDerivAt)
  exact hcomp.congr_mfderiv (ContinuousLinearMap.id_comp _)

/-- The derivative of inversion on `GL (Fin n) ℝ` at `1` is `X ↦ -X`, as matrices. -/
private theorem mfderiv_gl_inv_one_apply
    (X : GroupLieAlgebra 𝓘GL(n) (GL (Fin n) ℝ)) :
    (mfderiv 𝓘GL(n) 𝓘GL(n)
      (fun g : GL (Fin n) ℝ ↦ g⁻¹) 1 X : Matrix (Fin n) (Fin n) ℝ) =
      -(show Matrix (Fin n) (Fin n) ℝ from X) := by
  let IGL := 𝓘GL(n)
  have h1 := GroupLieAlgebra.mfderiv_inv_one_apply (I := IGL) (G := GL (Fin n) ℝ) X
  -- The value lies in the tangent space at `1⁻¹`; transport it to the tangent space at `1`.
  have h2 : ∀ (g : GL (Fin n) ℝ) (_ : g = 1) (u : TangentSpace IGL g),
      HEq u (-X : TangentSpace IGL (1 : GL (Fin n) ℝ)) →
      (show Matrix (Fin n) (Fin n) ℝ from u) = -(show Matrix (Fin n) (Fin n) ℝ from X) := by
    rintro _ rfl _ he; exact eq_of_heq he
  exact h2 (1 : GL (Fin n) ℝ)⁻¹ inv_one _ (by rw [inv_one] at h1 ⊢; exact heq_of_eq h1)

/-- The infinitesimal action of `X ∈ 𝔤𝔩(n, ℝ)` on a bilinear form `M` is
`X · M = -(Xᵀ * M + M * X)`, the derivative at `g = 1` of `g • M = (g⁻¹)ᵀ * M * g⁻¹`. -/
theorem glBilin_repDeriv
    (X : GroupLieAlgebra 𝓘GL(n) (GL (Fin n) ℝ)) (M : BilinFormSpace n) :
    repDeriv 𝓘GL(n) X M =
      ⟨-((show Matrix (Fin n) (Fin n) ℝ from X)ᵀ * M.val +
        M.val * (show Matrix (Fin n) (Fin n) ℝ from X))⟩ := by
  let IGL := 𝓘GL(n)
  let q : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ := fun A ↦ Aᵀ * M.val * A
  obtain ⟨dQ, hq, hdQ⟩ := exists_hasFDerivAt_congr_one M.val
  -- The orbit map `g ↦ g • M` is `g ↦ g⁻¹` followed by the congruence `q`.
  have hsmul_eq : (fun g : GL (Fin n) ℝ ↦ g • M) =
      ((BilinFormSpace.toMatrixCLE n).symm ∘ q) ∘ (fun g : GL (Fin n) ℝ ↦ g⁻¹.val) := by
    funext g; rfl
  have hm_outer : HasMFDerivAt IGL 𝓘(ℝ, BilinFormSpace n)
      ((BilinFormSpace.toMatrixCLE n).symm ∘ q) ((1 : GL (Fin n) ℝ)⁻¹.val)
      ((BilinFormSpace.toMatrixCLE n).symm.toContinuousLinearMap.comp dQ) := by
    rw [show (1 : GL (Fin n) ℝ)⁻¹.val = (1 : Matrix (Fin n) (Fin n) ℝ) by simp]
    exact hasMFDerivAt_iff_hasFDerivAt.mpr
      ((BilinFormSpace.toMatrixCLE n).symm.toContinuousLinearMap.hasFDerivAt.comp 1 hq)
  -- Chain rule.
  have htot : HasMFDerivAt IGL 𝓘(ℝ, BilinFormSpace n) (fun g : GL (Fin n) ℝ ↦ g • M) 1
      (((BilinFormSpace.toMatrixCLE n).symm.toContinuousLinearMap.comp dQ).comp
        (mfderiv IGL IGL (fun g : GL (Fin n) ℝ ↦ g⁻¹) 1)) := by
    rw [hsmul_eq]
    exact HasMFDerivAt.comp (I := IGL) (I' := IGL) (I'' := 𝓘(ℝ, BilinFormSpace n))
      (g := (BilinFormSpace.toMatrixCLE n).symm ∘ q) (f := fun g : GL (Fin n) ℝ ↦ g⁻¹.val)
      (1 : GL (Fin n) ℝ) hm_outer (hasMFDerivAt_gl_inv_val_one n)
  have hrep : repDeriv IGL X M = (BilinFormSpace.toMatrixCLE n).symm
      (dQ (mfderiv IGL IGL (fun g : GL (Fin n) ℝ ↦ g⁻¹) 1 X)) := by
    rw [repDeriv_eq, mfderivVal_eq]
    exact congrArg (fun f ↦ (f X : BilinFormSpace n)) htot.mfderiv
  have hneg : ∀ Y : Matrix (Fin n) (Fin n) ℝ,
      M.val * -Y + (-Y)ᵀ * M.val = -(Yᵀ * M.val + M.val * Y) := fun Y ↦ by
    rw [Matrix.transpose_neg, Matrix.mul_neg, Matrix.neg_mul, neg_add_rev]
  rw [hrep, mfderiv_gl_inv_one_apply X, hdQ, BilinFormSpace.toMatrixCLE_symm_apply]
  exact BilinFormSpace.ext (hneg _)

/-- A matrix `X` acts trivially on the standard form `η` of signature `(p, q)` if and only if
`X ∈ 𝔬(p, q)`, that is, `Xᵀ η + η X = 0`. -/
theorem glBilin_repDeriv_eta_eq_zero_iff
    (X : GroupLieAlgebra 𝓘GL(p + q) (GL (Fin (p + q)) ℝ)) :
    repDeriv 𝓘GL(p + q) X (BilinFormSpace.eta p q) = 0 ↔
      isPseudoOrthogonalLieAlg p q X := by
  rw [glBilin_repDeriv, BilinFormSpace.ext_iff]
  exact neg_eq_zero

end InfinitesimalAction

/-! ### Frames in a smooth principal bundle -/

section Frames

variable {G : Type*} [Group G] [TopologicalSpace G]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  [ChartedSpace HG G] [LieGroup IG ∞ G]
  {Q : B → Type*} [TopologicalSpace (TotalSpace G Q)] [∀ b, TopologicalSpace (Q b)]
  [FiberBundle G Q] [∀ b, MulAction Gᵐᵒᵖ (Q b)] [PrincipalBundle G Q]
  [ContMDiffFiberBundle ∞ G Q IB IG]

omit [∀ b, MulAction Gᵐᵒᵖ (Q b)] [PrincipalBundle G Q] in
/-- Every fibre of a principal bundle is nonempty. -/
private theorem exists_manifoldProj_eq (b : B) :
    ∃ x : ManifoldTotalSpace G Q, manifoldProj Q x = b :=
  ⟨ManifoldTotalSpace.homeomorph G Q ⟨b, (FiberBundle.homeomorphAt G Q b).symm 1⟩, by
    simp only [manifoldProj, Homeomorph.symm_apply_apply]⟩

/-- Two points in the same fibre of a principal bundle differ by a group element. -/
private theorem exists_op_smul_eq (y z : ManifoldTotalSpace G Q)
    (h : manifoldProj Q z = manifoldProj Q y) : ∃ g : G, z = op g • y := by
  obtain ⟨⟨b, u⟩, rfl⟩ := (ManifoldTotalSpace.homeomorph G Q).surjective y
  obtain ⟨⟨b', v⟩, rfl⟩ := (ManifoldTotalSpace.homeomorph G Q).surjective z
  obtain rfl : b' = b := by
    simpa only [manifoldProj, Homeomorph.symm_apply_apply] using h
  refine ⟨division G u v, ?_⟩
  rw [ManifoldTotalSpace.smul_homeomorph]
  exact congrArg _ (TotalSpace.ext rfl (heq_of_eq (smul_division u v).symm))

omit [IsManifold IB ∞ B] [ContMDiffFiberBundle ∞ G Q IB IG] in
/-- Right translation by a fixed group element is differentiable. -/
private theorem mdifferentiableAt_op_smul (g : G) (y : ManifoldTotalSpace G Q) :
    MDifferentiableAt (IB.prod IG) (IB.prod IG)
      (fun z : ManifoldTotalSpace G Q ↦ op g • z) y :=
  ((TauCeti.PrincipalBundle.contMDiff_op_smul (n := ∞) (IB := IB) (IG := IG) (P := Q)).comp
    (contMDiff_id.prodMk contMDiff_const)).mdifferentiable (by simp) y

omit [IsManifold IB ∞ B] [ContMDiffFiberBundle ∞ G Q IB IG] in
/-- The derivatives of right translation by `g` and by `g⁻¹` are mutually inverse. -/
private theorem mfderiv_op_smul_mfderiv_op_inv_smul (g : G) (y : ManifoldTotalSpace G Q)
    (u : TangentSpace (IB.prod IG) (op g • y)) :
    mfderiv (IB.prod IG) (IB.prod IG) (fun z : ManifoldTotalSpace G Q ↦ op g • z) y
      (mfderiv (IB.prod IG) (IB.prod IG) (fun z : ManifoldTotalSpace G Q ↦ op g⁻¹ • z)
        (op g • y) u) = u := by
  have hcancel : op g⁻¹ • (op g • y) = y := by
    rw [← smul_assoc, smul_eq_mul, ← op_mul, mul_inv_cancel, op_one, one_smul]
  have hcomp_id : (fun z : ManifoldTotalSpace G Q ↦ op g • z) ∘ (fun z ↦ op g⁻¹ • z) = id := by
    funext z
    simp only [Function.comp_apply, id_eq, ← smul_assoc, smul_eq_mul, ← op_mul,
      inv_mul_cancel, op_one, one_smul]
  -- Chain rule at `op g • y`; the outer derivative is taken at `op g⁻¹ • (op g • y)`.
  have h1 := (mdifferentiableAt_op_smul (IB := IB) (IG := IG) g
    (op g⁻¹ • (op g • y))).hasMFDerivAt.comp (op g • y)
    (mdifferentiableAt_op_smul (IB := IB) (IG := IG) g⁻¹ (op g • y)).hasMFDerivAt
  rw [hcomp_id] at h1
  have h2 := h1.mfderiv.symm.trans (hasMFDerivAt_id (I := IB.prod IG) (x := op g • y)).mfderiv
  -- Transport along `op g⁻¹ • (op g • y) = y`.
  have h3 : ∀ (y' : ManifoldTotalSpace G Q) (_ : y' = y)
      (D : TangentSpace (IB.prod IG) (op g • y) →L[ℝ] TangentSpace (IB.prod IG) y'),
      (mfderiv (IB.prod IG) (IB.prod IG) (fun z : ManifoldTotalSpace G Q ↦ op g • z) y').comp D =
        ContinuousLinearMap.id ℝ (TangentSpace (IB.prod IG) (op g • y)) →
      mfderiv (IB.prod IG) (IB.prod IG) (fun z : ManifoldTotalSpace G Q ↦ op g • z) y (D u) =
        u := by
    rintro _ rfl D hD
    exact congrArg (fun F ↦ F u) hD
  exact h3 _ hcancel _ h2

variable (G Q) in
/-- The local section of `Q` through the identity in the trivialization at `b₀`. -/
private def localFrame (b₀ y : B) : ManifoldTotalSpace G Q :=
  ManifoldTotalSpace.homeomorph G Q
    ((FiberBundle.trivializationAt G Q b₀).toOpenPartialHomeomorph.symm (y, 1))

omit [∀ b, MulAction Gᵐᵒᵖ (Q b)] [PrincipalBundle G Q] in
private theorem manifoldProj_localFrame {b₀ y : B}
    (hy : y ∈ (FiberBundle.trivializationAt G Q b₀).baseSet) :
    manifoldProj Q (localFrame G Q b₀ y) = y := by
  simp only [manifoldProj, localFrame, Homeomorph.symm_apply_apply]
  exact (FiberBundle.trivializationAt G Q b₀).proj_symm_apply
    ((FiberBundle.trivializationAt G Q b₀).mem_target.mpr hy)

omit [∀ b, MulAction Gᵐᵒᵖ (Q b)] [PrincipalBundle G Q] in
private theorem eventually_manifoldProj_localFrame (b₀ : B) :
    ∀ᶠ y in 𝓝 b₀, manifoldProj Q (localFrame G Q b₀ y) = y :=
  Filter.eventually_of_mem ((FiberBundle.trivializationAt G Q b₀).open_baseSet.mem_nhds
    (FiberBundle.mem_baseSet_trivializationAt G Q b₀)) fun _ ↦ manifoldProj_localFrame

omit [IsManifold IB ∞ B] [LieGroup IG ∞ G] [∀ b, MulAction Gᵐᵒᵖ (Q b)] [PrincipalBundle G Q] in
private theorem contMDiffOn_localFrame (b₀ : B) :
    ContMDiffOn IB (IB.prod IG) ∞ (localFrame G Q b₀)
      (FiberBundle.trivializationAt G Q b₀).baseSet :=
  (TauCeti.ManifoldTotalSpace.contMDiffOn_trivialization_symm (n := ∞) (F := G) (E := Q)
    (IB := IB) (IF := IG) (FiberBundle.trivializationAt G Q b₀)).comp
    (contMDiffOn_id.prodMk contMDiffOn_const)
    fun _ hy ↦ (FiberBundle.trivializationAt G Q b₀).mem_target.mpr hy

omit [IsManifold IB ∞ B] [LieGroup IG ∞ G] [∀ b, MulAction Gᵐᵒᵖ (Q b)] [PrincipalBundle G Q] in
private theorem mdifferentiableAt_localFrame (b₀ : B) :
    MDifferentiableAt IB (IB.prod IG) (localFrame G Q b₀) b₀ :=
  ((contMDiffOn_localFrame b₀).contMDiffAt
    ((FiberBundle.trivializationAt G Q b₀).open_baseSet.mem_nhds
      (FiberBundle.mem_baseSet_trivializationAt G Q b₀))).mdifferentiableAt (by simp)

omit [IsManifold IB ∞ B] in
/-- Two tangent vectors at equal base points that agree in the model space agree up to the
transport along the equality. -/
private theorem tangent_eq_cast {b₁ b₂ : B} (h : b₁ = b₂) (t : TangentSpace IB b₁)
    (v : TangentSpace IB b₂) (htv : (show EB from t) = (show EB from v)) : t = h.symm ▸ v := by
  subst h; exact htv

end Frames

/-! ### Proposition 5.7: metric connections are the `𝔬(p, q)`-valued connections -/

section ReductionMetricConnection

variable {EH : Type*} [NormedAddCommGroup EH] [NormedSpace ℝ EH]
  {HH : Type*} [TopologicalSpace HH] {IH : ModelWithCorners ℝ EH HH}
  [ChartedSpace HH (IndefOrthogonalGroup p q)] [LieGroup IH ∞ (IndefOrthogonalGroup p q)]
  {R : B → Type*} [TopologicalSpace (TotalSpace (IndefOrthogonalGroup p q) R)]
  [∀ b, TopologicalSpace (R b)] [FiberBundle (IndefOrthogonalGroup p q) R]
  [∀ b, MulAction (IndefOrthogonalGroup p q)ᵐᵒᵖ (R b)]
  [PrincipalBundle (IndefOrthogonalGroup p q) R]
  [ContMDiffFiberBundle ∞ (IndefOrthogonalGroup p q) R IB IH]
  {P : B → Type*} [TopologicalSpace (TotalSpace (GL (Fin (p + q)) ℝ) P)]
  [∀ b, TopologicalSpace (P b)] [FiberBundle (GL (Fin (p + q)) ℝ) P]
  [∀ b, MulAction (GL (Fin (p + q)) ℝ)ᵐᵒᵖ (P b)]
  [PrincipalBundle (GL (Fin (p + q)) ℝ) P]
  [ContMDiffFiberBundle ∞ (GL (Fin (p + q)) ℝ) P IB 𝓘GL(p + q)]
  (r : SmoothPrincipalReduction IB IH 𝓘GL(p + q) (IndefOrthogonalGroup p q).subtype R P)

/-- The metric tensor defined by a smooth `O(p, q)`-reduction `r : R → P` of the
`GL(p + q, ℝ)`-bundle `P`: the section of `P ×_{GL} BilinFormSpace (p + q)` whose value at `b`
is `[r(x), η]` for any `x ∈ R` over `b`. Here `R` plays the role of the bundle of orthonormal
frames of the metric. -/
def metricSectionOfReduction (b : B) :
    AssociatedBundle (GL (Fin (p + q)) ℝ) P (BilinFormSpace (p + q)) b :=
  let x₀ : ManifoldTotalSpace (IndefOrthogonalGroup p q) R :=
    ManifoldTotalSpace.homeomorph (IndefOrthogonalGroup p q) R
      ⟨b, (FiberBundle.homeomorphAt (IndefOrthogonalGroup p q) R b).symm 1⟩
  have hproj : manifoldProj P (r.toFun x₀) = b :=
    (r.proj_eq x₀).trans (by simp only [manifoldProj, x₀, Homeomorph.symm_apply_apply])
  hproj ▸ AssociatedBundle.mk (GL (Fin (p + q)) ℝ)
    ((ManifoldTotalSpace.homeomorph (GL (Fin (p + q)) ℝ) P).symm (r.toFun x₀)).snd
    (BilinFormSpace.eta p q)

omit [IsManifold IB ∞ B] [ContMDiffFiberBundle ∞ (GL (Fin (p + q)) ℝ) P IB 𝓘GL(p + q)] in
/-- The class `[y, η]` does not change when the frame `y` is moved by an element of
`O(p, q)`, also after transport along equalities of base points. -/
private theorem mk_eta_eq_of_eq_op_smul {b : B} (h : IndefOrthogonalGroup p q)
    (y z : ManifoldTotalSpace (GL (Fin (p + q)) ℝ) P) (hy : manifoldProj P y = b)
    (hz : manifoldProj P z = b) (hzy : z = op h.val • y) :
    (hy ▸ AssociatedBundle.mk (GL (Fin (p + q)) ℝ)
        ((ManifoldTotalSpace.homeomorph (GL (Fin (p + q)) ℝ) P).symm y).snd
        (BilinFormSpace.eta p q) :
      AssociatedBundle (GL (Fin (p + q)) ℝ) P (BilinFormSpace (p + q)) b) =
      hz ▸ AssociatedBundle.mk (GL (Fin (p + q)) ℝ)
        ((ManifoldTotalSpace.homeomorph (GL (Fin (p + q)) ℝ) P).symm z).snd
        (BilinFormSpace.eta p q) := by
  subst hzy
  -- Moving the fibre coordinate by `h` does not change the class, since `h • η = η`.
  have hgen : ∀ (b₁ : B) (hb₁ : b₁ = b) (p₁ : P b₁),
      (hb₁ ▸ AssociatedBundle.mk (GL (Fin (p + q)) ℝ) p₁ (BilinFormSpace.eta p q) :
        AssociatedBundle (GL (Fin (p + q)) ℝ) P (BilinFormSpace (p + q)) b) =
      hb₁ ▸ AssociatedBundle.mk (GL (Fin (p + q)) ℝ) (op h.val • p₁)
        (BilinFormSpace.eta p q) := by
    rintro _ rfl p₁
    rw [AssociatedBundle.mk_smul]
    exact congrArg (AssociatedBundle.mk _ p₁) (indefOrthogonal_eta_invariant h).symm
  -- Read `op h • y` in the total space, where it only changes the fibre coordinate.
  have haux : ∀ (t : TotalSpace (GL (Fin (p + q)) ℝ) P) (ht : t.proj = b)
      (_ : t = ⟨manifoldProj P y, op h.val •
        ((ManifoldTotalSpace.homeomorph (GL (Fin (p + q)) ℝ) P).symm y).snd⟩),
      (hy ▸ AssociatedBundle.mk (GL (Fin (p + q)) ℝ)
        (op h.val • ((ManifoldTotalSpace.homeomorph (GL (Fin (p + q)) ℝ) P).symm y).snd)
        (BilinFormSpace.eta p q) :
        AssociatedBundle (GL (Fin (p + q)) ℝ) P (BilinFormSpace (p + q)) b) =
      ht ▸ AssociatedBundle.mk (GL (Fin (p + q)) ℝ) t.snd (BilinFormSpace.eta p q) := by
    rintro _ _ rfl; rfl
  exact (hgen _ hy _).trans (haux _ hz (ManifoldTotalSpace.homeomorph_symm_smul _ _))

omit [IsManifold IB ∞ B] [LieGroup IH ∞ (IndefOrthogonalGroup p q)]
  [ContMDiffFiberBundle ∞ (IndefOrthogonalGroup p q) R IB IH]
  [ContMDiffFiberBundle ∞ (GL (Fin (p + q)) ℝ) P IB 𝓘GL(p + q)] in
/-- At any orthonormal frame `x ∈ R`, `metricSectionOfReduction r (π_R x) = [r(x), η]`. -/
theorem metricSectionOfReduction_eq_mk (x : ManifoldTotalSpace (IndefOrthogonalGroup p q) R) :
    metricSectionOfReduction r (manifoldProj P (r.toFun x)) =
      AssociatedBundle.mk (GL (Fin (p + q)) ℝ)
        ((ManifoldTotalSpace.homeomorph (GL (Fin (p + q)) ℝ) P).symm (r.toFun x)).snd
        (BilinFormSpace.eta p q) := by
  let b := manifoldProj P (r.toFun x)
  let x₀ : ManifoldTotalSpace (IndefOrthogonalGroup p q) R :=
    ManifoldTotalSpace.homeomorph (IndefOrthogonalGroup p q) R
      ⟨b, (FiberBundle.homeomorphAt (IndefOrthogonalGroup p q) R b).symm 1⟩
  have hx₀ : manifoldProj R x₀ = b := by
    simp only [manifoldProj, x₀, Homeomorph.symm_apply_apply]
  obtain ⟨h, hx⟩ := exists_op_smul_eq x₀ x ((r.proj_eq x).symm.trans hx₀.symm)
  exact mk_eta_eq_of_eq_op_smul h (r.toFun x₀) (r.toFun x) ((r.proj_eq x₀).trans hx₀) rfl
    (by rw [hx, r.equivariant]; rfl)

omit [IsManifold IB ∞ B] [LieGroup IH ∞ (IndefOrthogonalGroup p q)]
  [ContMDiffFiberBundle ∞ (IndefOrthogonalGroup p q) R IB IH]
  [ContMDiffFiberBundle ∞ (GL (Fin (p + q)) ℝ) P IB 𝓘GL(p + q)] in
/-- On the reduced bundle `R`, the frame function of `metricSectionOfReduction r` is constantly
equal to `η`. -/
theorem sectionFunctionM_metricSectionOfReduction_comp
    (x : ManifoldTotalSpace (IndefOrthogonalGroup p q) R) :
    sectionFunctionM (metricSectionOfReduction r) (r.toFun x) = BilinFormSpace.eta p q :=
  (sectionFunctionM_eq_iff (metricSectionOfReduction r) (r.toFun x) _).mpr
    (metricSectionOfReduction_eq_mk r x).symm

omit [IsManifold IB ∞ B] [LieGroup IH ∞ (IndefOrthogonalGroup p q)]
  [ContMDiffFiberBundle ∞ (IndefOrthogonalGroup p q) R IB IH]
  [ContMDiffFiberBundle ∞ (GL (Fin (p + q)) ℝ) P IB 𝓘GL(p + q)] in
/-- At the frame `r(x) · g` the frame function of the metric takes the value `gᵀ η g`. -/
private theorem sectionFunctionM_metricSectionOfReduction_op_smul (g : GL (Fin (p + q)) ℝ)
    (x : ManifoldTotalSpace (IndefOrthogonalGroup p q) R) :
    sectionFunctionM (metricSectionOfReduction r) (op g • r.toFun x) =
      (BilinFormSpace.toMatrixCLE (p + q)).symm (g.valᵀ * etaMatrix p q * g.val) := by
  rw [sectionFunctionM_op_smul, sectionFunctionM_metricSectionOfReduction_comp]
  apply BilinFormSpace.ext
  -- Unfold the action `g⁻¹ • η = ((g⁻¹)⁻¹)ᵀ η (g⁻¹)⁻¹`.
  change ((g⁻¹)⁻¹.val)ᵀ * etaMatrix p q * (g⁻¹)⁻¹.val = g.valᵀ * etaMatrix p q * g.val
  rw [inv_inv]

omit [IsManifold IB ∞ B] [LieGroup IH ∞ (IndefOrthogonalGroup p q)]
  [ContMDiffFiberBundle ∞ (GL (Fin (p + q)) ℝ) P IB 𝓘GL(p + q)] in
/-- Near any point `y₀` of `P` there is a smooth `GL(p + q, ℝ)`-valued function `g` such that
every nearby frame `y` is of the form `r(x) · g(y)` for some `x ∈ R`. -/
private theorem exists_contMDiffOn_gauge (y₀ : ManifoldTotalSpace (GL (Fin (p + q)) ℝ) P) :
    ∃ (W : Set (ManifoldTotalSpace (GL (Fin (p + q)) ℝ) P))
      (g : ManifoldTotalSpace (GL (Fin (p + q)) ℝ) P → GL (Fin (p + q)) ℝ),
      IsOpen W ∧ y₀ ∈ W ∧ ContMDiffOn (IB.prod 𝓘GL(p + q)) 𝓘GL(p + q) ∞ g W ∧
        ∀ y ∈ W, ∃ x, y = op (g y) • r.toFun x := by
  classical
  let eR := FiberBundle.trivializationAt (IndefOrthogonalGroup p q) R (manifoldProj P y₀)
  let s := localFrame (IndefOrthogonalGroup p q) R (manifoldProj P y₀)
  let W : Set (ManifoldTotalSpace (GL (Fin (p + q)) ℝ) P) := manifoldProj P ⁻¹' eR.baseSet
  have hproj : ∀ y ∈ W, manifoldProj P (r.toFun (s (manifoldProj P y))) = manifoldProj P y :=
    fun y hy ↦ (r.proj_eq _).trans (manifoldProj_localFrame hy)
  -- The fibre coordinate of `r (s (π y))`, as an element of the fibre of `P` through `y`.
  let pRS : ∀ y : ManifoldTotalSpace (GL (Fin (p + q)) ℝ) P, P (manifoldProj P y) := fun y ↦
    if hy : y ∈ W then
      cast (congrArg P (hproj y hy))
        ((ManifoldTotalSpace.homeomorph (GL (Fin (p + q)) ℝ) P).symm
          (r.toFun (s (manifoldProj P y)))).snd
    else ((ManifoldTotalSpace.homeomorph (GL (Fin (p + q)) ℝ) P).symm y).snd
  have hpRS_eq : ∀ y ∈ W, ManifoldTotalSpace.homeomorph (GL (Fin (p + q)) ℝ) P
      ⟨manifoldProj P y, pRS y⟩ = r.toFun (s (manifoldProj P y)) := fun y hy ↦ by
    apply (ManifoldTotalSpace.homeomorph (GL (Fin (p + q)) ℝ) P).symm.injective
    rw [Homeomorph.symm_apply_apply]
    simp only [pRS, hy, ↓reduceDIte]
    exact TotalSpace.ext (hproj y hy).symm (cast_heq _ _)
  have hpRS_on : ContMDiffOn (IB.prod 𝓘GL(p + q)) (IB.prod 𝓘GL(p + q)) ∞
      (fun y ↦ ManifoldTotalSpace.homeomorph (GL (Fin (p + q)) ℝ) P
        ⟨manifoldProj P y, pRS y⟩) W :=
    (r.contMDiff.comp_contMDiffOn ((contMDiffOn_localFrame _).comp
      (TauCeti.ManifoldTotalSpace.contMDiff_proj (n := ∞) (F := GL (Fin (p + q)) ℝ) (E := P)
        (IB := IB) (IF := 𝓘GL(p + q))).contMDiffOn fun _ hy ↦ hy)).congr hpRS_eq
  -- The group element carrying `r (s (π y))` to `y`.
  let g : ManifoldTotalSpace (GL (Fin (p + q)) ℝ) P → GL (Fin (p + q)) ℝ := fun y ↦
    division (GL (Fin (p + q)) ℝ) (pRS y)
      ((ManifoldTotalSpace.homeomorph (GL (Fin (p + q)) ℝ) P).symm y).snd
  refine ⟨W, g, eR.open_baseSet.preimage (TauCeti.ManifoldTotalSpace.contMDiff_proj (n := ∞)
      (F := GL (Fin (p + q)) ℝ) (E := P) (IB := IB) (IF := 𝓘GL(p + q))).continuous,
    FiberBundle.mem_baseSet_trivializationAt _ R _,
    hpRS_on.division (contMDiffOn_id.congr fun y _ ↦ Homeomorph.apply_symm_apply
      (ManifoldTotalSpace.homeomorph (GL (Fin (p + q)) ℝ) P) y),
    fun y hy ↦ ⟨s (manifoldProj P y), ?_⟩⟩
  rw [← hpRS_eq y hy, ManifoldTotalSpace.smul_homeomorph]
  apply (ManifoldTotalSpace.homeomorph (GL (Fin (p + q)) ℝ) P).symm.injective
  rw [Homeomorph.symm_apply_apply]
  exact TotalSpace.ext rfl (heq_of_eq (smul_division _ _)).symm

omit [IsManifold IB ∞ B] [LieGroup IH ∞ (IndefOrthogonalGroup p q)]
  [ContMDiffFiberBundle ∞ (GL (Fin (p + q)) ℝ) P IB 𝓘GL(p + q)] in
/-- The frame function `sectionFunctionM (metricSectionOfReduction r) : P → BilinFormSpace (p + q)`
of the metric is smooth. -/
theorem sectionFunctionM_metricSectionOfReduction_contMDiff :
    ContMDiff (IB.prod 𝓘GL(p + q)) 𝓘(ℝ, BilinFormSpace (p + q)) ∞
      (sectionFunctionM (metricSectionOfReduction r)) := by
  intro y₀
  obtain ⟨W, g, hW, hy₀, hg, hgy⟩ := exists_contMDiffOn_gauge r y₀
  -- Near `y₀` the frame function is `y ↦ (g y)ᵀ η (g y)`, a polynomial in the smooth `g`.
  have hgval : ContMDiffAt (IB.prod 𝓘GL(p + q)) 𝓘GL(p + q) ∞ (fun y ↦ (g y).val) y₀ :=
    (Units.contMDiff_val (𝕜 := ℝ) (n := ∞)).contMDiffAt.comp y₀ (hg.contMDiffAt (hW.mem_nhds hy₀))
  have htr : ContMDiffAt (IB.prod 𝓘GL(p + q)) 𝓘GL(p + q) ∞ (fun y ↦ (g y).valᵀ) y₀ :=
    ((BilinFormSpace.transposeCLM (p + q)).contMDiff.contMDiffAt.comp y₀
      hgval).congr_of_eventuallyEq
      (.of_forall fun _ ↦ (BilinFormSpace.transposeCLM_apply _).symm)
  have hmul : ContMDiff 𝓘(ℝ, Matrix (Fin (p + q)) (Fin (p + q)) ℝ ×
      Matrix (Fin (p + q)) (Fin (p + q)) ℝ) 𝓘GL(p + q) ∞
      (fun pair : Matrix (Fin (p + q)) (Fin (p + q)) ℝ ×
        Matrix (Fin (p + q)) (Fin (p + q)) ℝ ↦ pair.fst * pair.snd) :=
    contMDiff_iff_contDiff.mpr contDiff_mul
  have hloc : ContMDiffAt (IB.prod 𝓘GL(p + q)) 𝓘(ℝ, BilinFormSpace (p + q)) ∞
      (fun y ↦ (BilinFormSpace.toMatrixCLE (p + q)).symm
        ((g y).valᵀ * etaMatrix p q * (g y).val)) y₀ :=
    (BilinFormSpace.toMatrixCLE (p + q)).symm.toContinuousLinearMap.contMDiff.contMDiffAt.comp y₀
      (hmul.contMDiffAt.comp y₀
        ((hmul.contMDiffAt.comp y₀ (htr.prodMk_space contMDiffAt_const)).prodMk_space hgval))
  refine hloc.congr_of_eventuallyEq (Filter.eventually_of_mem (hW.mem_nhds hy₀) fun y hy ↦ ?_)
  obtain ⟨x, hx⟩ := hgy y hy
  exact (congrArg (sectionFunctionM (metricSectionOfReduction r)) hx).trans
    (sectionFunctionM_metricSectionOfReduction_op_smul r (g y) x)

omit [IsManifold IB ∞ B] [LieGroup IH ∞ (IndefOrthogonalGroup p q)]
  [ContMDiffFiberBundle ∞ (GL (Fin (p + q)) ℝ) P IB 𝓘GL(p + q)] in
private theorem mdifferentiableAt_sectionFunctionM_metricSectionOfReduction
    (y : ManifoldTotalSpace (GL (Fin (p + q)) ℝ) P) :
    MDifferentiableAt (IB.prod 𝓘GL(p + q)) 𝓘(ℝ, BilinFormSpace (p + q))
      (sectionFunctionM (metricSectionOfReduction r)) y :=
  (sectionFunctionM_metricSectionOfReduction_contMDiff r).mdifferentiable (by simp) y

omit [IsManifold IB ∞ B] [LieGroup IH ∞ (IndefOrthogonalGroup p q)]
  [ContMDiffFiberBundle ∞ (GL (Fin (p + q)) ℝ) P IB 𝓘GL(p + q)] in
/-- The frame function of the metric is constant along `r`, so its derivative vanishes on
vectors pushed forward from `R`. -/
private theorem mfderivVal_metricSectionOfReduction_mfderiv
    (x : ManifoldTotalSpace (IndefOrthogonalGroup p q) R) (v : TangentSpace (IB.prod IH) x) :
    mfderivVal (IB.prod 𝓘GL(p + q)) (sectionFunctionM (metricSectionOfReduction r)) (r.toFun x)
      (mfderiv (IB.prod IH) (IB.prod 𝓘GL(p + q)) r.toFun x v) = 0 := by
  have hcomp := mfderiv_comp x (mdifferentiableAt_sectionFunctionM_metricSectionOfReduction r _)
    (r.contMDiff.mdifferentiable (by simp) x)
  have hconst : sectionFunctionM (metricSectionOfReduction r) ∘ r.toFun =
      fun _ ↦ BilinFormSpace.eta p q :=
    funext (sectionFunctionM_metricSectionOfReduction_comp r)
  have h1 := congrArg (fun f ↦ (f v : BilinFormSpace (p + q))) hcomp
  rw [hconst] at h1
  rw [mfderivVal_eq]
  exact h1.symm.trans (by simp only [mfderiv_const]; rfl)

omit [LieGroup IH ∞ (IndefOrthogonalGroup p q)] in
/-- If the frame function of the metric has vanishing derivative along the horizontal lift of
`w` at some frame `y` over `b`, then `∇_w g = 0` at `b`. -/
private theorem covariantDeriv_metricSectionOfReduction_eq_zero_of_frame
    (A : PrincipalConnectionForm (G := GL (Fin (p + q)) ℝ) IB 𝓘GL(p + q) P)
    {y : ManifoldTotalSpace (GL (Fin (p + q)) ℝ) P} {b : B} (hy : manifoldProj P y = b)
    (w : TangentSpace IB b)
    (h : mfderivVal (IB.prod 𝓘GL(p + q)) (sectionFunctionM (metricSectionOfReduction r)) y
      (A.horizontalLift y (hy.symm ▸ w)) = 0) :
    covariantDeriv A (metricSectionOfReduction r) b w = 0 := by
  subst hy
  exact (covariantDeriv_eq_zero_iff_mfderiv_horizontalLift A (metricSectionOfReduction r) y
    (mdifferentiableAt_sectionFunctionM_metricSectionOfReduction r y) w).mpr h

omit [LieGroup IH ∞ (IndefOrthogonalGroup p q)] in
/-- Key identity for Proposition 5.7: at an orthonormal frame `x ∈ R` and a tangent vector
`v ∈ T_x R`, the derivative of the frame function of the metric along the horizontal part of
`r_* v` is the infinitesimal action of `A_{r(x)}(r_* v)` on `η`. -/
theorem mfderivVal_metricSectionOfReduction_horizontalLift
    (A : PrincipalConnectionForm (G := GL (Fin (p + q)) ℝ) IB 𝓘GL(p + q) P)
    (x : ManifoldTotalSpace (IndefOrthogonalGroup p q) R) (v : TangentSpace (IB.prod IH) x) :
    mfderivVal (IB.prod 𝓘GL(p + q)) (sectionFunctionM (metricSectionOfReduction r)) (r.toFun x)
        (A.horizontalLift (r.toFun x)
          (mfderiv (IB.prod 𝓘GL(p + q)) IB (manifoldProj P) (r.toFun x)
            (mfderiv (IB.prod IH) (IB.prod 𝓘GL(p + q)) r.toFun x v))) =
      repDeriv 𝓘GL(p + q)
        (A.toFun (r.toFun x) (mfderiv (IB.prod IH) (IB.prod 𝓘GL(p + q)) r.toFun x v))
        (BilinFormSpace.eta p q) := by
  let rv := mfderiv (IB.prod IH) (IB.prod 𝓘GL(p + q)) r.toFun x v
  -- The horizontal part of `r_* v` is `r_* v` minus the fundamental vector field of `A (r_* v)`.
  have hhor : A.horizontalLift (r.toFun x)
      (mfderiv (IB.prod 𝓘GL(p + q)) IB (manifoldProj P) (r.toFun x) rv) =
      rv - rightFundamentalVectorField (IB.prod 𝓘GL(p + q)) (A.toFun (r.toFun x) rv)
        (r.toFun x) := by
    rw [A.eq_verticalLinearEquiv_symm_sub_horizontalLift (r.toFun x) rv,
      rightFundamentalVectorField_verticalLinearEquiv_symm]
    exact (sub_sub_cancel _ _).symm
  rw [hhor, mfderivVal_sub, mfderivVal_metricSectionOfReduction_mfderiv, zero_sub,
    mfderiv_sectionFunctionM_fundamental (metricSectionOfReduction r) (r.toFun x)
      (mdifferentiableAt_sectionFunctionM_metricSectionOfReduction r _),
    neg_neg, sectionFunctionM_metricSectionOfReduction_comp]

omit [IsManifold IB ∞ B] [LieGroup IH ∞ (IndefOrthogonalGroup p q)]
  [ContMDiffFiberBundle ∞ (IndefOrthogonalGroup p q) R IB IH]
  [ContMDiffFiberBundle ∞ (GL (Fin (p + q)) ℝ) P IB 𝓘GL(p + q)] in
/-- Pushing a section `σ` of `R` forward along `r` and projecting to the base gives the
identity, and so does the derivative. -/
private theorem mfderiv_manifoldProj_mfderiv_reduction_section
    {σ : B → ManifoldTotalSpace (IndefOrthogonalGroup p q) R} {b : B}
    (hσ : MDifferentiableAt IB (IB.prod IH) σ b)
    (hproj : ∀ᶠ y in 𝓝 b, manifoldProj R (σ y) = y) (w : TangentSpace IB b) :
    (show EB from mfderiv (IB.prod 𝓘GL(p + q)) IB (manifoldProj P) (r.toFun (σ b))
      (mfderiv (IB.prod IH) (IB.prod 𝓘GL(p + q)) r.toFun (σ b) (mfderiv IB (IB.prod IH) σ b w))) =
      (show EB from w) := by
  have hproj_ev : (manifoldProj P ∘ r.toFun ∘ σ) =ᶠ[𝓝 b] id := by
    filter_upwards [hproj] with y hy
    simp only [Function.comp_apply, id_eq, r.proj_eq, hy]
  have hr := r.contMDiff.mdifferentiable (by simp) (σ b)
  have h1 := congrArg (fun f ↦ f w)
    (mfderiv_comp b (mdifferentiableAt_manifoldProj (r.toFun (σ b))) (hr.comp b hσ)).symm
  rw [mfderiv_comp b hr hσ, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply] at h1
  have h2 := congrArg (fun f ↦ f w)
    ((hasMFDerivAt_id (I := IB) (x := b)).congr_of_eventuallyEq hproj_ev).mfderiv
  exact (congrArg (fun t : TangentSpace IB (manifoldProj P (r.toFun (σ b))) ↦
    (show EB from t)) h1).trans h2

omit [LieGroup IH ∞ (IndefOrthogonalGroup p q)] in
/-- **Proposition 5.7**, in Lie algebra form: a connection `A` on the `GL(p + q, ℝ)`-bundle `P`
is a metric connection, that is `∇_w g = 0` for all `w`, if and only if along the
`O(p, q)`-reduction `r : R → P` it takes values in the pseudo-orthogonal Lie algebra
`𝔬(p, q) = {X | Xᵀ η + η X = 0}`. -/
theorem metric_connection_iff_so_valued
    (A : PrincipalConnectionForm (G := GL (Fin (p + q)) ℝ) IB 𝓘GL(p + q) P) :
    (∀ (b : B) (w : TangentSpace IB b),
        covariantDeriv A (metricSectionOfReduction r) b w = 0) ↔
      ∀ (x : ManifoldTotalSpace (IndefOrthogonalGroup p q) R) (v : TangentSpace (IB.prod IH) x),
        isPseudoOrthogonalLieAlg p q
          (A.toFun (r.toFun x) (mfderiv (IB.prod IH) (IB.prod 𝓘GL(p + q)) r.toFun x v)) := by
  constructor
  · intro hcov x v
    rw [← glBilin_repDeriv_eta_eq_zero_iff,
      ← mfderivVal_metricSectionOfReduction_horizontalLift r A x v]
    exact (covariantDeriv_eq_zero_iff_mfderiv_horizontalLift A (metricSectionOfReduction r)
      (r.toFun x) (mdifferentiableAt_sectionFunctionM_metricSectionOfReduction r _) _).mp
      (hcov _ _)
  · intro hso b w
    -- Work at the frame `r (s b)`, where `s` is a local section of `R` near `b`.
    let s := localFrame (IndefOrthogonalGroup p q) R b
    have hproj_b : manifoldProj P (r.toFun (s b)) = b :=
      (r.proj_eq _).trans (manifoldProj_localFrame (FiberBundle.mem_baseSet_trivializationAt _ R b))
    refine covariantDeriv_metricSectionOfReduction_eq_zero_of_frame r A hproj_b w ?_
    -- The vector `w` is the projection of `r_* (s_* w)`.
    have hw : mfderiv (IB.prod 𝓘GL(p + q)) IB (manifoldProj P) (r.toFun (s b))
        (mfderiv (IB.prod IH) (IB.prod 𝓘GL(p + q)) r.toFun (s b) (mfderiv IB (IB.prod IH) s b w)) =
        hproj_b.symm ▸ w :=
      tangent_eq_cast hproj_b _ w (mfderiv_manifoldProj_mfderiv_reduction_section r
        (mdifferentiableAt_localFrame b) (eventually_manifoldProj_localFrame b) w)
    rw [← hw, mfderivVal_metricSectionOfReduction_horizontalLift]
    exact (glBilin_repDeriv_eta_eq_zero_iff _).mpr (hso (s b) _)

/-- **Proposition 5.7**, sufficiency: the extension to `P` (Proposition C.4,
`PrincipalConnectionForm.extendOfReduction`) of any connection on the `O(p, q)`-reduction `R`
is a metric connection, that is `∇_w g = 0` for all `w`. -/
theorem metric_connection_of_extendOfReduction [FiniteDimensional ℝ EB]
    (AR : PrincipalConnectionForm (G := IndefOrthogonalGroup p q) IB IH R)
    (b : B) (w : TangentSpace IB b) :
    covariantDeriv (AR.extendOfReduction r) (metricSectionOfReduction r) b w = 0 := by
  obtain ⟨x₀, rfl⟩ := exists_manifoldProj_eq (G := IndefOrthogonalGroup p q) (Q := R) b
  refine covariantDeriv_metricSectionOfReduction_eq_zero_of_frame r _ (r.proj_eq x₀) w ?_
  -- The horizontal lift for the extended connection is `r_*` of the horizontal lift for `AR`.
  rw [AR.extendOfReduction_horizontalLift r x₀ w]
  exact mfderivVal_metricSectionOfReduction_mfderiv r x₀ _

/-! ### Connections on `P` are determined by their values along the reduction -/

omit [IsManifold IB ∞ B] [ContMDiffFiberBundle ∞ (GL (Fin (p + q)) ℝ) P IB 𝓘GL(p + q)] in
/-- Every tangent vector of `R` over a given base vector: for `x ∈ R` over `b` and `w` in the
model space of `T_b B`, some `v ∈ T_x R` has `π_* (r_* v) = w`. -/
private theorem exists_mfderiv_manifoldProj_mfderiv_reduction_eq (b : B)
    (x : ManifoldTotalSpace (IndefOrthogonalGroup p q) R) (hx : manifoldProj R x = b) (w : EB) :
    ∃ v : TangentSpace (IB.prod IH) x,
      (show EB from mfderiv (IB.prod 𝓘GL(p + q)) IB (manifoldProj P) (r.toFun x)
        (mfderiv (IB.prod IH) (IB.prod 𝓘GL(p + q)) r.toFun x v)) = w := by
  -- A local section `σ` of `R` through `x`.
  obtain ⟨h, rfl⟩ := exists_op_smul_eq (localFrame (IndefOrthogonalGroup p q) R b b) x (hx.trans
    (manifoldProj_localFrame (FiberBundle.mem_baseSet_trivializationAt _ R b)).symm)
  let σ : B → ManifoldTotalSpace (IndefOrthogonalGroup p q) R :=
    fun y ↦ op h • localFrame (IndefOrthogonalGroup p q) R b y
  have hσ : MDifferentiableAt IB (IB.prod IH) σ b :=
    (mdifferentiableAt_op_smul h (localFrame (IndefOrthogonalGroup p q) R b b)).comp b
      (mdifferentiableAt_localFrame b)
  have hσ_proj : ∀ᶠ y in 𝓝 b, manifoldProj R (σ y) = y :=
    (eventually_manifoldProj_localFrame (G := IndefOrthogonalGroup p q) (Q := R) b).mono
      fun y hy ↦ by
      simp only [σ, manifoldProj_op_smul, hy]
  exact ⟨mfderiv IB (IB.prod IH) σ b (show TangentSpace IB b from w),
    mfderiv_manifoldProj_mfderiv_reduction_section r hσ hσ_proj _⟩

omit [IsManifold IB ∞ B] in
/-- Every tangent vector of `P` at a point `r(x)` is the sum of a vector pushed forward from
`R` and a fundamental vector. -/
private theorem exists_eq_mfderiv_add_fundamental
    (x : ManifoldTotalSpace (IndefOrthogonalGroup p q) R)
    (u : TangentSpace (IB.prod 𝓘GL(p + q)) (r.toFun x)) :
    ∃ (v : TangentSpace (IB.prod IH) x) (ξ : GroupLieAlgebra 𝓘GL(p + q) (GL (Fin (p + q)) ℝ)),
      u = mfderiv (IB.prod IH) (IB.prod 𝓘GL(p + q)) r.toFun x v +
        rightFundamentalVectorField (IB.prod 𝓘GL(p + q)) ξ (r.toFun x) := by
  obtain ⟨v, hv⟩ := exists_mfderiv_manifoldProj_mfderiv_reduction_eq r (manifoldProj R x) x rfl
    (show EB from mfderiv (IB.prod 𝓘GL(p + q)) IB (manifoldProj P) (r.toFun x) u)
  -- The difference `u - r_* v` is vertical, hence a fundamental vector.
  have hvert : mfderiv (IB.prod 𝓘GL(p + q)) IB (manifoldProj P) (r.toFun x)
      (u - mfderiv (IB.prod IH) (IB.prod 𝓘GL(p + q)) r.toFun x v) = 0 := by
    rw [map_sub, sub_eq_zero]
    exact hv.symm
  let vVert : LinearMap.ker
      (mfderiv (IB.prod 𝓘GL(p + q)) IB (manifoldProj P) (r.toFun x)).toLinearMap :=
    ⟨u - mfderiv (IB.prod IH) (IB.prod 𝓘GL(p + q)) r.toFun x v, hvert⟩
  refine ⟨v, (verticalLinearEquiv (G := GL (Fin (p + q)) ℝ) (IB := IB) (IG := 𝓘GL(p + q))
    (P := P) (r.toFun x)).symm vVert, ?_⟩
  rw [rightFundamentalVectorField_verticalLinearEquiv_symm (IB := IB) (IG := 𝓘GL(p + q))
    (P := P) (r.toFun x) vVert]
  exact (add_sub_cancel _ _).symm

/-- Uniqueness of the extension along a reduction: two connections `A₁`, `A₂` on `P` that
agree on all tangent vectors pushed forward from `R` are equal. -/
theorem connectionForm_eq_of_comp_reduction
    (A₁ A₂ : PrincipalConnectionForm (G := GL (Fin (p + q)) ℝ) IB 𝓘GL(p + q) P)
    (hcomp : ∀ (x : ManifoldTotalSpace (IndefOrthogonalGroup p q) R)
      (v : TangentSpace (IB.prod IH) x),
      A₁.toFun (r.toFun x) (mfderiv (IB.prod IH) (IB.prod 𝓘GL(p + q)) r.toFun x v) =
      A₂.toFun (r.toFun x) (mfderiv (IB.prod IH) (IB.prod 𝓘GL(p + q)) r.toFun x v)) :
    A₁ = A₂ := by
  ext y u
  -- Every point of `P` is `r(x) · g`; by equivariance it is enough to compare at `r(x)`.
  obtain ⟨x, hx⟩ :=
    exists_manifoldProj_eq (G := IndefOrthogonalGroup p q) (Q := R) (manifoldProj P y)
  obtain ⟨g, rfl⟩ := exists_op_smul_eq (r.toFun x) y ((r.proj_eq x).trans hx).symm
  let u₀ : TangentSpace (IB.prod 𝓘GL(p + q)) (r.toFun x) :=
    mfderiv (IB.prod 𝓘GL(p + q)) (IB.prod 𝓘GL(p + q))
      (fun z : ManifoldTotalSpace (GL (Fin (p + q)) ℝ) P ↦ op g⁻¹ • z) (op g • r.toFun x) u
  have hu : u = mfderiv (IB.prod 𝓘GL(p + q)) (IB.prod 𝓘GL(p + q))
      (fun z : ManifoldTotalSpace (GL (Fin (p + q)) ℝ) P ↦ op g • z) (r.toFun x) u₀ :=
    (mfderiv_op_smul_mfderiv_op_inv_smul g (r.toFun x) u).symm
  -- At `r(x)` the two forms agree on `r_* v` by hypothesis and on fundamental vectors.
  obtain ⟨v, ξ, hu₀⟩ := exists_eq_mfderiv_add_fundamental r x u₀
  have h₀ : A₁.toFun (r.toFun x) u₀ = A₂.toFun (r.toFun x) u₀ := by
    rw [hu₀, map_add, map_add, hcomp x v, A₁.reproduces_fundamental,
      A₂.reproduces_fundamental]
  rw [hu, A₁.equivariant, A₂.equivariant, h₀]

/-! ### Proposition 5.7: metric connections are the extensions of connections on `R` -/

/-- Given a continuous linear identification `eLie : Lie(O(p, q)) ≃L[ℝ] 𝔬(p, q)`, extend
`eLie.symm` to a continuous linear retraction `𝔤𝔩(p + q, ℝ) →L[ℝ] Lie(O(p, q))`. -/
private def pseudoOrthogonalRetract
    (eLie : GroupLieAlgebra IH (IndefOrthogonalGroup p q) ≃L[ℝ]
      pseudoOrthogonalLieAlgSubmodule p q) :
    GroupLieAlgebra 𝓘GL(p + q) (GL (Fin (p + q)) ℝ) →L[ℝ]
      GroupLieAlgebra IH (IndefOrthogonalGroup p q) :=
  let S := pseudoOrthogonalLieAlgSubmodule p q
  let hcompl := Submodule.exists_isCompl S
  let proj : Matrix (Fin (p + q)) (Fin (p + q)) ℝ →ₗ[ℝ] S :=
    S.projectionOnto hcompl.choose hcompl.choose_spec
  let L : Matrix (Fin (p + q)) (Fin (p + q)) ℝ →ₗ[ℝ]
      GroupLieAlgebra IH (IndefOrthogonalGroup p q) := eLie.symm.toLinearMap.comp proj
  { toLinearMap := L
    cont := LinearMap.continuous_of_finiteDimensional L }

section Retract

variable (eLie : GroupLieAlgebra IH (IndefOrthogonalGroup p q) ≃L[ℝ]
    pseudoOrthogonalLieAlgSubmodule p q)

omit [LieGroup IH ∞ (IndefOrthogonalGroup p q)] in
private lemma pseudoOrthogonalRetract_apply_mem
    (X : Matrix (Fin (p + q)) (Fin (p + q)) ℝ) (hX : isPseudoOrthogonalLieAlg p q X) :
    pseudoOrthogonalRetract (IH := IH) eLie X = eLie.symm ⟨X, hX⟩ := by
  let S := pseudoOrthogonalLieAlgSubmodule p q
  have h1 : S.projectionOnto (Submodule.exists_isCompl S).choose
      (Submodule.exists_isCompl S).choose_spec X = ⟨X, hX⟩ :=
    Submodule.projectionOnto_apply_left (Submodule.exists_isCompl S).choose_spec ⟨X, hX⟩
  exact congrArg eLie.symm h1

variable (heLie : ∀ ξ : GroupLieAlgebra IH (IndefOrthogonalGroup p q),
    (eLie ξ).val = (IndefOrthogonalGroup p q).subtype.groupLieAlgebraMap IH 𝓘GL(p + q) ξ)
include heLie

omit [LieGroup IH ∞ (IndefOrthogonalGroup p q)] in
/-- The retraction is a right inverse of `ι_*` on `𝔬(p, q)`. -/
private lemma groupLieAlgebraMap_pseudoOrthogonalRetract
    (X : Matrix (Fin (p + q)) (Fin (p + q)) ℝ) (hX : isPseudoOrthogonalLieAlg p q X) :
    (IndefOrthogonalGroup p q).subtype.groupLieAlgebraMap IH 𝓘GL(p + q)
      (pseudoOrthogonalRetract eLie X) = X := by
  rw [pseudoOrthogonalRetract_apply_mem eLie X hX, ← heLie, eLie.apply_symm_apply]

omit [LieGroup IH ∞ (IndefOrthogonalGroup p q)] in
/-- The retraction is a left inverse of `ι_*`. -/
private lemma pseudoOrthogonalRetract_groupLieAlgebraMap
    (ξ : GroupLieAlgebra IH (IndefOrthogonalGroup p q)) :
    pseudoOrthogonalRetract eLie
      ((IndefOrthogonalGroup p q).subtype.groupLieAlgebraMap IH 𝓘GL(p + q) ξ) = ξ := by
  have hmem : isPseudoOrthogonalLieAlg p q
      ((IndefOrthogonalGroup p q).subtype.groupLieAlgebraMap IH 𝓘GL(p + q) ξ) := by
    rw [← heLie ξ]; exact (eLie ξ).property
  rw [pseudoOrthogonalRetract_apply_mem eLie _ hmem,
    show (⟨_, hmem⟩ : pseudoOrthogonalLieAlgSubmodule p q) = eLie ξ from
      Subtype.ext (heLie ξ).symm, eLie.symm_apply_apply]

end Retract

omit [ContMDiffFiberBundle ∞ (IndefOrthogonalGroup p q) R IB IH] in
/-- Equivariance of a connection form on `P`, read along the reduction: for `h ∈ O(p, q)`,
`A (r_* (R_h)_* v) = Ad(h⁻¹) (A (r_* v))`. -/
private lemma connectionForm_mfderiv_reduction_op_smul
    (A : PrincipalConnectionForm (G := GL (Fin (p + q)) ℝ) IB 𝓘GL(p + q) P)
    (x : ManifoldTotalSpace (IndefOrthogonalGroup p q) R) (h : IndefOrthogonalGroup p q)
    (v : TangentSpace (IB.prod IH) x) :
    A.toFun (r.toFun (op h • x))
        (mfderiv (IB.prod IH) (IB.prod 𝓘GL(p + q)) r.toFun (op h • x)
          (mfderiv (IB.prod IH) (IB.prod IH) (fun y ↦ op h • y) x v)) =
      adjointContinuousLinearMap (I := 𝓘GL(p + q)) h.val⁻¹
        (A.toFun (r.toFun x) (mfderiv (IB.prod IH) (IB.prod 𝓘GL(p + q)) r.toFun x v)) := by
  -- Differentiate the equivariance `r (x · h) = r x · h` of the reduction.
  have hL := mfderiv_comp x (r.contMDiff.mdifferentiable (by simp) (op h • x))
    (mdifferentiableAt_op_smul h x)
  have hR := mfderiv_comp (I := IB.prod IH) (I' := IB.prod 𝓘GL(p + q))
    (I'' := IB.prod 𝓘GL(p + q))
    (g := fun y : ManifoldTotalSpace (GL (Fin (p + q)) ℝ) P ↦ op h.val • y) (f := r.toFun) x
    (mdifferentiableAt_op_smul h.val (r.toFun x)) (r.contMDiff.mdifferentiable (by simp) x)
  have hfun : r.toFun ∘ (fun y ↦ op h • y) = (fun y ↦ op h.val • y) ∘ r.toFun :=
    funext fun y ↦ r.equivariant y h
  rw [hfun] at hL
  have h1 := congrArg (fun f ↦ f v) (hL.symm.trans hR)
  -- Transport along `r (x · h) = r x · h` and apply the equivariance of `A`.
  have hgen : ∀ (y : ManifoldTotalSpace (GL (Fin (p + q)) ℝ) P) (_ : y = op h.val • r.toFun x)
      (u : TangentSpace (IB.prod 𝓘GL(p + q)) y)
      (_ : HEq u (mfderiv (IB.prod 𝓘GL(p + q)) (IB.prod 𝓘GL(p + q)) (fun y ↦ op h.val • y)
        (r.toFun x) (mfderiv (IB.prod IH) (IB.prod 𝓘GL(p + q)) r.toFun x v))),
      A.toFun y u = adjointContinuousLinearMap (I := 𝓘GL(p + q)) h.val⁻¹
        (A.toFun (r.toFun x) (mfderiv (IB.prod IH) (IB.prod 𝓘GL(p + q)) r.toFun x v)) := by
    rintro _ rfl _ hu
    rw [eq_of_heq hu]
    exact A.equivariant (r.toFun x) h.val _
  exact hgen (r.toFun (op h • x)) (r.equivariant x h) _ (heq_of_eq h1)

/-- An `𝔬(p, q)`-valued connection on `P` restricts to a connection on the reduction `R`:
`AR_x(v) = ι_*⁻¹ (A_{r(x)}(r_* v))`. -/
private def reducedConnection
    (eLie : GroupLieAlgebra IH (IndefOrthogonalGroup p q) ≃L[ℝ]
      pseudoOrthogonalLieAlgSubmodule p q)
    (heLie : ∀ ξ : GroupLieAlgebra IH (IndefOrthogonalGroup p q),
      (eLie ξ).val = (IndefOrthogonalGroup p q).subtype.groupLieAlgebraMap IH 𝓘GL(p + q) ξ)
    (A : PrincipalConnectionForm (G := GL (Fin (p + q)) ℝ) IB 𝓘GL(p + q) P)
    (hso : ∀ (x : ManifoldTotalSpace (IndefOrthogonalGroup p q) R)
      (v : TangentSpace (IB.prod IH) x), isPseudoOrthogonalLieAlg p q
        (A.toFun (r.toFun x) (mfderiv (IB.prod IH) (IB.prod 𝓘GL(p + q)) r.toFun x v))) :
    PrincipalConnectionForm (G := IndefOrthogonalGroup p q) IB IH R where
  toFun x := (pseudoOrthogonalRetract eLie).comp ((A.toFun (r.toFun x)).comp
    (mfderiv (IB.prod IH) (IB.prod 𝓘GL(p + q)) r.toFun x))
  contMDiff_toFun :=
    (show Matrix (Fin (p + q)) (Fin (p + q)) ℝ →L[ℝ] EH from
      pseudoOrthogonalRetract eLie).contMDiff.comp
      (A.contMDiff_toFun.comp (r.contMDiff.contMDiff_tangentMap (by simp)))
  reproduces_fundamental x ξ := by
    simp only [ContinuousLinearMap.comp_apply]
    rw [r.mfderiv_fundamental x ξ, A.reproduces_fundamental]
    exact pseudoOrthogonalRetract_groupLieAlgebraMap eLie heLie ξ
  equivariant x h v := by
    simp only [ContinuousLinearMap.comp_apply]
    rw [connectionForm_mfderiv_reduction_op_smul r A x h v]
    -- `ι_*` intertwines the adjoint actions of `h⁻¹` on `Lie(O(p, q))` and on `𝔤𝔩(p + q, ℝ)`.
    have hAd := (IndefOrthogonalGroup p q).subtype.groupLieAlgebraMap_adjointContinuousLinearMap
      (J := IH) (I := 𝓘GL(p + q)) h⁻¹ (pseudoOrthogonalRetract eLie
        (A.toFun (r.toFun x) (mfderiv (IB.prod IH) (IB.prod 𝓘GL(p + q)) r.toFun x v)))
    simp only [Subgroup.coe_subtype, Subgroup.coe_inv] at hAd
    rw [groupLieAlgebraMap_pseudoOrthogonalRetract eLie heLie _ (hso x v)] at hAd
    rw [← hAd, pseudoOrthogonalRetract_groupLieAlgebraMap eLie heLie]

/-- **Proposition 5.7**: let `r : R → P` be a smooth `O(p, q)`-reduction, and suppose the Lie
algebra inclusion `ι_* : Lie(O(p, q)) → 𝔤𝔩(p + q, ℝ)` identifies `Lie(O(p, q))` with
`𝔬(p, q) = {X | Xᵀ η + η X = 0}`. Then a connection `A` on `P` is a metric connection, that is
`∇_w g = 0` for all `w`, if and only if it is the extension `AR.extendOfReduction r`
(Proposition C.4) of a connection `AR` on `R`. -/
theorem metric_connection_iff_exists_reductionConnection [FiniteDimensional ℝ EB]
    (eLie : GroupLieAlgebra IH (IndefOrthogonalGroup p q) ≃L[ℝ]
      pseudoOrthogonalLieAlgSubmodule p q)
    (heLie : ∀ ξ : GroupLieAlgebra IH (IndefOrthogonalGroup p q),
      (eLie ξ).val = (IndefOrthogonalGroup p q).subtype.groupLieAlgebraMap IH 𝓘GL(p + q) ξ)
    (A : PrincipalConnectionForm (G := GL (Fin (p + q)) ℝ) IB 𝓘GL(p + q) P) :
    (∀ (b : B) (w : TangentSpace IB b),
        covariantDeriv A (metricSectionOfReduction r) b w = 0) ↔
      ∃ AR : PrincipalConnectionForm (G := IndefOrthogonalGroup p q) IB IH R,
        A = AR.extendOfReduction r := by
  constructor
  · intro hcov
    have hso := (metric_connection_iff_so_valued r A).mp hcov
    refine ⟨reducedConnection r eLie heLie A hso,
      connectionForm_eq_of_comp_reduction r A _ fun x v ↦ ?_⟩
    rw [(reducedConnection r eLie heLie A hso).extendOfReduction_comp_mfderiv r x v]
    exact (groupLieAlgebraMap_pseudoOrthogonalRetract eLie heLie _ (hso x v)).symm
  · rintro ⟨AR, rfl⟩ b w
    exact metric_connection_of_extendOfReduction r AR b w

end ReductionMetricConnection

/-! ### Witnesses on flat space for the Corollary to Proposition 5.8 and Proposition 5.7 -/

section ConcreteWitnesses

/-- The trivial `O(p, q)`-bundle over `ℝ^{p + q}`. -/
local notation "TrivO(" p ", " q ")" =>
  Bundle.Trivial (Fin (p + q) → ℝ) (IndefOrthogonalGroup p q)

/-- The trivial `GL(p + q, ℝ)`-bundle over `ℝ^{p + q}`. -/
local notation "TrivGL(" p ", " q ")" =>
  Bundle.Trivial (Fin (p + q) → ℝ) (GL (Fin (p + q)) ℝ)

/-- The map of total spaces underlying `flatOrthogonalReduction`, which is `(b, h) ↦ (b, h)` in
the product coordinates of the two trivial bundles. -/
private def flatReductionMap (p q : ℕ) (x : ManifoldTotalSpace (IndefOrthogonalGroup p q)
    TrivO(p, q)) : ManifoldTotalSpace (GL (Fin (p + q)) ℝ) TrivGL(p, q) :=
  let eR := ManifoldTotalSpace.diffeomorphProd (∞ : ℕ∞ω) (Fin (p + q) → ℝ)
    (IndefOrthogonalGroup p q) 𝓘(ℝ, Fin (p + q) → ℝ) 𝓘(ℝ, indefOrthogonalLieModel p q)
  (ManifoldTotalSpace.diffeomorphProd (∞ : ℕ∞ω) (Fin (p + q) → ℝ) (GL (Fin (p + q)) ℝ)
    𝓘(ℝ, Fin (p + q) → ℝ) 𝓘GL(p + q)).symm ((eR x).fst, ((eR x).snd : GL (Fin (p + q)) ℝ))

private theorem flatReductionMap_homeomorph (p q : ℕ) (b : Fin (p + q) → ℝ)
    (h : IndefOrthogonalGroup p q) :
    flatReductionMap p q
        (ManifoldTotalSpace.homeomorph (IndefOrthogonalGroup p q) TrivO(p, q) ⟨b, h⟩) =
      ManifoldTotalSpace.homeomorph (GL (Fin (p + q)) ℝ) TrivGL(p, q) ⟨b, h.val⟩ := by
  simp only [flatReductionMap, ManifoldTotalSpace.diffeomorphProd_homeomorph]
  exact (Diffeomorph.toEquiv _).symm_apply_eq.mpr
    (ManifoldTotalSpace.diffeomorphProd_homeomorph _ _ _
      (⟨b, h.val⟩ : TotalSpace (GL (Fin (p + q)) ℝ) TrivGL(p, q))).symm

/-- The standard `O(p, q)`-reduction of the trivial `GL(p + q, ℝ)`-bundle over `ℝ^{p + q}`,
given by the inclusion `O(p, q) ⊆ GL(p + q, ℝ)` on fibres, with the embedded Lie group structure
on `O(p, q)` from `MatrixLieGroups`. -/
def flatOrthogonalReduction (p q : ℕ) :
    SmoothPrincipalReduction 𝓘(ℝ, Fin (p + q) → ℝ) 𝓘(ℝ, indefOrthogonalLieModel p q)
      𝓘(ℝ, Matrix (Fin (p + q)) (Fin (p + q)) ℝ)
      (IndefOrthogonalGroup p q).subtype
      (Bundle.Trivial (Fin (p + q) → ℝ) (IndefOrthogonalGroup p q))
      (Bundle.Trivial (Fin (p + q) → ℝ) (GL (Fin (p + q)) ℝ)) where
  toFun := flatReductionMap p q
  contMDiff :=
    let eR := ManifoldTotalSpace.diffeomorphProd (∞ : ℕ∞ω) (Fin (p + q) → ℝ)
      (IndefOrthogonalGroup p q) 𝓘(ℝ, Fin (p + q) → ℝ) 𝓘(ℝ, indefOrthogonalLieModel p q)
    (ManifoldTotalSpace.diffeomorphProd (∞ : ℕ∞ω) (Fin (p + q) → ℝ) (GL (Fin (p + q)) ℝ)
      𝓘(ℝ, Fin (p + q) → ℝ) 𝓘GL(p + q)).symm.contMDiff.comp
      ((contMDiff_fst.comp eR.contMDiff).prodMk
        ((indefOrthogonalEmbeddedData p q).contMDiff_subtypeVal.comp
          (contMDiff_snd.comp eR.contMDiff)))
  hom_contMDiff := (indefOrthogonalEmbeddedData p q).contMDiff_subtypeVal
  proj_eq x := by
    obtain ⟨⟨b, h⟩, rfl⟩ :=
      (ManifoldTotalSpace.homeomorph (IndefOrthogonalGroup p q) TrivO(p, q)).surjective x
    simp only [flatReductionMap_homeomorph, manifoldProj, Homeomorph.symm_apply_apply]
  equivariant x k := by
    obtain ⟨⟨b, h⟩, rfl⟩ :=
      (ManifoldTotalSpace.homeomorph (IndefOrthogonalGroup p q) TrivO(p, q)).surjective x
    calc flatReductionMap p q
          (op k • ManifoldTotalSpace.homeomorph (IndefOrthogonalGroup p q) TrivO(p, q) ⟨b, h⟩)
        = flatReductionMap p q
          (ManifoldTotalSpace.homeomorph (IndefOrthogonalGroup p q) TrivO(p, q) ⟨b, op k • h⟩) :=
        congrArg _ (ManifoldTotalSpace.smul_homeomorph (op k)
          (⟨b, h⟩ : TotalSpace (IndefOrthogonalGroup p q) TrivO(p, q)))
      _ = op k.val • ManifoldTotalSpace.homeomorph (GL (Fin (p + q)) ℝ) TrivGL(p, q) ⟨b, h.val⟩ :=
        (flatReductionMap_homeomorph p q b (op k • h)).trans
          (ManifoldTotalSpace.smul_homeomorph (op k.val)
            (⟨b, h.val⟩ : TotalSpace (GL (Fin (p + q)) ℝ) TrivGL(p, q))).symm
      _ = _ := by rw [flatReductionMap_homeomorph]; rfl

/-- Witness for the Corollary to Proposition 5.8: the hypotheses are satisfied by the trivial
`O(p, q)`- and `SO(p, q)`-bundles over `ℝ^{p + q}`, where the flat connection satisfies
`∇_w g = 0`. -/
theorem flat_metricTensor_covariantDeriv_witness (p q : ℕ)
    (b w : Fin (p + q) → ℝ) :
    covariantDeriv
        (trivialBundleFlatConnection 𝓘(ℝ, Fin (p + q) → ℝ)
          𝓘(ℝ, indefOrthogonalLieModel p q) (B := Fin (p + q) → ℝ)
          (G := IndefOrthogonalGroup p q))
        (invariantAssociatedSection (P := Bundle.Trivial (Fin (p + q) → ℝ)
          (IndefOrthogonalGroup p q)) (BilinFormSpace.eta p q)
          (indefOrthogonal_eta_invariant (p := p) (q := q))) b w = 0 ∧
    covariantDeriv
        (trivialBundleFlatConnection 𝓘(ℝ, Fin (p + q) → ℝ)
          𝓘(ℝ, indefSpecialOrthogonalLieModel p q) (B := Fin (p + q) → ℝ)
          (G := IndefSpecialOrthogonalGroup p q))
        (invariantAssociatedSection (P := Bundle.Trivial (Fin (p + q) → ℝ)
          (IndefSpecialOrthogonalGroup p q)) (BilinFormSpace.eta p q)
          (indefSpecialOrthogonal_eta_invariant (p := p) (q := q))) b w = 0 :=
  ⟨covariantDeriv_metricTensor_eq_zero _ b w,
    covariantDeriv_orientedMetricTensor_eq_zero _ b w⟩

/-- Witness for Proposition 5.7 on flat Minkowski space `ℝ⁴`: the hypotheses of
`metric_connection_iff_exists_reductionConnection` are satisfied by the embedded Lie group
`O(1, 3)` with its Lie algebra isomorphism `indefOrthogonalGroupLieAlgebraEquiv 1 3`, and both
sides of the equivalence hold for the extension of the flat connection. -/
theorem flat_minkowski_metricConnection_witness :
    let r := flatOrthogonalReduction 1 3
    let AR := trivialBundleFlatConnection 𝓘(ℝ, Fin 4 → ℝ) 𝓘(ℝ, indefOrthogonalLieModel 1 3)
      (B := Fin 4 → ℝ) (G := IndefOrthogonalGroup 1 3)
    let A := AR.extendOfReduction r
    (∀ (b w : Fin 4 → ℝ), covariantDeriv A (metricSectionOfReduction r) b w = 0) ∧
    (∃ AR' : PrincipalConnectionForm (G := IndefOrthogonalGroup 1 3)
      𝓘(ℝ, Fin 4 → ℝ) 𝓘(ℝ, indefOrthogonalLieModel 1 3)
      (Bundle.Trivial (Fin 4 → ℝ) (IndefOrthogonalGroup 1 3)),
      A = AR'.extendOfReduction r) := by
  intro r AR A
  have hiff := metric_connection_iff_exists_reductionConnection r
    (indefOrthogonalGroupLieAlgebraEquiv 1 3)
    (coe_indefOrthogonalGroupLieAlgebraEquiv_eq_groupLieAlgebraMap 1 3) A
  have hcov : ∀ (b w : Fin 4 → ℝ), covariantDeriv A (metricSectionOfReduction r) b w = 0 :=
    hiff.mpr ⟨AR, rfl⟩
  exact ⟨hcov, hiff.mp hcov⟩

end ConcreteWitnesses

end Papers.arxiv_math_ph_0106007
