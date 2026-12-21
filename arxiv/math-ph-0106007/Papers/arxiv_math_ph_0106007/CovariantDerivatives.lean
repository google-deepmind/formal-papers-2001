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

public import Papers.arxiv_math_ph_0106007.PrincipalConnections
public import TauCeti.Geometry.Manifold.FiberBundle.Associated.Section
public import TauCeti.Topology.FiberBundle.Associated.Section
public import TauCeti.Topology.VectorBundle.Associated.Basic

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Geometry.Lie.InvariantVectorField.Basic

/-!
# Covariant derivatives on associated vector bundles (Subsection 5.3, Proposition 5.8)

Let `ω` be a connection form on a principal `G`-bundle `π : P → B`, with horizontal lifting map
`σ`, and let `V` be a representation of `G`. Subsection 5.3 of `arXiv:math-ph/0106007v2` defines
the covariant derivative `x^a ∇_a y^b` of a section `y` of the associated vector bundle
`P ×_G V` by comparing `y` with its parallel transport along the integral curve of `x`, and
evaluates it in a local trivialization (Eq. (5.10)).

This module works with the equivalent formulation through frame functions. A section `s` of
`P ×_G V` corresponds to the `G`-equivariant function `f_s : P → V` with `s(π x) = [x, f_s(x)]`
(`sectionFunctionM`), and the covariant derivative is `∇_w s = [x, d(f_s)_x(σ_x w)]` for any
frame `x` over the base point of `w` (`covariantDeriv`). The description by parallel transport
is recovered in `deriv_sectionFunctionM_along_horizontalCurve`: along a horizontal curve `α` in
`P`, the derivative of `f_s ∘ α` represents `∇ s` along `π ∘ α`.

## Main declarations

* `sectionFunctionM`, `covariantDeriv`: the frame function of a section, and the covariant
  derivative on `P ×_G V` determined by a connection form.
* `covariantDeriv_eq_mk`: the covariant derivative may be computed in any frame.
* `covariantDeriv_localSection`: Eq. (5.10), the covariant derivative in a local section `σ` of
  `P` is `d(f_s ∘ σ) + ρ_*(σ^* ω) (f_s ∘ σ)`, where `ρ_*` (`repDeriv`) is the infinitesimal
  representation.
* `parallelTransport_const_of_covariantDeriv_eq_zero`: a covariantly constant section has
  constant frame function along horizontal curves.
* `invariantAssociatedSection`: the invariant vector field `b ↦ [p, v₀]` defined by a
  `G`-invariant vector `v₀ ∈ V` (Subsection 5.4).
* `covariantDeriv_invariantAssociatedSection`: **Proposition 5.8**, invariant vector fields are
  covariantly constant, for every connection on `P`.
* `invariantAssociatedSection_parallelTransport`: the statement proved in the thesis's proof of
  Proposition 5.8, that parallel transport carries an invariant vector field to itself.
-/

public section

noncomputable section

open Bundle Function Manifold MulOpposite Set Topology
open TauCeti TauCeti.AssociatedBundle TauCeti.Lie TauCeti.PrincipalBundle
open scoped ContDiff Manifold

namespace Papers.arxiv_math_ph_0106007

/-! ### Derivatives of vector-valued functions -/

section MFDerivVal

variable {M : Type*} [TopologicalSpace M]
  {EM HM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  [TopologicalSpace HM] (IM : ModelWithCorners ℝ EM HM) [ChartedSpace HM M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The manifold derivative of a function `f : M → V` into a normed space, with values taken
directly in `V` rather than in the type synonym `TangentSpace 𝓘(ℝ, V) (f x)`. This keeps
instance search on the values in `V`. -/
def mfderivVal (f : M → V) (x : M) (u : TangentSpace IM x) : V :=
  mfderiv IM 𝓘(ℝ, V) f x u

/-- Unfolding lemma for `mfderivVal`. -/
theorem mfderivVal_eq (f : M → V) (x : M) (u : TangentSpace IM x) :
    mfderivVal IM f x u = mfderiv IM 𝓘(ℝ, V) f x u := by
  rfl

/-- `mfderivVal` of a constant function is `0`. -/
theorem mfderivVal_const (c : V) (x : M) (u : TangentSpace IM x) :
    mfderivVal IM (fun _ : M ↦ c) x u = 0 := by
  simp only [mfderivVal, mfderiv_const]; rfl

/-- `mfderivVal` is linear in the tangent vector `u` (subtraction form). -/
theorem mfderivVal_sub (f : M → V) (x : M) (u₁ u₂ : TangentSpace IM x) :
    mfderivVal IM f x (u₁ - u₂) = mfderivVal IM f x u₁ - mfderivVal IM f x u₂ :=
  map_sub (mfderiv IM 𝓘(ℝ, V) f x) u₁ u₂

/-- `mfderivVal` is linear in the tangent vector `u` (negation form). -/
theorem mfderivVal_neg (f : M → V) (x : M) (u : TangentSpace IM x) :
    mfderivVal IM f x (-u) = -mfderivVal IM f x u :=
  map_neg (mfderiv IM 𝓘(ℝ, V) f x) u

end MFDerivVal

section GeneralCovariantDeriv

variable {B G V : Type*}
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup IG ∞ G]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]
  [ContMDiffFiberBundle ∞ G P IB IG]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [DistribMulAction G V] [SMulCommClass G ℝ V] [ContinuousSMul G V]

/-! ### Calculus on the total space of `P` -/

omit [IsManifold IB ∞ B] [ContMDiffFiberBundle ∞ G P IB IG] in
/-- Right translation `R_g : P → P` is differentiable at every point. -/
private lemma mdifferentiableAt_rightTranslation (g : G) (x : ManifoldTotalSpace G P) :
    MDifferentiableAt (IB.prod IG) (IB.prod IG)
      (fun y : ManifoldTotalSpace G P ↦ op g • y) x :=
  ((TauCeti.PrincipalBundle.contMDiff_op_smul (n := ∞) (IB := IB) (IG := IG) (P := P)).comp
    (contMDiff_id.prodMk contMDiff_const)).mdifferentiable (by simp) x

omit [IsManifold IB ∞ B] [Group G] [LieGroup IG ∞ G] [∀ b, MulAction Gᵐᵒᵖ (P b)]
  [PrincipalBundle G P] [ContMDiffFiberBundle ∞ G P IB IG] in
/-- The bundle projection `π : P → B` is differentiable at every point. -/
private lemma mdifferentiableAt_totalSpaceProj (x : ManifoldTotalSpace G P) :
    MDifferentiableAt (IB.prod IG) IB (manifoldProj P) x :=
  (TauCeti.ManifoldTotalSpace.contMDiff_proj (n := ∞) (F := G) (E := P) (IB := IB)
    (IF := IG)).mdifferentiable (by simp) x

/-- Two points of the same fibre of `P` differ by the action of an element of `G`. -/
private lemma exists_op_smul_eq_of_proj_eq (x z : ManifoldTotalSpace G P)
    (hz : manifoldProj P z = manifoldProj P x) : ∃ g : G, z = op g • x := by
  have haux : ∀ (t t' : TotalSpace G P), t'.proj = t.proj → ∃ g : G, t' = op g • t := by
    rintro ⟨b, p⟩ ⟨b', p'⟩ h
    obtain rfl : b' = b := h
    exact ⟨division G p p', TotalSpace.ext rfl (heq_of_eq (smul_division p p').symm)⟩
  obtain ⟨g, hg⟩ := haux ((ManifoldTotalSpace.homeomorph G P).symm x)
    ((ManifoldTotalSpace.homeomorph G P).symm z) hz
  refine ⟨g, (ManifoldTotalSpace.homeomorph G P).symm.injective ?_⟩
  rw [ManifoldTotalSpace.homeomorph_symm_smul]
  exact hg

omit [IsManifold IB ∞ B] [Group G] [LieGroup IG ∞ G] [∀ b, MulAction Gᵐᵒᵖ (P b)]
  [PrincipalBundle G P] [ContMDiffFiberBundle ∞ G P IB IG] in
/-- A local section `σ` of `P` satisfies `π_* ∘ σ_* = id`. -/
private lemma mfderiv_proj_mfderiv_localSection (σ : B → ManifoldTotalSpace G P) {b : B}
    (hσ_proj : ∀ᶠ y in 𝓝 b, manifoldProj P (σ y) = y)
    (hσ_diff : MDifferentiableAt IB (IB.prod IG) σ b) (w : TangentSpace IB b) :
    mfderiv (IB.prod IG) IB (manifoldProj P) (σ b) (mfderiv IB (IB.prod IG) σ b w) =
      hσ_proj.self_of_nhds.symm ▸ w := by
  have h1 := congrArg (fun f ↦ f w) (mfderiv_comp b
    (mdifferentiableAt_totalSpaceProj (IB := IB) (IG := IG) (σ b)) hσ_diff).symm
  rw [ContinuousLinearMap.comp_apply] at h1
  rw [h1]
  -- `π ∘ σ` agrees with the identity near `b`.
  have haux : ∀ (f : B → B) (hf : f =ᶠ[𝓝 b] id) (hb : f b = b),
      mfderiv IB IB f b w = hb.symm ▸ w := by
    intro f hf hb
    have h2 := congrArg (fun g ↦ g w)
      ((hasMFDerivAt_id (I := IB) (x := b)).congr_of_eventuallyEq hf).mfderiv
    have hco : ∀ (b' : B) (h : b' = b) (u : TangentSpace IB b'),
        (show EB from u) = (show EB from w) → u = h.symm ▸ w := by
      rintro _ rfl _ hu; exact hu
    exact hco (f b) hb (mfderiv IB IB f b w) h2
  exact haux (manifoldProj P ∘ σ) hσ_proj hσ_proj.self_of_nhds

omit [DistribMulAction G V] [SMulCommClass G ℝ V] [ContinuousSMul G V] in
/-- The derivative of inversion at the identity of `G` is `-id`: this is the form in which it
enters the derivative of `g ↦ φ(g⁻¹)` at `1`. -/
private lemma mfderivVal_mfderiv_inv_one (φ : G → V) (ξ : GroupLieAlgebra IG G) :
    mfderivVal IG φ (1 : G)⁻¹ (mfderiv IG IG (fun g : G ↦ g⁻¹) 1 ξ) =
      mfderivVal IG φ 1 (-ξ) := by
  have : LieGroup IG 1 G := LieGroup.of_le (WithTop.coe_le_coe.mpr le_top)
  have h1 := GroupLieAlgebra.mfderiv_inv_one_apply (I := IG) (G := G) ξ
  -- Transport along `1⁻¹ = 1`.
  have haux : ∀ (g : G) (hg : g = 1) (η : TangentSpace IG g),
      HEq η (-ξ : TangentSpace IG (1 : G)) → mfderivVal IG φ g η = mfderivVal IG φ 1 (-ξ) := by
    rintro _ rfl _ he; rw [eq_of_heq he]
  exact haux _ inv_one _ (by rw [inv_one] at h1 ⊢; exact heq_of_eq h1)

/-! ### The frame function of a section -/

/-- The frame function `f_s : P → V` of a section `s` of the associated bundle `P ×_G V`,
characterized by `s(π x) = [x, f_s(x)]`. It is `G`-equivariant: `f_s(x · g) = g⁻¹ • f_s(x)`. -/
def sectionFunctionM (s : ∀ b, AssociatedBundle G P V b) (x : ManifoldTotalSpace G P) : V :=
  AssociatedBundle.sectionFunction s ((ManifoldTotalSpace.homeomorph G P).symm x)

omit [IsManifold IB ∞ B] [LieGroup IG ∞ G] [ContMDiffFiberBundle ∞ G P IB IG]
  [NormedSpace ℝ V] [SMulCommClass G ℝ V] in
/-- Characterization of `sectionFunctionM s x`: `f_s(x) = v` iff `[x, v] = s(π x)`. -/
theorem sectionFunctionM_eq_iff (s : ∀ b, AssociatedBundle G P V b)
    (x : ManifoldTotalSpace G P) (v : V) :
    sectionFunctionM s x = v ↔
      AssociatedBundle.mk G ((ManifoldTotalSpace.homeomorph G P).symm x).snd v =
        s (manifoldProj P x) :=
  AssociatedBundle.sectionFunction_eq_iff s ((ManifoldTotalSpace.homeomorph G P).symm x).snd v

omit [IsManifold IB ∞ B] [LieGroup IG ∞ G] [ContMDiffFiberBundle ∞ G P IB IG]
  [NormedSpace ℝ V] [SMulCommClass G ℝ V] in
/-- Equivariance of `sectionFunctionM`: `f_s(x · g) = g⁻¹ • f_s(x)`. -/
theorem sectionFunctionM_op_smul (s : ∀ b, AssociatedBundle G P V b)
    (x : ManifoldTotalSpace G P) (g : G) :
    sectionFunctionM s (op g • x) = g⁻¹ • sectionFunctionM s x := by
  simp only [sectionFunctionM, ManifoldTotalSpace.homeomorph_symm_smul]
  exact AssociatedBundle.sectionFunction_smul s
    ((ManifoldTotalSpace.homeomorph G P).symm x).snd g

omit [IsManifold IB ∞ B] [LieGroup IG ∞ G] [ContMDiffFiberBundle ∞ G P IB IG]
  [NormedSpace ℝ V] [SMulCommClass G ℝ V] in
/-- A section is recovered from its frame function in any frame: `[x, f_s(x)] = s(π x)`. -/
theorem mk_sectionFunctionM (s : ∀ b, AssociatedBundle G P V b) (x : ManifoldTotalSpace G P) :
    AssociatedBundle.mk G ((ManifoldTotalSpace.homeomorph G P).symm x).snd (sectionFunctionM s x) =
      s (manifoldProj P x) :=
  AssociatedBundle.mk_sectionFunction s ((ManifoldTotalSpace.homeomorph G P).symm x).snd

omit [IsManifold IB ∞ B] [ContMDiffFiberBundle ∞ G P IB IG] [SMulCommClass G ℝ V] in
/-- The frame function of a `C^∞` section of the associated bundle is `C^∞`. -/
theorem sectionFunctionM_contMDiff [ContMDiffSMul IG 𝓘(ℝ, V) ∞ G V]
    (s : ∀ b, AssociatedBundle G P V b)
    (hs : ContMDiff IB (IB.prod 𝓘(ℝ, V)) ∞ fun b ↦
      ManifoldTotalSpace.homeomorph V (AssociatedBundle G P V) ⟨b, s b⟩) :
    ContMDiff (IB.prod IG) 𝓘(ℝ, V) ∞ (sectionFunctionM s) :=
  AssociatedBundle.contMDiff_sectionFunction s hs

/-- The continuous `ℝ`-linear map `v ↦ g • v`, for a fixed element `g : G`. -/
private def smulCLM (g : G) : V →L[ℝ] V where
  toFun v := g • v
  map_add' := smul_add g
  map_smul' r v := smul_comm g r v
  cont := continuous_const_smul g

omit [IsManifold IB ∞ B] [ContMDiffFiberBundle ∞ G P IB IG] in
/-- The derivative of the equivariance of the frame function:
`d(f_s)_{x · g}((R_g)_* u) = g⁻¹ • d(f_s)_x u`. -/
theorem mfderiv_sectionFunctionM_op_smul (s : ∀ b, AssociatedBundle G P V b)
    (x : ManifoldTotalSpace G P) (g : G)
    (hs : MDifferentiableAt (IB.prod IG) 𝓘(ℝ, V) (sectionFunctionM s) x)
    (hs_g : MDifferentiableAt (IB.prod IG) 𝓘(ℝ, V) (sectionFunctionM s) (op g • x))
    (u : TangentSpace (IB.prod IG) x) :
    mfderivVal (IB.prod IG) (sectionFunctionM s) (op g • x)
        (mfderiv (IB.prod IG) (IB.prod IG) (fun y : ManifoldTotalSpace G P ↦ op g • y) x u) =
      g⁻¹ • mfderivVal (IB.prod IG) (sectionFunctionM s) x u := by
  -- Differentiate `f_s ∘ R_g = (g⁻¹ • ·) ∘ f_s` at `x` in two ways.
  have hfun : sectionFunctionM s ∘ (fun y : ManifoldTotalSpace G P ↦ op g • y) =
      (smulCLM (V := V) g⁻¹) ∘ sectionFunctionM s := by
    funext y
    exact sectionFunctionM_op_smul s y g
  have hL := hs_g.hasMFDerivAt.comp x
    (mdifferentiableAt_rightTranslation (IB := IB) (IG := IG) (P := P) g x).hasMFDerivAt
  have hR := (smulCLM (V := V) g⁻¹).hasMFDerivAt.comp x hs.hasMFDerivAt
  rw [hfun] at hL
  exact congrArg (fun f ↦ f u) (hL.mfderiv.symm.trans hR.mfderiv)

/-- The horizontal derivative of the frame function is equivariant:
`d(f_s)_{x · g}(σ_{x · g} w) = g⁻¹ • d(f_s)_x(σ_x w)`. This combines the equivariance of `f_s`
with the elevator property of the horizontal lifting map (Lemma C.3). -/
theorem mfderiv_sectionFunctionM_horizontalLift_op_smul
    (A : PrincipalConnectionForm (G := G) IB IG P) (s : ∀ b, AssociatedBundle G P V b)
    (x : ManifoldTotalSpace G P) (g : G)
    (hs : MDifferentiableAt (IB.prod IG) 𝓘(ℝ, V) (sectionFunctionM s) x)
    (hs_g : MDifferentiableAt (IB.prod IG) 𝓘(ℝ, V) (sectionFunctionM s) (op g • x))
    (w : TangentSpace IB (manifoldProj P x)) :
    mfderivVal (IB.prod IG) (sectionFunctionM s) (op g • x)
        (A.horizontalLift (op g • x) (manifoldProj_op_smul P g x ▸ w)) =
      g⁻¹ • mfderivVal (IB.prod IG) (sectionFunctionM s) x (A.horizontalLift x w) := by
  rw [A.horizontalLift_op_smul x g w]
  exact mfderiv_sectionFunctionM_op_smul s x g hs hs_g (A.horizontalLift x w)

omit [IsManifold IB ∞ B] [ContMDiffFiberBundle ∞ G P IB IG] in
/-- Differentiability of the frame function at `x` implies differentiability at `x · g`. -/
private lemma mdifferentiableAt_sectionFunctionM_op_smul (s : ∀ b, AssociatedBundle G P V b)
    (x : ManifoldTotalSpace G P) (g : G)
    (hs : MDifferentiableAt (IB.prod IG) 𝓘(ℝ, V) (sectionFunctionM s) x) :
    MDifferentiableAt (IB.prod IG) 𝓘(ℝ, V) (sectionFunctionM s) (op g • x) := by
  -- Write `f_s = (g⁻¹ • ·) ∘ f_s ∘ R_{g⁻¹}`, and note that `R_{g⁻¹}` maps `x · g` to `x`.
  have hfun : sectionFunctionM s =
      (smulCLM (V := V) g⁻¹) ∘ (sectionFunctionM s ∘
        (fun y : ManifoldTotalSpace G P ↦ op g⁻¹ • y)) := by
    funext y
    simp only [Function.comp_apply, sectionFunctionM_op_smul, inv_inv]
    -- Unfold `smulCLM g⁻¹` and cancel `g⁻¹ • (g • _)`.
    change sectionFunctionM s y = g⁻¹ • (g • sectionFunctionM s y)
    rw [inv_smul_smul]
  have hcancel : op g⁻¹ • (op g • x) = x := by
    rw [← smul_assoc, smul_eq_mul, ← op_mul, mul_inv_cancel, op_one, one_smul]
  have hs_back : MDifferentiableAt (IB.prod IG) 𝓘(ℝ, V) (sectionFunctionM s)
      (op g⁻¹ • (op g • x)) := by
    rw [hcancel]; exact hs
  rw [hfun]
  exact (smulCLM (V := V) g⁻¹).hasMFDerivAt.mdifferentiableAt.comp (op g • x)
    (hs_back.comp (op g • x)
      (mdifferentiableAt_rightTranslation (IB := IB) (IG := IG) (P := P) g⁻¹ (op g • x)))

omit [IsManifold IB ∞ B] [ContMDiffFiberBundle ∞ G P IB IG] in
/-- Differentiability of the frame function at one point of a fibre of `P` implies
differentiability at every point of that fibre. -/
private lemma mdifferentiableAt_sectionFunctionM_of_proj_eq (s : ∀ b, AssociatedBundle G P V b)
    {x z : ManifoldTotalSpace G P} (hz : manifoldProj P z = manifoldProj P x)
    (hs : MDifferentiableAt (IB.prod IG) 𝓘(ℝ, V) (sectionFunctionM s) x) :
    MDifferentiableAt (IB.prod IG) 𝓘(ℝ, V) (sectionFunctionM s) z := by
  obtain ⟨g, rfl⟩ := exists_op_smul_eq_of_proj_eq x z hz
  exact mdifferentiableAt_sectionFunctionM_op_smul s x g hs

/-! ### The covariant derivative -/

/-- **The covariant derivative on an associated vector bundle** (Subsection 5.3). Given a
connection form `A` on `P` with horizontal lifting map `σ`, the covariant derivative `∇_w s` of
a section `s` of `P ×_G V` in the direction `w ∈ T_b B` is `[x, d(f_s)_x(σ_x w)]`, where `f_s`
is the frame function of `s` and `x` is a frame over `b`. The definition uses a reference
frame; `covariantDeriv_eq_mk` shows that any frame gives the same value. If `f_s` is not
differentiable along the fibre over `b`, the value is `0`. -/
def covariantDeriv (A : PrincipalConnectionForm (G := G) IB IG P)
    (s : ∀ b, AssociatedBundle G P V b) (b : B) (w : TangentSpace IB b) :
    AssociatedBundle G P V b :=
  open Classical in
  if ∀ x : ManifoldTotalSpace G P, manifoldProj P x = b →
      MDifferentiableAt (IB.prod IG) 𝓘(ℝ, V) (sectionFunctionM s) x then
    let p₀ : P b := (FiberBundle.homeomorphAt G P b).symm 1
    let x₀ : ManifoldTotalSpace G P := ManifoldTotalSpace.homeomorph G P ⟨b, p₀⟩
    have hx₀ : manifoldProj P x₀ = b := by
      simp only [manifoldProj, x₀, Homeomorph.symm_apply_apply]
    AssociatedBundle.mk G p₀
      (mfderivVal (IB.prod IG) (sectionFunctionM s) x₀ (A.horizontalLift x₀ (hx₀.symm ▸ w)))
  else 0

/-- Frame independence of the expression `[x, d(f_s)_x(σ_x w)]`: its values in two frames `y`
and `z` over the same point `b` agree. The frames are transported to the fibre over `b` along
the equalities `π y = b` and `π z = b`. -/
private lemma mk_mfderivVal_horizontalLift_eq_of_proj_eq
    (A : PrincipalConnectionForm (G := G) IB IG P) (s : ∀ b, AssociatedBundle G P V b)
    (b : B) (y z : ManifoldTotalSpace G P) (hy : manifoldProj P y = b)
    (hz : manifoldProj P z = b) (w : TangentSpace IB b)
    (hs : MDifferentiableAt (IB.prod IG) 𝓘(ℝ, V) (sectionFunctionM s) y) :
    AssociatedBundle.mk G (hz ▸ ((ManifoldTotalSpace.homeomorph G P).symm z).snd : P b)
        (mfderivVal (IB.prod IG) (sectionFunctionM s) z (A.horizontalLift z (hz.symm ▸ w))) =
      AssociatedBundle.mk G (hy ▸ ((ManifoldTotalSpace.homeomorph G P).symm y).snd : P b)
        (mfderivVal (IB.prod IG) (sectionFunctionM s) y (A.horizontalLift y (hy.symm ▸ w))) := by
  subst hy
  -- The frames differ by some `g ∈ G`: `z = y · g`.
  obtain ⟨g, rfl⟩ := exists_op_smul_eq_of_proj_eq y z hz
  have hsg := mdifferentiableAt_sectionFunctionM_op_smul s y g hs
  -- The horizontal derivative of `f_s` at `y · g` is `g⁻¹ •` that at `y`.
  have hD : mfderivVal (IB.prod IG) (sectionFunctionM s) (op g • y)
      (A.horizontalLift (op g • y) (hz.symm ▸ w)) =
      g⁻¹ • mfderivVal (IB.prod IG) (sectionFunctionM s) y (A.horizontalLift y w) :=
    mfderiv_sectionFunctionM_horizontalLift_op_smul A s y g hs hsg w
  -- The frame `y · g`, as an element of the fibre over `π y`.
  have hp : ∀ (t : TotalSpace G P)
      (_ : t = op g • (ManifoldTotalSpace.homeomorph G P).symm y)
      (h : t.proj = manifoldProj P y),
      (h ▸ t.snd : P (manifoldProj P y)) =
        op g • ((ManifoldTotalSpace.homeomorph G P).symm y).snd := by
    rintro _ rfl _; rfl
  rw [hD, hp _ (ManifoldTotalSpace.homeomorph_symm_smul (op g) y) hz,
    AssociatedBundle.mk_smul, smul_inv_smul]

/-- The covariant derivative at `b` may be computed in any frame `y` over `b` at which the
frame function is differentiable. This is `covariantDeriv_eq_mk`, with the frame transported
along an equality `π y = b`. -/
private lemma covariantDeriv_eq_mk_of_proj_eq
    (A : PrincipalConnectionForm (G := G) IB IG P) (s : ∀ b, AssociatedBundle G P V b)
    (b : B) (y : ManifoldTotalSpace G P) (hy : manifoldProj P y = b) (w : TangentSpace IB b)
    (hs : MDifferentiableAt (IB.prod IG) 𝓘(ℝ, V) (sectionFunctionM s) y) :
    covariantDeriv A s b w =
      AssociatedBundle.mk G (hy ▸ ((ManifoldTotalSpace.homeomorph G P).symm y).snd : P b)
        (mfderivVal (IB.prod IG) (sectionFunctionM s) y (A.horizontalLift y (hy.symm ▸ w))) := by
  -- The frame function is differentiable along the whole fibre over `b`.
  have hall : ∀ z : ManifoldTotalSpace G P, manifoldProj P z = b →
      MDifferentiableAt (IB.prod IG) 𝓘(ℝ, V) (sectionFunctionM s) z := fun z hz ↦
    mdifferentiableAt_sectionFunctionM_of_proj_eq s (hz.trans hy.symm) hs
  -- So `covariantDeriv` is the value in the reference frame `x₀` over `b`.
  let p₀ : P b := (FiberBundle.homeomorphAt G P b).symm 1
  let x₀ : ManifoldTotalSpace G P := ManifoldTotalSpace.homeomorph G P ⟨b, p₀⟩
  have hx₀ : manifoldProj P x₀ = b := by
    simp only [manifoldProj, x₀, Homeomorph.symm_apply_apply]
  have hdef : covariantDeriv A s b w = AssociatedBundle.mk G p₀
      (mfderivVal (IB.prod IG) (sectionFunctionM s) x₀ (A.horizontalLift x₀ (hx₀.symm ▸ w))) := by
    unfold covariantDeriv
    exact ite_eq_left hall
  have hp₀ : ∀ (t : TotalSpace G P) (_ : t = ⟨b, p₀⟩) (h : t.proj = b),
      (h ▸ t.snd : P b) = p₀ := by
    rintro _ rfl _; rfl
  -- Compare the reference frame with `y`.
  rw [hdef, ← mk_mfderivVal_horizontalLift_eq_of_proj_eq A s b y x₀ hy hx₀ w hs,
    hp₀ _ ((ManifoldTotalSpace.homeomorph G P).symm_apply_apply ⟨b, p₀⟩) hx₀]

/-- **Frame independence of the covariant derivative**: for any frame `x` of `P` at which the
frame function `f_s` is differentiable, and any `w ∈ T_{π x} B`,
`∇_w s = [x, d(f_s)_x(σ_x w)]`. -/
theorem covariantDeriv_eq_mk (A : PrincipalConnectionForm (G := G) IB IG P)
    (s : ∀ b, AssociatedBundle G P V b) (x : ManifoldTotalSpace G P)
    (hs : MDifferentiableAt (IB.prod IG) 𝓘(ℝ, V) (sectionFunctionM s) x)
    (w : TangentSpace IB (manifoldProj P x)) :
    covariantDeriv A s (manifoldProj P x) w =
      AssociatedBundle.mk G ((ManifoldTotalSpace.homeomorph G P).symm x).snd
        (mfderivVal (IB.prod IG) (sectionFunctionM s) x (A.horizontalLift x w)) :=
  covariantDeriv_eq_mk_of_proj_eq A s (manifoldProj P x) x rfl w hs

/-- Vanishing criterion for the covariant derivative: `∇_w s = 0` at `π x` if and only if
`d(f_s)_x(σ_x w) = 0`. -/
theorem covariantDeriv_eq_zero_iff_mfderiv_horizontalLift
    (A : PrincipalConnectionForm (G := G) IB IG P) (s : ∀ b, AssociatedBundle G P V b)
    (x : ManifoldTotalSpace G P)
    (hs : MDifferentiableAt (IB.prod IG) 𝓘(ℝ, V) (sectionFunctionM s) x)
    (w : TangentSpace IB (manifoldProj P x)) :
    covariantDeriv A s (manifoldProj P x) w = 0 ↔
      mfderivVal (IB.prod IG) (sectionFunctionM s) x (A.horizontalLift x w) = 0 := by
  rw [covariantDeriv_eq_mk A s x hs w,
    ← AssociatedBundle.mk_zero (G := G) ((ManifoldTotalSpace.homeomorph G P).symm x).snd]
  exact (AssociatedBundle.mk_bijective (G := G) (F := V)
    ((ManifoldTotalSpace.homeomorph G P).symm x).snd).injective.eq_iff

/-! ### The local formula, Eq. (5.10) -/

/-- The infinitesimal representation `ρ_* : 𝔤 → End(V)` of the Lie algebra of `G` induced by
the action of `G` on `V`: `repDeriv IG ξ v = d(g ↦ g • v)_1(ξ)`. -/
def repDeriv (IG : ModelWithCorners ℝ EG HG) (ξ : GroupLieAlgebra IG G) (v : V) : V :=
  mfderivVal IG (fun g : G ↦ g • v) 1 ξ

omit [IsManifold IB ∞ B] [LieGroup IG ∞ G] [ContMDiffFiberBundle ∞ G P IB IG]
  [SMulCommClass G ℝ V] [ContinuousSMul G V] in
/-- Unfolding lemma for `repDeriv`. -/
theorem repDeriv_eq (IG : ModelWithCorners ℝ EG HG) (ξ : GroupLieAlgebra IG G) (v : V) :
    repDeriv IG ξ v = mfderivVal IG (fun g : G ↦ g • v) 1 ξ := by
  rfl

omit [IsManifold IB ∞ B] [ContMDiffFiberBundle ∞ G P IB IG] [SMulCommClass G ℝ V] in
/-- The derivative of the frame function along a fundamental vector field is minus the
infinitesimal representation: `d(f_s)_x(ξ♯ x) = -ρ_*(ξ)(f_s x)`. -/
theorem mfderiv_sectionFunctionM_fundamental [ContMDiffSMul IG 𝓘(ℝ, V) ∞ G V]
    (s : ∀ b, AssociatedBundle G P V b) (x : ManifoldTotalSpace G P)
    (hs : MDifferentiableAt (IB.prod IG) 𝓘(ℝ, V) (sectionFunctionM s) x)
    (ξ : GroupLieAlgebra IG G) :
    mfderivVal (IB.prod IG) (sectionFunctionM s) x
        (rightFundamentalVectorField (IB.prod IG) ξ x) =
      -repDeriv IG ξ (sectionFunctionM s x) := by
  -- Differentiate `f_s(x · g) = g⁻¹ • f_s(x)` in `g` at the identity in two ways.
  have hfun : sectionFunctionM s ∘ (fun g : G ↦ op g • x) =
      (fun g : G ↦ g • sectionFunctionM s x) ∘ (fun g : G ↦ g⁻¹) := by
    funext g
    exact sectionFunctionM_op_smul s x g
  have hOrbit := ((TauCeti.PrincipalBundle.contMDiff_orbit (n := ∞) (IB := IB) (IG := IG)
    x).mdifferentiable (by simp) (1 : G)).hasMFDerivAt
  have hs1 : HasMFDerivAt (IB.prod IG) 𝓘(ℝ, V) (sectionFunctionM s) (op (1 : G) • x)
      (mfderiv (IB.prod IG) 𝓘(ℝ, V) (sectionFunctionM s) x) := by
    rw [op_one, one_smul]; exact hs.hasMFDerivAt
  have hL := hs1.comp (1 : G) hOrbit
  have hAct : MDifferentiableAt IG 𝓘(ℝ, V) (fun g : G ↦ g • sectionFunctionM s x) (1 : G)⁻¹ := by
    rw [inv_one]
    exact ((contMDiff_smul (I := IG) (I' := 𝓘(ℝ, V)) (n := ∞)).comp
      (contMDiff_id.prodMk contMDiff_const)).mdifferentiable (by simp) (1 : G)
  have hInv := ((contMDiff_inv (I := IG) (n := ∞)).mdifferentiable (by simp) (1 : G)).hasMFDerivAt
  have hR := hAct.hasMFDerivAt.comp (1 : G) hInv
  rw [hfun] at hL
  have heq : mfderivVal (IB.prod IG) (sectionFunctionM s) x
      (mfderiv IG (IB.prod IG) (fun g : G ↦ op g • x) 1 ξ) =
      mfderivVal IG (fun g : G ↦ g • sectionFunctionM s x) (1 : G)⁻¹
        (mfderiv IG IG (fun g : G ↦ g⁻¹) 1 ξ) :=
    congrArg (fun f ↦ (f ξ : V)) (hL.mfderiv.symm.trans hR.mfderiv)
  -- The fundamental vector field `ξ♯` is by definition the derivative of the orbit map at `1`,
  -- and the derivative of inversion at `1` is `-id`.
  rw [rightFundamentalVectorField_apply]
  exact heq.trans ((mfderivVal_mfderiv_inv_one _ ξ).trans
    (mfderivVal_neg IG (fun g : G ↦ g • sectionFunctionM s x) 1 ξ))

omit [SMulCommClass G ℝ V] in
/-- **Eq. (5.10) for frame functions**: for a local section `σ` of `P`, differentiable at `b`,
`d(f_s)_{σ b}(σ_{σ b} w) = d(f_s ∘ σ)_b w + ρ_*(A_{σ b}(σ_* w))(f_s(σ b))`. The two terms are
the derivative of the components of `s` in the trivialization given by `σ`, and the local
representative `σ^* A` of the connection form acting on those components. -/
theorem mfderiv_sectionFunctionM_horizontalLift_localSection [ContMDiffSMul IG 𝓘(ℝ, V) ∞ G V]
    (A : PrincipalConnectionForm (G := G) IB IG P) (s : ∀ b, AssociatedBundle G P V b)
    (σ : B → ManifoldTotalSpace G P) {b : B}
    (hσ_proj : ∀ᶠ y in 𝓝 b, manifoldProj P (σ y) = y)
    (hσ_diff : MDifferentiableAt IB (IB.prod IG) σ b)
    (hs : MDifferentiableAt (IB.prod IG) 𝓘(ℝ, V) (sectionFunctionM s) (σ b))
    (w : TangentSpace IB b) :
    mfderivVal (IB.prod IG) (sectionFunctionM s) (σ b)
        (A.horizontalLift (σ b) (hσ_proj.self_of_nhds.symm ▸ w)) =
      mfderivVal IB (sectionFunctionM s ∘ σ) b w +
        repDeriv IG (A.toFun (σ b) (mfderiv IB (IB.prod IG) σ b w))
          (sectionFunctionM s (σ b)) := by
  -- The horizontal lift of `w` is `σ_* w` minus its vertical part `(A(σ_* w))♯`.
  have hhor_eq : A.horizontalLift (σ b) (hσ_proj.self_of_nhds.symm ▸ w) =
      mfderiv IB (IB.prod IG) σ b w -
        rightFundamentalVectorField (IB.prod IG)
          (A.toFun (σ b) (mfderiv IB (IB.prod IG) σ b w)) (σ b) := by
    rw [← mfderiv_proj_mfderiv_localSection σ hσ_proj hσ_diff w,
      A.eq_verticalLinearEquiv_symm_sub_horizontalLift (σ b) (mfderiv IB (IB.prod IG) σ b w),
      rightFundamentalVectorField_verticalLinearEquiv_symm]
    exact (sub_sub_cancel _ _).symm
  rw [hhor_eq, mfderivVal_sub, mfderiv_sectionFunctionM_fundamental s (σ b) hs, sub_neg_eq_add]
  -- The first term is the chain rule for `f_s ∘ σ`.
  have hchain := congrArg (fun f ↦ f w) (mfderiv_comp b hs hσ_diff).symm
  rw [ContinuousLinearMap.comp_apply] at hchain
  exact congrArg (· + _) hchain

/-- **Eq. (5.10)**: the covariant derivative in a local section `σ` of `P`, differentiable at
`b`. In the frame `σ b`,
`∇_w s = [σ b, d(f_s ∘ σ)_b w + ρ_*(A_{σ b}(σ_* w))(f_s(σ b))]`. -/
theorem covariantDeriv_localSection [ContMDiffSMul IG 𝓘(ℝ, V) ∞ G V]
    (A : PrincipalConnectionForm (G := G) IB IG P) (s : ∀ b, AssociatedBundle G P V b)
    (σ : B → ManifoldTotalSpace G P) {b : B}
    (hσ_proj : ∀ᶠ y in 𝓝 b, manifoldProj P (σ y) = y)
    (hσ_diff : MDifferentiableAt IB (IB.prod IG) σ b)
    (hs : MDifferentiableAt (IB.prod IG) 𝓘(ℝ, V) (sectionFunctionM s) (σ b))
    (w : TangentSpace IB b) :
    covariantDeriv A s b w =
      hσ_proj.self_of_nhds ▸
        AssociatedBundle.mk G ((ManifoldTotalSpace.homeomorph G P).symm (σ b)).snd
          (mfderivVal IB (sectionFunctionM s ∘ σ) b w +
            repDeriv IG (A.toFun (σ b) (mfderiv IB (IB.prod IG) σ b w))
              (sectionFunctionM s (σ b))) := by
  rw [covariantDeriv_eq_mk_of_proj_eq A s b (σ b) hσ_proj.self_of_nhds w hs,
    mfderiv_sectionFunctionM_horizontalLift_localSection A s σ hσ_proj hσ_diff hs w]
  -- Transport of the frame along `π (σ b) = b` commutes with forming `[p, v]`.
  have hmk : ∀ (b' : B) (hb : b' = b) (p : P b') (v : V),
      AssociatedBundle.mk G (hb ▸ p : P b) v = hb ▸ AssociatedBundle.mk G p v := by
    rintro _ rfl _ _; rfl
  exact hmk _ hσ_proj.self_of_nhds _ _

/-! ### Parallel transport -/

/-- **The covariant derivative along a horizontal curve**. For a curve `αP` in `P` that is
horizontal at time `t`, the derivative of `f_s ∘ αP` at `t` represents the covariant derivative
of `s` along the projected curve `π ∘ αP`:
`[αP t, (f_s ∘ αP)'(t)] = ∇_{(π ∘ αP)'(t)} s`. This is the definition of Subsection 5.3, in
which `s` is compared with its parallel transport along the curve. -/
theorem deriv_sectionFunctionM_along_horizontalCurve
    (A : PrincipalConnectionForm (G := G) IB IG P) (s : ∀ b, AssociatedBundle G P V b)
    (αP : ℝ → ManifoldTotalSpace G P) (t : ℝ)
    (hαP_diff : MDifferentiableAt 𝓘(ℝ, ℝ) (IB.prod IG) αP t)
    (hαP_hor : A.toFun (αP t) (mfderiv 𝓘(ℝ, ℝ) (IB.prod IG) αP t 1) = 0)
    (hs : MDifferentiableAt (IB.prod IG) 𝓘(ℝ, V) (sectionFunctionM s) (αP t)) :
    AssociatedBundle.mk G ((ManifoldTotalSpace.homeomorph G P).symm (αP t)).snd
        (deriv (sectionFunctionM s ∘ αP) t) =
      covariantDeriv A s (manifoldProj P (αP t))
        (mfderiv 𝓘(ℝ, ℝ) IB (manifoldProj P ∘ αP) t 1) := by
  -- The velocity of `αP` is the horizontal lift of the velocity of `π ∘ αP`.
  have hvel : mfderiv 𝓘(ℝ, ℝ) (IB.prod IG) αP t 1 =
      A.horizontalLift (αP t) (mfderiv 𝓘(ℝ, ℝ) IB (manifoldProj P ∘ αP) t 1) := by
    refine A.eq_horizontalLift_of_hor_of_proj (αP t) hαP_hor ?_
    exact (congrArg (fun f ↦ f 1) (mfderiv_comp t
      (mdifferentiableAt_totalSpaceProj (IB := IB) (IG := IG) (αP t)) hαP_diff)).symm
  -- Chain rule for `f_s ∘ αP`.
  have hderiv : deriv (sectionFunctionM s ∘ αP) t =
      mfderivVal (IB.prod IG) (sectionFunctionM s) (αP t)
        (mfderiv 𝓘(ℝ, ℝ) (IB.prod IG) αP t 1) := by
    let L : ℝ →L[ℝ] V :=
      (mfderiv (IB.prod IG) 𝓘(ℝ, V) (sectionFunctionM s) (αP t)).comp
        (mfderiv 𝓘(ℝ, ℝ) (IB.prod IG) αP t)
    have hhas : HasFDerivAt (sectionFunctionM s ∘ αP) L t :=
      hasMFDerivAt_iff_hasFDerivAt.mp (hs.hasMFDerivAt.comp t hαP_diff.hasMFDerivAt)
    exact (hasFDerivAt_iff_hasDerivAt.mp hhas).deriv
  rw [hderiv, hvel, covariantDeriv_eq_mk A s (αP t) hs]

/-- **Parallel transport of a covariantly constant section**. If `∇ s = 0`, then along every
horizontal curve `αP` in `P` the frame function `f_s ∘ αP` is constant, so that
`s(π(αP t)) = [αP t, f_s(αP 0)]` for all `t`: the section `s` is carried to itself by parallel
transport. -/
theorem parallelTransport_const_of_covariantDeriv_eq_zero
    (A : PrincipalConnectionForm (G := G) IB IG P) (s : ∀ b, AssociatedBundle G P V b)
    (hs : ∀ x, MDifferentiableAt (IB.prod IG) 𝓘(ℝ, V) (sectionFunctionM s) x)
    (hcov : ∀ (b : B) (w : TangentSpace IB b), covariantDeriv A s b w = 0)
    (αP : ℝ → ManifoldTotalSpace G P)
    (hαP_diff : ∀ t, MDifferentiableAt 𝓘(ℝ, ℝ) (IB.prod IG) αP t)
    (hαP_hor : ∀ t, A.toFun (αP t) (mfderiv 𝓘(ℝ, ℝ) (IB.prod IG) αP t 1) = 0) (t : ℝ) :
    s (manifoldProj P (αP t)) =
      AssociatedBundle.mk G ((ManifoldTotalSpace.homeomorph G P).symm (αP t)).snd
        (sectionFunctionM s (αP 0)) := by
  have hdiff_comp : Differentiable ℝ (sectionFunctionM s ∘ αP) := fun τ ↦
    mdifferentiableAt_iff_differentiableAt.mp ((hs (αP τ)).comp τ (hαP_diff τ))
  -- The derivative of `f_s ∘ αP` represents `∇ s = 0`, so it vanishes.
  have hderiv_zero : ∀ τ, deriv (sectionFunctionM s ∘ αP) τ = 0 := fun τ ↦ by
    have h1 := deriv_sectionFunctionM_along_horizontalCurve A s αP τ (hαP_diff τ) (hαP_hor τ)
      (hs (αP τ))
    rw [hcov] at h1
    rw [← AssociatedBundle.mk_zero (G := G) ((ManifoldTotalSpace.homeomorph G P).symm (αP τ)).snd]
      at h1
    exact (AssociatedBundle.mk_bijective (G := G) (F := V)
      ((ManifoldTotalSpace.homeomorph G P).symm (αP τ)).snd).injective h1
  have hconst : sectionFunctionM s (αP t) = sectionFunctionM s (αP 0) :=
    is_const_of_deriv_eq_zero hdiff_comp hderiv_zero t 0
  rw [← hconst, mk_sectionFunctionM]

/-! ### Proposition 5.8: invariant vector fields are covariantly constant -/

omit [IsManifold IB ∞ B] [LieGroup IG ∞ G] [ContMDiffFiberBundle ∞ G P IB IG]
  [NormedSpace ℝ V] [SMulCommClass G ℝ V] in
/-- The invariant vector field `b ↦ [p, v₀]` on `P ×_G V` defined by a `G`-invariant vector
`v₀ ∈ V`, where `p` is any frame over `b` (Subsection 5.4, before Proposition 5.8). -/
def invariantAssociatedSection (v₀ : V) (_hv₀ : ∀ g : G, g • v₀ = v₀) (b : B) :
    AssociatedBundle G P V b :=
  AssociatedBundle.mk G ((FiberBundle.homeomorphAt G P b).symm 1) v₀

omit [IsManifold IB ∞ B] [LieGroup IG ∞ G] [ContMDiffFiberBundle ∞ G P IB IG]
  [NormedSpace ℝ V] [SMulCommClass G ℝ V] in
/-- In any frame `p : P b`, `invariantAssociatedSection v₀ hv₀ b = [p, v₀]`. -/
theorem invariantAssociatedSection_eq_mk (v₀ : V) (hv₀ : ∀ g : G, g • v₀ = v₀) {b : B} (p : P b) :
    invariantAssociatedSection (P := P) v₀ hv₀ b = AssociatedBundle.mk G p v₀ := by
  let p₀ : P b := (FiberBundle.homeomorphAt G P b).symm 1
  let g : G := division G p₀ p
  have hp : p = op g • p₀ := (smul_division p₀ p).symm
  rw [hp, AssociatedBundle.mk_smul, hv₀ g]
  rfl

omit [IsManifold IB ∞ B] [LieGroup IG ∞ G] [ContMDiffFiberBundle ∞ G P IB IG]
  [NormedSpace ℝ V] [SMulCommClass G ℝ V] in
/-- The frame function of the invariant vector field defined by `v₀` is the constant `v₀`. -/
theorem sectionFunctionM_invariantAssociatedSection (v₀ : V) (hv₀ : ∀ g : G, g • v₀ = v₀) :
    sectionFunctionM (P := P) (invariantAssociatedSection (P := P) v₀ hv₀) = fun _ ↦ v₀ := by
  funext x
  exact (AssociatedBundle.sectionFunction_eq_iff _ _ _).mpr
    (invariantAssociatedSection_eq_mk v₀ hv₀ _).symm

omit [SMulCommClass G ℝ V] in
/-- **Proposition 5.8**: let `v^b` be an invariant vector field for the principal bundle `P`.
If `A` is a connection on `P` and `∇` is the associated covariant derivative, then
`∇_a v^b = 0`. -/
theorem covariantDeriv_invariantAssociatedSection (A : PrincipalConnectionForm (G := G) IB IG P)
    (v₀ : V) (hv₀ : ∀ g : G, g • v₀ = v₀) (b : B) (w : TangentSpace IB b) :
    covariantDeriv A (invariantAssociatedSection (P := P) v₀ hv₀) b w = 0 := by
  -- The frame function is constant, so its derivative vanishes.
  have hconst : sectionFunctionM (P := P) (invariantAssociatedSection (P := P) v₀ hv₀) =
      fun _ ↦ v₀ := sectionFunctionM_invariantAssociatedSection v₀ hv₀
  unfold covariantDeriv
  dsimp only []
  rw [hconst, mfderivVal_const, AssociatedBundle.mk_zero, ite_self]

/-- **Proposition 5.8, in terms of parallel transport**: parallel transport along any curve
carries an invariant vector field to itself. For every horizontal curve `αP` in `P`,
`v(π(αP t)) = [αP t, f_v(αP 0)]`. This is the form in which the thesis proves the
proposition. -/
theorem invariantAssociatedSection_parallelTransport
    (A : PrincipalConnectionForm (G := G) IB IG P) (v₀ : V) (hv₀ : ∀ g : G, g • v₀ = v₀)
    (αP : ℝ → ManifoldTotalSpace G P)
    (hαP_diff : ∀ t, MDifferentiableAt 𝓘(ℝ, ℝ) (IB.prod IG) αP t)
    (hαP_hor : ∀ t, A.toFun (αP t) (mfderiv 𝓘(ℝ, ℝ) (IB.prod IG) αP t 1) = 0) (t : ℝ) :
    invariantAssociatedSection (P := P) v₀ hv₀ (manifoldProj P (αP t)) =
      AssociatedBundle.mk G ((ManifoldTotalSpace.homeomorph G P).symm (αP t)).snd
        (sectionFunctionM (invariantAssociatedSection (P := P) v₀ hv₀) (αP 0)) :=
  parallelTransport_const_of_covariantDeriv_eq_zero A _
    (fun x ↦ by
      rw [sectionFunctionM_invariantAssociatedSection v₀ hv₀]
      exact mdifferentiableAt_const)
    (covariantDeriv_invariantAssociatedSection A v₀ hv₀) αP hαP_diff hαP_hor t

end GeneralCovariantDeriv

end Papers.arxiv_math_ph_0106007
