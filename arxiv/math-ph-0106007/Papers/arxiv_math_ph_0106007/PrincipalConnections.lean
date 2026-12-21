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

public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import Papers.arxiv_math_ph_0106007.OrthonormalFrameBundles
public import Papers.arxiv_math_ph_0106007.PrincipalBundleFoundations
public import TauCeti.Geometry.Lie.Adjoint.Smooth
public import TauCeti.Geometry.Manifold.Algebra.TypeTags
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.FundamentalVectorField

import PaperLib.Geometry.Lie.EquivariantTangent

/-!
# Principal connections

This module formalizes the theory of connection forms on a principal bundle from Section 5
(Subsections 5.1 and 5.2) and Appendix C (Subsections C.1 and C.2) of
`arXiv:math-ph/0106007v2`.

Throughout, `P → B` is a smooth principal `G`-bundle. Its total space, as a manifold, is
`ManifoldTotalSpace G P`, and `manifoldProj P` is the projection `π` to `B`. The group acts on
the right, written `op g • x` for `x · g`. For `ξ` in the Lie algebra `𝔤`, the fundamental
vector field `ξ♯` is `rightFundamentalVectorField`, and `Ad` is `adjointContinuousLinearMap`.
These are provided by TauCeti.

## Main definitions

* `PrincipalConnectionForm` (**Definition 5.1**): a connection form `ω` on `P`, a smooth
  `𝔤`-valued 1-form with `ω(ξ♯) = ξ` and `R_g^* ω = Ad(g⁻¹) ω`.
* `PrincipalConnectionForm.horizontalSubspace`, `PrincipalConnectionForm.horizontalLift`: the
  horizontal subspace `H_x = ker ω_x` and the horizontal lifting map `σ_x : T_{π x} B → H_x`
  of Subsection 5.2.
* `leftMaurerCartan`: the map `(L_{g⁻¹})_* : T_g G → 𝔤`.
* `trivialBundleFlatConnection`: the flat connection on a trivial bundle, which shows that
  `PrincipalConnectionForm` is inhabited.

## Main results

* `PrincipalConnectionForm.isCompl_vertical_horizontal`: `T_x P = V_x ⊕ H_x`.
* `PrincipalConnectionForm.eq_verticalLinearEquiv_symm_sub_horizontalLift` (**Lemma 5.3**):
  the connection form is determined by the horizontal lifting map.
* `PrincipalConnectionForm.horizontalLift_op_smul` (**Lemma C.3**): the elevator property
  `σ_{x · g} = (R_g)_* ∘ σ_x`.
* `pullback_localTriv_connectionForm` (**Proposition 5.5**): in the local trivialization
  `ψ(m, g) = s(m) · g` given by a local section `s`,
  `(ψ^* ω)_{(m, g)}(α, β) = Ad(g⁻¹)((s^* ω)_m α) + (L_{g⁻¹})_* β`.
* `connectionForm_sub_vertical_eq_zero`, `connectionForm_sub_equivariant`,
  `connectionForm_sub_changeOfSection` (**Proposition 5.6**): the difference of two
  connections is a tensor. It vanishes on vertical vectors, and its local representatives
  transform by `Ad(g(m)⁻¹)` under the change of section `s₂ = s₁ · g`.
* `exists_smoothPartitionOfUnity` (**Lemma C.1**) and `exists_principalConnectionForm`
  (**Proposition 5.2**, proved in Subsection C.1): every smooth principal bundle over a
  Hausdorff `σ`-compact manifold has a connection form.
* `exists_frameBundle_connectionForm`, `exists_reducedFrameBundle_connectionForm` (the two
  **Corollaries to Proposition 5.2**), with the special cases
  `exists_orthonormalFrame_connectionForm` and `exists_orientedOrthonormalFrame_connectionForm`.

Proposition 5.4 (existence of horizontal lifts of paths) is not formalized; see the README.
-/

public section

noncomputable section

open Bundle Function Manifold MulOpposite Set Topology
open TauCeti TauCeti.Lie TauCeti.PrincipalBundle
open scoped ContDiff Manifold Matrix

namespace Papers.arxiv_math_ph_0106007

/-! ### Connection forms and horizontal lifts (Definition 5.1, Lemma 5.3, Lemma C.3) -/

section ConnectionFormBasics

variable {B G : Type*}
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] (IB : ModelWithCorners ℝ EB HB)
  [TopologicalSpace B] [ChartedSpace HB B]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  {HG : Type*} [TopologicalSpace HG] (IG : ModelWithCorners ℝ EG HG)
  [Group G] [TopologicalSpace G] [ChartedSpace HG G]
  (P : B → Type*) [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]

/-- The projection `π : ManifoldTotalSpace G P → B`. -/
abbrev manifoldProj : ManifoldTotalSpace G P → B :=
  fun y ↦ ((ManifoldTotalSpace.homeomorph G P).symm y).proj

omit [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  [TopologicalSpace HB] [TopologicalSpace B] [ChartedSpace HB B]
  [NormedAddCommGroup EG] [NormedSpace ℝ EG] [TopologicalSpace HG] [TopologicalSpace G]
  [ChartedSpace HG G] [∀ b, TopologicalSpace (P b)] [FiberBundle G P] [PrincipalBundle G P] in
/-- The right action of `G` preserves the fibres: `π(x · g) = π(x)`. -/
@[simp]
theorem manifoldProj_op_smul (g : G) (y : ManifoldTotalSpace G P) :
    manifoldProj P (op g • y) = manifoldProj P y := by
  simp only [manifoldProj, ManifoldTotalSpace.homeomorph_symm_smul]

/-- **Definition 5.1**: a connection form on the smooth principal `G`-bundle `P → B` is a smooth
`𝔤`-valued 1-form `ω` on `P` such that

1. `ω_x(ξ♯ x) = ξ` for every `ξ ∈ 𝔤`, where `ξ♯` is the fundamental vector field of `ξ`
   (equivalently, `ω_x` inverts the isomorphism `𝔤 → V_x` onto the vertical subspace: see
   `PrincipalConnectionForm.apply_vertical`), and
2. `R_g^* ω = Ad(g⁻¹) ω`, that is, `ω_{x · g}((R_g)_* v) = Ad(g⁻¹)(ω_x v)`. -/
structure PrincipalConnectionForm [IsManifold IB ∞ B] [LieGroup IG ∞ G]
    [ContMDiffFiberBundle ∞ G P IB IG] where
  /-- The linear map `ω_x : T_x P → 𝔤` at each point `x`. -/
  toFun : ∀ x : ManifoldTotalSpace G P, TangentSpace (IB.prod IG) x →L[ℝ] GroupLieAlgebra IG G
  /-- The 1-form is smooth, as a map `TP → 𝔤`. -/
  contMDiff_toFun : ContMDiff (IB.prod IG).tangent 𝓘(ℝ, EG) ∞
    (fun v : TangentBundle (IB.prod IG) (ManifoldTotalSpace G P) ↦
      show EG from toFun v.proj v.snd)
  /-- Definition 5.1(1): `ω_x(ξ♯ x) = ξ`. -/
  reproduces_fundamental : ∀ (x : ManifoldTotalSpace G P) (ξ : GroupLieAlgebra IG G),
    toFun x (rightFundamentalVectorField (IB.prod IG) ξ x) = ξ
  /-- Definition 5.1(2): `ω_{x · g}((R_g)_* v) = Ad(g⁻¹)(ω_x v)`. -/
  equivariant : ∀ (x : ManifoldTotalSpace G P) (g : G) (v : TangentSpace (IB.prod IG) x),
    toFun (op g • x)
      (mfderiv (IB.prod IG) (IB.prod IG) (fun y : ManifoldTotalSpace G P ↦ op g • y) x v) =
      adjointContinuousLinearMap (I := IG) g⁻¹ (toFun x v)

private lemma one_le_infty : (1 : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.mpr le_top

omit [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P] in
/-- The standing `C^∞` hypotheses imply the `C^1` hypotheses under which TauCeti states its
results on vertical vectors and fundamental vector fields. -/
private theorem c1Instances [IsManifold IB ∞ B] [LieGroup IG ∞ G]
    [ContMDiffFiberBundle ∞ G P IB IG] :
    IsManifold IB 1 B ∧ LieGroup IG 1 G ∧ ContMDiffFiberBundle 1 G P IB IG :=
  ⟨.of_le one_le_infty, .of_le one_le_infty, .of_le one_le_infty⟩

variable {IB IG P}

omit [Group G] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P] in
/-- The projection `π : P → B` is differentiable. -/
theorem mdifferentiableAt_manifoldProj (x : ManifoldTotalSpace G P) :
    MDifferentiableAt (IB.prod IG) IB (manifoldProj P) x :=
  (TauCeti.ManifoldTotalSpace.contMDiff_proj (n := ∞) (F := G) (E := P) (IB := IB)
    (IF := IG)).mdifferentiable (by simp) x

/-- Right translation `R_g : P → P` is differentiable. -/
private lemma mdifferentiableAt_const_op_smul [LieGroup IG ∞ G] (g : G)
    (x : ManifoldTotalSpace G P) :
    MDifferentiableAt (IB.prod IG) (IB.prod IG)
      (fun y : ManifoldTotalSpace G P ↦ op g • y) x :=
  ((TauCeti.PrincipalBundle.contMDiff_op_smul (n := ∞) (IB := IB) (IG := IG)
    (P := P)).comp (contMDiff_id.prodMk contMDiff_const)).mdifferentiable (by simp) x

namespace PrincipalConnectionForm

variable [IsManifold IB ∞ B] [LieGroup IG ∞ G] [ContMDiffFiberBundle ∞ G P IB IG]

omit [PrincipalBundle G P] in
/-- Two connection forms that agree on every tangent vector are equal. -/
@[ext]
theorem ext {A₁ A₂ : PrincipalConnectionForm (G := G) IB IG P}
    (h : ∀ x v, A₁.toFun x v = A₂.toFun x v) : A₁ = A₂ := by
  cases A₁; cases A₂; congr; funext x; exact ContinuousLinearMap.ext (h x)

/-- Definition 5.1(1) as stated in the thesis: on the vertical subspace `V_x = ker dπ_x`, the
connection form is the inverse of the isomorphism `ψ_{x*} : 𝔤 → V_x`
(`TauCeti.PrincipalBundle.verticalLinearEquiv`). -/
theorem apply_vertical (A : PrincipalConnectionForm (G := G) IB IG P)
    (x : ManifoldTotalSpace G P)
    (u : (mfderiv (IB.prod IG) IB (manifoldProj P) x).ker) :
    letI : IsManifold IB 1 B := IsManifold.of_le (WithTop.coe_le_coe.mpr le_top)
    letI : LieGroup IG 1 G := LieGroup.of_le (WithTop.coe_le_coe.mpr le_top)
    letI : ContMDiffFiberBundle 1 G P IB IG :=
      ContMDiffFiberBundle.of_le (WithTop.coe_le_coe.mpr le_top)
    A.toFun x u.val = (verticalLinearEquiv IB IG x).symm u := by
  obtain ⟨_, _, _⟩ := c1Instances (G := G) IB IG P
  have hu : u.val = rightFundamentalVectorField (IB.prod IG)
      ((verticalLinearEquiv IB IG x).symm u) x :=
    (rightFundamentalVectorField_verticalLinearEquiv_symm x u).symm
  rw [hu, A.reproduces_fundamental]

/-- The horizontal subspace `H_x = ker ω_x` of `T_x P` (Subsection 5.2). -/
def horizontalSubspace (A : PrincipalConnectionForm (G := G) IB IG P)
    (x : ManifoldTotalSpace G P) :
    Submodule ℝ (TangentSpace (IB.prod IG) x) :=
  (A.toFun x).ker

omit [PrincipalBundle G P] in
/-- A tangent vector is horizontal exactly when the connection form vanishes on it. -/
theorem mem_horizontalSubspace_iff (A : PrincipalConnectionForm (G := G) IB IG P)
    {x : ManifoldTotalSpace G P} {v : TangentSpace (IB.prod IG) x} :
    v ∈ A.horizontalSubspace x ↔ A.toFun x v = 0 :=
  Iff.rfl

omit [PrincipalBundle G P] in
/-- The horizontal part `v - (ω_x v)♯` of a tangent vector `v` is horizontal. -/
private lemma sub_fundamental_mem_horizontalSubspace
    (A : PrincipalConnectionForm (G := G) IB IG P) (x : ManifoldTotalSpace G P)
    (v : TangentSpace (IB.prod IG) x) :
    v - rightFundamentalVectorField (IB.prod IG) (A.toFun x v) x ∈ A.horizontalSubspace x := by
  rw [mem_horizontalSubspace_iff, map_sub, A.reproduces_fundamental, sub_self]

/-- The tangent space splits as `T_x P = V_x ⊕ H_x`, where `V_x = ker dπ_x` is the vertical
subspace and `H_x = ker ω_x` the horizontal subspace (Subsection 5.2). -/
theorem isCompl_vertical_horizontal (A : PrincipalConnectionForm (G := G) IB IG P)
    (x : ManifoldTotalSpace G P) :
    IsCompl (mfderiv (IB.prod IG) IB (manifoldProj P) x).ker (A.horizontalSubspace x) := by
  obtain ⟨_, _, _⟩ := c1Instances (G := G) IB IG P
  constructor
  · -- A vertical vector is `ξ♯` with `ξ = ω_x v`, so it vanishes if it is also horizontal.
    rw [Submodule.disjoint_def]
    intro v hv_ver hv_hor
    have hv_eq := rightFundamentalVectorField_verticalLinearEquiv_symm x ⟨v, hv_ver⟩
    have hξ : (verticalLinearEquiv IB IG x).symm ⟨v, hv_ver⟩ = 0 :=
      (A.apply_vertical x ⟨v, hv_ver⟩).symm.trans hv_hor
    rw [hξ, rightFundamentalVectorField_zero] at hv_eq
    exact hv_eq.symm
  · -- Every vector is the sum of its vertical part `(ω_x v)♯` and its horizontal part.
    rw [Submodule.codisjoint_iff_exists_add_eq]
    intro v
    exact ⟨rightFundamentalVectorField (IB.prod IG) (A.toFun x v) x,
      v - rightFundamentalVectorField (IB.prod IG) (A.toFun x v) x,
      mfderiv_proj_rightFundamentalVectorField x (A.toFun x v),
      A.sub_fundamental_mem_horizontalSubspace x v, by abel⟩

/-- **Consequence of Lemma 5.3** (used in Proposition 9.4): a tangent vector `u ∈ T_x P` is
determined by its projection `π_* u` and its value `ω_x u`. -/
theorem eq_of_proj_and_apply (A : PrincipalConnectionForm (G := G) IB IG P)
    (x : ManifoldTotalSpace G P) {u₁ u₂ : TangentSpace (IB.prod IG) x}
    (hproj : mfderiv (IB.prod IG) IB (manifoldProj P) x u₁ =
      mfderiv (IB.prod IG) IB (manifoldProj P) x u₂)
    (hA : A.toFun x u₁ = A.toFun x u₂) : u₁ = u₂ := by
  have hver : u₁ - u₂ ∈ (mfderiv (IB.prod IG) IB (manifoldProj P) x).ker := by
    -- Membership in `ker dπ` is vanishing of `dπ`.
    change mfderiv (IB.prod IG) IB (manifoldProj P) x (u₁ - u₂) = 0
    rw [map_sub, hproj, sub_self]
  have hhor : u₁ - u₂ ∈ A.horizontalSubspace x := by
    rw [mem_horizontalSubspace_iff, map_sub, hA, sub_self]
  exact sub_eq_zero.mp
    (Submodule.disjoint_def.mp (A.isCompl_vertical_horizontal x).disjoint (u₁ - u₂) hver hhor)

omit [Group G] [(b : B) → MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P] [LieGroup IG ∞ G]
  [IsManifold IB ∞ B] [ContMDiffFiberBundle ∞ G P IB IG] in
/-- Through every point `x` of `P` there passes a local section `s` of `π`, differentiable at
`π x`. -/
private lemma exists_localSection_through (x : ManifoldTotalSpace G P) :
    ∃ s : B → ManifoldTotalSpace G P, s (manifoldProj P x) = x ∧
      MDifferentiableAt IB (IB.prod IG) s (manifoldProj P x) ∧
      manifoldProj P ∘ s =ᶠ[𝓝 (manifoldProj P x)] id := by
  let b := manifoldProj P x
  let e := FiberBundle.trivializationAt G P b
  have hb : b ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt G P b
  -- Take the section with constant group coordinate `g₀`, the coordinate of `x`.
  let g₀ : G := (e ((ManifoldTotalSpace.homeomorph G P).symm x)).snd
  let s : B → ManifoldTotalSpace G P := fun y ↦
    ManifoldTotalSpace.homeomorph G P (e.toOpenPartialHomeomorph.symm (y, g₀))
  refine ⟨s, ?_, ?_, ?_⟩
  · have hmem : (ManifoldTotalSpace.homeomorph G P).symm x ∈ e.source := e.mem_source.mpr hb
    have h1 : e ((ManifoldTotalSpace.homeomorph G P).symm x) = (b, g₀) :=
      Prod.ext (e.proj_toFun _ hmem) rfl
    have hleft : e.toOpenPartialHomeomorph.symm (e ((ManifoldTotalSpace.homeomorph G P).symm x)) =
        (ManifoldTotalSpace.homeomorph G P).symm x := e.left_inv hmem
    -- Unfold `s b`, then cancel `e` and the homeomorphism.
    change ManifoldTotalSpace.homeomorph G P (e.toOpenPartialHomeomorph.symm (b, g₀)) = x
    rw [← h1, hleft, Homeomorph.apply_symm_apply]
  · exact (TauCeti.ManifoldTotalSpace.contMDiffAt_trivializationAt_symm
      (n := ∞) (F := G) (E := P) (IB := IB) (IF := IG) b g₀).mdifferentiableAt (by simp)
  · filter_upwards [e.open_baseSet.mem_nhds hb] with y hy
    -- Unfold `π (s y)`.
    change ((ManifoldTotalSpace.homeomorph G P).symm
      (ManifoldTotalSpace.homeomorph G P (e.toOpenPartialHomeomorph.symm (y, g₀)))).proj = y
    rw [Homeomorph.symm_apply_apply]
    exact e.proj_symm_apply (e.mem_target.mpr hy)

omit [Group G] [(b : B) → MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P] [LieGroup IG ∞ G]
  [IsManifold IB ∞ B] [ContMDiffFiberBundle ∞ G P IB IG] in
/-- The differential `dπ_x : T_x P → T_{π x} B` of the projection of a smooth bundle is
surjective at every point. -/
theorem mfderiv_proj_surjective (x : ManifoldTotalSpace G P) :
    Function.Surjective (mfderiv (IB.prod IG) IB (manifoldProj P) x) := by
  obtain ⟨s, hs_x, hs_diff, hcomp_eq⟩ := exists_localSection_through (IB := IB) (IG := IG) x
  set b := manifoldProj P x
  -- Differentiating `π ∘ s = id` at `π x` gives `dπ ∘ ds = id`.
  have hhas : HasMFDerivAt IB IB (manifoldProj P ∘ s) b
      ((mfderiv (IB.prod IG) IB (manifoldProj P) (s b)).comp (mfderiv IB (IB.prod IG) s b)) :=
    (mdifferentiableAt_manifoldProj (s b)).hasMFDerivAt.comp b hs_diff.hasMFDerivAt
  have hid : HasMFDerivAt IB IB (manifoldProj P ∘ s) b
      (ContinuousLinearMap.id ℝ (TangentSpace IB b)) :=
    (hasMFDerivAt_id (I := IB) b).congr_of_eventuallyEq hcomp_eq
  have hcomp_deriv :
      (mfderiv (IB.prod IG) IB (manifoldProj P) (s b)).comp (mfderiv IB (IB.prod IG) s b) =
        ContinuousLinearMap.id ℝ (TangentSpace IB b) :=
    hasMFDerivAt_unique hhas hid
  -- Hence `dπ` is surjective at `s (π x) = x`.
  have hsurj : ∀ (y : ManifoldTotalSpace G P) (_ : y = s b),
      Function.Surjective (mfderiv (IB.prod IG) IB (manifoldProj P) y) := by
    rintro _ rfl w
    exact ⟨mfderiv IB (IB.prod IG) s b w,
      congrArg (fun f : TangentSpace IB b →L[ℝ] TangentSpace IB b ↦ f w) hcomp_deriv⟩
  exact hsurj x hs_x.symm

/-- The restriction of `dπ_x` to the horizontal subspace `H_x`, as a linear map to
`T_{π x} B`. -/
private abbrev projHorizontal (A : PrincipalConnectionForm (G := G) IB IG P)
    (x : ManifoldTotalSpace G P) :
    A.horizontalSubspace x →ₗ[ℝ] TangentSpace IB (manifoldProj P x) :=
  (mfderiv (IB.prod IG) IB (manifoldProj P) x).toLinearMap.domRestrict (A.horizontalSubspace x)

private lemma projHorizontal_injective (A : PrincipalConnectionForm (G := G) IB IG P)
    (x : ManifoldTotalSpace G P) : Function.Injective (A.projHorizontal x) :=
  fun v₁ v₂ h ↦ Subtype.ext
    (A.eq_of_proj_and_apply x h (v₁.property.trans v₂.property.symm))

private lemma projHorizontal_surjective (A : PrincipalConnectionForm (G := G) IB IG P)
    (x : ManifoldTotalSpace G P) : Function.Surjective (A.projHorizontal x) := by
  obtain ⟨_, _, _⟩ := c1Instances (G := G) IB IG P
  intro w
  -- Lift `w` to any `v` with `dπ v = w`, and take the horizontal part of `v`.
  obtain ⟨v, hv⟩ := mfderiv_proj_surjective (IB := IB) (IG := IG) x w
  refine ⟨⟨_, A.sub_fundamental_mem_horizontalSubspace x v⟩, ?_⟩
  -- Unfold the restriction of `dπ` to the horizontal subspace.
  change mfderiv (IB.prod IG) IB (manifoldProj P) x
    (v - rightFundamentalVectorField (IB.prod IG) (A.toFun x v) x) = w
  rw [map_sub, mfderiv_proj_rightFundamentalVectorField, sub_zero, hv]

/-- The linear isomorphism `H_x ≃ T_{π x} B` given by restricting `dπ_x` to the horizontal
subspace (Subsection 5.2). -/
def projHorizontalLinearEquiv (A : PrincipalConnectionForm (G := G) IB IG P)
    (x : ManifoldTotalSpace G P) :
    A.horizontalSubspace x ≃ₗ[ℝ] TangentSpace IB (manifoldProj P x) :=
  LinearEquiv.ofBijective (A.projHorizontal x)
    ⟨A.projHorizontal_injective x, A.projHorizontal_surjective x⟩

/-- The horizontal lifting map `σ_x : T_{π x} B → T_x P`, the inverse of `dπ_x` restricted to
the horizontal subspace (Subsection 5.2). -/
def horizontalLift (A : PrincipalConnectionForm (G := G) IB IG P)
    (x : ManifoldTotalSpace G P) :
    TangentSpace IB (manifoldProj P x) →ₗ[ℝ] TangentSpace (IB.prod IG) x :=
  (A.horizontalSubspace x).subtype.comp (A.projHorizontalLinearEquiv x).symm.toLinearMap

/-- Horizontal lifts are horizontal: `ω_x(σ_x w) = 0`. -/
@[simp]
theorem apply_horizontalLift (A : PrincipalConnectionForm (G := G) IB IG P)
    (x : ManifoldTotalSpace G P) (w : TangentSpace IB (manifoldProj P x)) :
    A.toFun x (A.horizontalLift x w) = 0 :=
  ((A.projHorizontalLinearEquiv x).symm w).property

/-- Horizontal lifts are lifts: `π_*(σ_x w) = w`. -/
@[simp]
theorem mfderiv_proj_horizontalLift (A : PrincipalConnectionForm (G := G) IB IG P)
    (x : ManifoldTotalSpace G P) (w : TangentSpace IB (manifoldProj P x)) :
    mfderiv (IB.prod IG) IB (manifoldProj P) x (A.horizontalLift x w) = w :=
  (A.projHorizontalLinearEquiv x).apply_symm_apply w

/-- The horizontal lift is unique: if `v ∈ T_x P` satisfies `ω_x v = 0` and `π_* v = w`, then
`v = σ_x w`. -/
theorem eq_horizontalLift_of_hor_of_proj (A : PrincipalConnectionForm (G := G) IB IG P)
    (x : ManifoldTotalSpace G P) {v : TangentSpace (IB.prod IG) x}
    {w : TangentSpace IB (manifoldProj P x)}
    (hhor : A.toFun x v = 0)
    (hproj : mfderiv (IB.prod IG) IB (manifoldProj P) x v = w) :
    v = A.horizontalLift x w :=
  A.eq_of_proj_and_apply x (hproj.trans (A.mfderiv_proj_horizontalLift x w).symm)
    (hhor.trans (A.apply_horizontalLift x w).symm)

/-- **Lemma 5.3**: the connection form is determined by the horizontal lifting map. For every
`x ∈ P` and `u ∈ T_x P`, the vector `u - σ_x(π_* u)` is vertical and
`ω_x(u) = ψ_{x*}⁻¹(u - σ_x(π_* u))`, where `ψ_{x*} : 𝔤 → V_x` is the isomorphism onto the
vertical subspace. -/
theorem eq_verticalLinearEquiv_symm_sub_horizontalLift
    (A : PrincipalConnectionForm (G := G) IB IG P)
    (x : ManifoldTotalSpace G P) (u : TangentSpace (IB.prod IG) x) :
    letI : IsManifold IB 1 B := IsManifold.of_le (WithTop.coe_le_coe.mpr le_top)
    letI : LieGroup IG 1 G := LieGroup.of_le (WithTop.coe_le_coe.mpr le_top)
    letI : ContMDiffFiberBundle 1 G P IB IG :=
      ContMDiffFiberBundle.of_le (WithTop.coe_le_coe.mpr le_top)
    A.toFun x u =
      (verticalLinearEquiv IB IG x).symm
        ⟨u - A.horizontalLift x (mfderiv (IB.prod IG) IB (manifoldProj P) x u), by
          -- Show `u - σ_x(π_* u)` is vertical.
          change mfderiv (IB.prod IG) IB (manifoldProj P) x
            (u - A.horizontalLift x (mfderiv (IB.prod IG) IB (manifoldProj P) x u)) = 0
          rw [map_sub, mfderiv_proj_horizontalLift, sub_self]⟩ := by
  obtain ⟨_, _, _⟩ := c1Instances (G := G) IB IG P
  rw [← A.apply_vertical x]
  -- Evaluate `ω_x` on `u - σ_x(π_* u)`.
  change A.toFun x u =
    A.toFun x (u - A.horizontalLift x (mfderiv (IB.prod IG) IB (manifoldProj P) x u))
  rw [map_sub, A.apply_horizontalLift, sub_zero]

/-- **Lemma C.3**: the horizontal lifting map has the elevator property
`σ_{x · g}(w) = (R_g)_*(σ_x w)` for all `x ∈ P`, `g ∈ G` and `w ∈ T_{π x} B`. -/
theorem horizontalLift_op_smul (A : PrincipalConnectionForm (G := G) IB IG P)
    (x : ManifoldTotalSpace G P) (g : G) (w : TangentSpace IB (manifoldProj P x)) :
    A.horizontalLift (op g • x) (manifoldProj_op_smul P g x ▸ w) =
      mfderiv (IB.prod IG) (IB.prod IG) (fun y : ManifoldTotalSpace G P ↦ op g • y) x
        (A.horizontalLift x w) := by
  symm
  -- By uniqueness of horizontal lifts, check that `(R_g)_*(σ_x w)` is horizontal and lifts `w`.
  refine A.eq_horizontalLift_of_hor_of_proj (op g • x) ?_ ?_
  · rw [A.equivariant, A.apply_horizontalLift, map_zero]
  · -- The chain rule for `π ∘ R_g = π`.
    have hproj_smul : (manifoldProj P ∘ fun y : ManifoldTotalSpace G P ↦ op g • y) =
        manifoldProj P := funext (manifoldProj_op_smul P g)
    have hcomp := mfderiv_comp x (mdifferentiableAt_manifoldProj (IB := IB) (IG := IG) (op g • x))
      (mdifferentiableAt_const_op_smul (IB := IB) g x)
    have hval := congrArg (fun f ↦ f (A.horizontalLift x w)) hcomp.symm
    rw [ContinuousLinearMap.comp_apply] at hval
    have h1 : ∀ (f : ManifoldTotalSpace G P → B) (hf : f = manifoldProj P)
        (hx : f x = manifoldProj P x),
        mfderiv (IB.prod IG) IB f x (A.horizontalLift x w) = hx ▸ w := by
      intro f hf hx; subst hf; exact A.mfderiv_proj_horizontalLift x w
    exact hval.trans (h1 _ hproj_smul (manifoldProj_op_smul P g x))

end PrincipalConnectionForm

end ConnectionFormBasics

/-! ### Local representatives (Propositions 5.5 and 5.6) -/

section LocalRepresentatives

variable {B G : Type*}
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup IG ∞ G]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]
  [ContMDiffFiberBundle ∞ G P IB IG]

/-- The left Maurer-Cartan form `(L_{g⁻¹})_* : T_g G → 𝔤`, the differential at `g` of left
translation by `g⁻¹`. -/
@[expose] def leftMaurerCartan (IG : ModelWithCorners ℝ EG HG) (g : G) :
    TangentSpace IG g →L[ℝ] GroupLieAlgebra IG G :=
  mfderiv IG IG (fun h : G ↦ g⁻¹ * h) g

/-- The left Maurer-Cartan form is smooth, as a map `TG → 𝔤`. -/
theorem contMDiff_leftMaurerCartan :
    ContMDiff IG.tangent 𝓘(ℝ, EG) ∞
      (fun p : TangentBundle IG G ↦ show EG from leftMaurerCartan IG p.proj p.snd) := by
  have h := contMDiff_snd.comp
    (TauCeti.contMDiff_leftTrivializationInvMap_modelSpace (I := IG) (G := G) (m := ∞) (n := ∞)
      (by simp))
  exact h

/-- `leftMaurerCartan IG g` is the derivative of left translation by `g⁻¹` at `g`. -/
private lemma hasMFDerivAt_inv_mul (g : G) :
    HasMFDerivAt IG IG (fun h : G ↦ g⁻¹ * h) g (leftMaurerCartan IG g) :=
  ((contMDiff_mul_left (I := IG) (n := ∞) (a := g⁻¹)).mdifferentiable (by simp) g).hasMFDerivAt

omit [IsManifold IB ∞ B] [ContMDiffFiberBundle ∞ G P IB IG] in
/-- The local trivialization `ψ(y, h) = s(y) · h` attached to a local section `s` is
differentiable wherever `s` is. -/
private lemma mdifferentiableAt_localTriv {s : B → ManifoldTotalSpace G P} {m : B}
    (hs : MDifferentiableAt IB (IB.prod IG) s m) (g : G) :
    MDifferentiableAt (IB.prod IG) (IB.prod IG) (fun p : B × G ↦ op p.snd • s p.fst) (m, g) :=
  ((TauCeti.PrincipalBundle.contMDiff_op_smul (n := ∞) (IB := IB) (IG := IG)
    (P := P)).mdifferentiable (by simp) (s m, g)).comp (m, g)
    ((hs.comp (m, g) mdifferentiableAt_fst).prodMk mdifferentiableAt_snd)

omit [IsManifold IB ∞ B] [ContMDiffFiberBundle ∞ G P IB IG] in
/-- The differential of the orbit map `h ↦ x · h` at `g` sends `β ∈ T_g G` to the value at
`x · g` of the fundamental vector field of `(L_{g⁻¹})_* β`. -/
theorem mfderiv_orbit_eq_fundamental (x : ManifoldTotalSpace G P) (g : G)
    (β : TangentSpace IG g) :
    mfderiv IG (IB.prod IG) (fun h : G ↦ op h • x) g β =
      rightFundamentalVectorField (IB.prod IG) (leftMaurerCartan IG g β) (op g • x) := by
  -- Factor the orbit map through left translation by `g⁻¹`: `x · h = (x · g) · (g⁻¹ h)`.
  have hfun : (fun h : G ↦ op h • x) =
      (fun k : G ↦ op k • (op g • x)) ∘ (fun h : G ↦ g⁻¹ * h) := by
    funext h
    -- Unfold the composition.
    change op h • x = op (g⁻¹ * h) • op g • x
    rw [← mul_smul, ← op_mul, mul_inv_cancel_left]
  have h1 : HasMFDerivAt IG (IB.prod IG) (fun k : G ↦ op k • (op g • x)) (g⁻¹ * g)
      (mfderiv IG (IB.prod IG) (fun k : G ↦ op k • (op g • x)) 1) := by
    rw [inv_mul_cancel]
    exact ((TauCeti.PrincipalBundle.contMDiff_orbit (n := ∞) (IB := IB) (IG := IG)
      (op g • x)).mdifferentiable (by simp) 1).hasMFDerivAt
  have hcomp : mfderiv IG (IB.prod IG) (fun h : G ↦ op h • x) g =
      (mfderiv IG (IB.prod IG) (fun k : G ↦ op k • (op g • x)) 1).comp
        (leftMaurerCartan IG g) := by
    rw [hfun]
    exact (h1.comp g (hasMFDerivAt_inv_mul g)).mfderiv
  -- The derivative at `1` of the orbit map through `x · g` is the fundamental vector field.
  rw [rightFundamentalVectorField_apply]
  exact congrArg (fun f : TangentSpace IG g →L[ℝ] TangentSpace (IB.prod IG) (op g • x) ↦
    f β) hcomp

omit [IsManifold IB ∞ B] [ContMDiffFiberBundle ∞ G P IB IG] in
/-- The base direction of Proposition 5.5: `ψ_*(α, 0) = (R_g)_*(s_* α)`. -/
private lemma mfderiv_localTriv_base {s : B → ManifoldTotalSpace G P} {m : B}
    (hs : MDifferentiableAt IB (IB.prod IG) s m) (g : G) (α : TangentSpace IB m) :
    mfderiv (IB.prod IG) (IB.prod IG) (fun p : B × G ↦ op p.snd • s p.fst) (m, g)
        (((α : EB), (0 : EG)) : TangentSpace (IB.prod IG) (m, g)) =
      mfderiv (IB.prod IG) (IB.prod IG) (fun y : ManifoldTotalSpace G P ↦ op g • y) (s m)
        (mfderiv IB (IB.prod IG) s m α) := by
  have hinj : MDifferentiableAt IB (IB.prod IG) (fun y : B ↦ (y, g)) m :=
    mdifferentiableAt_id.prodMk mdifferentiableAt_const
  -- Differentiate `ψ ∘ (y ↦ (y, g)) = R_g ∘ s` in two ways.
  have hcomp1 := mfderiv_comp m (mdifferentiableAt_localTriv hs g) hinj
  have hcomp2 := mfderiv_comp m (mdifferentiableAt_const_op_smul (IB := IB) g (s m)) hs
  have hfun : ((fun p : B × G ↦ op p.snd • s p.fst) ∘ fun y : B ↦ (y, g)) =
      (fun y : ManifoldTotalSpace G P ↦ op g • y) ∘ s := rfl
  rw [hfun] at hcomp1
  have hval := congrArg (fun f ↦ f α) (hcomp1.symm.trans hcomp2)
  have hinj_α : mfderiv IB (IB.prod IG) (fun y : B ↦ (y, g)) m α =
      (((α : EB), (0 : EG)) : TangentSpace (IB.prod IG) (m, g)) :=
    congrArg (fun f ↦ f α) ((hasMFDerivAt_id (I := IB) (x := m)).prodMk
      (hasMFDerivAt_const (I := IB) (I' := IG) g m)).mfderiv
  simpa [hinj_α] using hval

omit [IsManifold IB ∞ B] [ContMDiffFiberBundle ∞ G P IB IG] in
/-- The fibre direction of Proposition 5.5: `ψ_*(0, β)` is the fundamental vector field of
`(L_{g⁻¹})_* β`. -/
private lemma mfderiv_localTriv_fibre {s : B → ManifoldTotalSpace G P} {m : B}
    (hs : MDifferentiableAt IB (IB.prod IG) s m) (g : G) (β : TangentSpace IG g) :
    mfderiv (IB.prod IG) (IB.prod IG) (fun p : B × G ↦ op p.snd • s p.fst) (m, g)
        (((0 : EB), (β : EG)) : TangentSpace (IB.prod IG) (m, g)) =
      rightFundamentalVectorField (IB.prod IG) (leftMaurerCartan IG g β) (op g • s m) := by
  have hinj : MDifferentiableAt IG (IB.prod IG) (fun h : G ↦ (m, h)) g :=
    mdifferentiableAt_const.prodMk mdifferentiableAt_id
  -- Differentiate `ψ ∘ (h ↦ (m, h))`, the orbit map through `s m`.
  have hcomp1 := mfderiv_comp g (mdifferentiableAt_localTriv hs g) hinj
  have hval := congrArg (fun f ↦ f β) hcomp1.symm
  have hinj_β : mfderiv IG (IB.prod IG) (fun h : G ↦ (m, h)) g β =
      (((0 : EB), (β : EG)) : TangentSpace (IB.prod IG) (m, g)) :=
    congrArg (fun f ↦ f β) ((hasMFDerivAt_const (I := IG) (I' := IB) m g).prodMk
      (hasMFDerivAt_id (I := IG) (x := g))).mfderiv
  simpa [hinj_β] using hval.trans (mfderiv_orbit_eq_fundamental (s m) g β)

/-- **Proposition 5.5**: let `s` be a local section, differentiable at `m`, and let
`ψ(y, h) = s(y) · h` be the associated local trivialization. For `(α, β) ∈ T_m B ⊕ T_g G`,
`(ψ^* ω)_{(m, g)}(α, β) = Ad(g⁻¹)((s^* ω)_m α) + (L_{g⁻¹})_* β`. -/
theorem pullback_localTriv_connectionForm (A : PrincipalConnectionForm (G := G) IB IG P)
    (s : B → ManifoldTotalSpace G P) {m : B} (hs : MDifferentiableAt IB (IB.prod IG) s m)
    (g : G) (α : TangentSpace IB m) (β : TangentSpace IG g) :
    A.toFun (op g • s m)
        (mfderiv (IB.prod IG) (IB.prod IG)
          (fun p : B × G ↦ op p.snd • s p.fst) (m, g) (α, β)) =
      adjointContinuousLinearMap (I := IG) g⁻¹
        (A.toFun (s m) (mfderiv IB (IB.prod IG) s m α)) +
        leftMaurerCartan IG g β := by
  let vα : TangentSpace (IB.prod IG) (m, g) := ((α : EB), (0 : EG))
  let vβ : TangentSpace (IB.prod IG) (m, g) := ((0 : EB), (β : EG))
  have hsplit : (((α : EB), (β : EG)) : TangentSpace (IB.prod IG) (m, g)) = vα + vβ :=
    Prod.ext (add_zero (α : EB)).symm (zero_add (β : EG)).symm
  -- Split `(α, β) = (α, 0) + (0, β)` and treat the two directions separately.
  change A.toFun (op g • s m)
      (mfderiv (IB.prod IG) (IB.prod IG) (fun p : B × G ↦ op p.snd • s p.fst) (m, g)
        (((α : EB), (β : EG)) : TangentSpace (IB.prod IG) (m, g))) = _
  rw [hsplit, map_add, map_add, mfderiv_localTriv_base hs g α, mfderiv_localTriv_fibre hs g β,
    A.equivariant, A.reproduces_fundamental]

omit [PrincipalBundle G P] in
/-- **Proposition 5.6**, first part: the difference `ω' - ω` of two connection forms vanishes
on fundamental vector fields, hence on all vertical vectors. -/
theorem connectionForm_sub_vertical_eq_zero (A A' : PrincipalConnectionForm (G := G) IB IG P)
    (x : ManifoldTotalSpace G P) (ξ : GroupLieAlgebra IG G) :
    (A'.toFun x - A.toFun x) (rightFundamentalVectorField (IB.prod IG) ξ x) = 0 := by
  simp [A'.reproduces_fundamental, A.reproduces_fundamental]

omit [PrincipalBundle G P] in
/-- **Proposition 5.6**, second part: the difference of two connection forms is equivariant,
`R_g^*(ω' - ω) = Ad(g⁻¹)(ω' - ω)`. -/
theorem connectionForm_sub_equivariant (A A' : PrincipalConnectionForm (G := G) IB IG P)
    (x : ManifoldTotalSpace G P) (g : G) (v : TangentSpace (IB.prod IG) x) :
    (A'.toFun (op g • x) - A.toFun (op g • x))
        (mfderiv (IB.prod IG) (IB.prod IG) (fun y : ManifoldTotalSpace G P ↦ op g • y) x v) =
      adjointContinuousLinearMap (I := IG) g⁻¹ ((A'.toFun x - A.toFun x) v) := by
  simp [A'.equivariant, A.equivariant, map_sub]

/-- The local representative of a connection form `ω` in the section `s₂ = s₁ · g`:
`(s₂^* ω)_m = Ad(g(m)⁻¹)((s₁^* ω)_m) + g^* θ`, where `θ` is the left Maurer-Cartan form. This
is Proposition 5.5 applied along the graph of `g`. -/
private lemma localRepresentative_changeOfSection
    (A : PrincipalConnectionForm (G := G) IB IG P)
    (s₁ s₂ : B → ManifoldTotalSpace G P) (g : B → G) {m : B}
    (hs₁ : MDifferentiableAt IB (IB.prod IG) s₁ m) (hg : MDifferentiableAt IB IG g m)
    (hrel : s₂ =ᶠ[𝓝 m] fun y ↦ op (g y) • s₁ y) (α : TangentSpace IB m) :
    A.toFun (s₂ m) (mfderiv IB (IB.prod IG) s₂ m α) =
      adjointContinuousLinearMap (I := IG) (g m)⁻¹
        (A.toFun (s₁ m) (mfderiv IB (IB.prod IG) s₁ m α)) +
      leftMaurerCartan IG (g m) (mfderiv IB IG g m α) := by
  have hm : s₂ m = op (g m) • s₁ m := hrel.self_of_nhds
  let ψ : B × G → ManifoldTotalSpace G P := fun p ↦ op p.snd • s₁ p.fst
  have hpair_diff : MDifferentiableAt IB (IB.prod IG) (fun y : B ↦ (y, g y)) m :=
    mdifferentiableAt_id.prodMk hg
  -- Near `m`, `s₂ = ψ ∘ (y ↦ (y, g y))`, so `ds₂(α) = ψ_*(α, dg(α))`.
  have hds₂ : mfderiv IB (IB.prod IG) s₂ m α =
      tangentSpaceCast (IB.prod IG) (op (g m) • s₁ m) (s₂ m)
        (mfderiv (IB.prod IG) (IB.prod IG) ψ (m, g m)
          ((α, mfderiv IB IG g m α) : TangentSpace (IB.prod IG) (m, g m))) := by
    have hcomp := ((mdifferentiableAt_localTriv hs₁ (g m)).hasMFDerivAt.comp m
      hpair_diff.hasMFDerivAt).congr_of_eventuallyEq hrel
    have hval := congrArg (fun f ↦ f α) hcomp.mfderiv
    have hpair_α : mfderiv IB (IB.prod IG) (fun y : B ↦ (y, g y)) m α =
        ((α, mfderiv IB IG g m α) : TangentSpace (IB.prod IG) (m, g m)) :=
      congrArg (fun f ↦ f α) ((hasMFDerivAt_id (I := IB) (x := m)).prodMk hg.hasMFDerivAt).mfderiv
    simpa [hpair_α] using hval
  have hcast : ∀ (y : ManifoldTotalSpace G P) (_ : y = op (g m) • s₁ m)
      (w : TangentSpace (IB.prod IG) (op (g m) • s₁ m)),
      A.toFun y (tangentSpaceCast (IB.prod IG) (op (g m) • s₁ m) y w) =
        A.toFun (op (g m) • s₁ m) w := by
    rintro _ rfl w; rfl
  rw [hds₂, hcast (s₂ m) hm]
  exact pullback_localTriv_connectionForm A s₁ hs₁ (g m) α (mfderiv IB IG g m α)

/-- **Proposition 5.6**, third part: the local representatives of the difference `ω' - ω` of
two connection forms transform tensorially. If the local sections `s₁` and `s₂` are related
near `m` by `s₂(y) = s₁(y) · g(y)`, then
`s₂^*(ω' - ω)_m = Ad(g(m)⁻¹)(s₁^*(ω' - ω)_m)`,
which for a matrix group reads `g(m)⁻¹ A(m) g(m)`.

The thesis prints this formula as `g(m) A(m) g(m)⁻¹ = Ad(g(m)) A(m)`, with the inverse on the
wrong side (and writes `ω - ω` for `ω - ω'`). The law stated here is the one that follows from
the equivariance `R_g^*(ω' - ω) = Ad(g⁻¹)(ω' - ω)` used in the thesis's own proof; the README
gives a counterexample to the printed formula. -/
theorem connectionForm_sub_changeOfSection (A A' : PrincipalConnectionForm (G := G) IB IG P)
    (s₁ s₂ : B → ManifoldTotalSpace G P) (g : B → G) {m : B}
    (hs₁ : MDifferentiableAt IB (IB.prod IG) s₁ m) (hg : MDifferentiableAt IB IG g m)
    (hrel : s₂ =ᶠ[𝓝 m] fun y ↦ op (g y) • s₁ y) (α : TangentSpace IB m) :
    (A'.toFun (s₂ m) - A.toFun (s₂ m)) (mfderiv IB (IB.prod IG) s₂ m α) =
      adjointContinuousLinearMap (I := IG) (g m)⁻¹
        ((A'.toFun (s₁ m) - A.toFun (s₁ m)) (mfderiv IB (IB.prod IG) s₁ m α)) := by
  -- The inhomogeneous Maurer-Cartan terms of the two local representatives cancel.
  rw [sub_apply, sub_apply,
    localRepresentative_changeOfSection A' s₁ s₂ g hs₁ hg hrel,
    localRepresentative_changeOfSection A s₁ s₂ g hs₁ hg hrel, add_sub_add_right_eq_sub,
    ← map_sub]

/-- The Maurer-Cartan form inverts the differential of left translation:
`θ_g((L_g)_* ξ) = ξ`. -/
private lemma leftMaurerCartan_mfderiv_mul_left (g : G) (ξ : GroupLieAlgebra IG G) :
    leftMaurerCartan IG g (mfderiv IG IG (fun h : G ↦ g * h) 1 ξ) = ξ := by
  have hinv : HasMFDerivAt IG IG (fun h : G ↦ g⁻¹ * h) (g * 1) (leftMaurerCartan IG g) := by
    rw [mul_one]
    exact hasMFDerivAt_inv_mul g
  have hmul : HasMFDerivAt IG IG (fun h : G ↦ g * h) 1 (mfderiv IG IG (fun h : G ↦ g * h) 1) :=
    ((contMDiff_mul_left (I := IG) (n := ∞) (a := g)).mdifferentiable (by simp) 1).hasMFDerivAt
  have hid : ((fun h : G ↦ g⁻¹ * h) ∘ fun h : G ↦ g * h) = id := by funext h; simp
  have hcomp := hinv.comp (1 : G) hmul
  rw [hid] at hcomp
  exact congrArg (fun f ↦ f ξ) (hcomp.mfderiv.symm.trans (mfderiv_id (I := IG) (x := (1 : G))))

/-- Right translation acts on the Maurer-Cartan form through the adjoint representation:
`θ_{gk}((R_k)_* w) = Ad(k⁻¹)(θ_g w)`. -/
private lemma leftMaurerCartan_mfderiv_mul_right (g k : G) (w : TangentSpace IG g) :
    leftMaurerCartan IG (g * k) (mfderiv IG IG (fun h : G ↦ h * k) g w) =
      adjointContinuousLinearMap (I := IG) k⁻¹ (leftMaurerCartan IG g w) := by
  have : LieGroup IG 1 G := LieGroup.of_le one_le_infty
  -- Both sides differentiate `h ↦ k⁻¹ (g⁻¹ h) k` at `g`, factored in two ways.
  have hfun : ((fun h : G ↦ (g * k)⁻¹ * h) ∘ fun h : G ↦ h * k) =
      (conjDiffeomorph (I := IG) (n := 1) k⁻¹) ∘ (fun h : G ↦ g⁻¹ * h) := by
    funext h; simp [conjDiffeomorph_apply, mul_assoc]
  have hmulR : HasMFDerivAt IG IG (fun h : G ↦ h * k) g (mfderiv IG IG (fun h : G ↦ h * k) g) :=
    ((contMDiff_mul_right (I := IG) (n := ∞) (a := k)).mdifferentiable (by simp) g).hasMFDerivAt
  have hconj : HasMFDerivAt IG IG (conjDiffeomorph (I := IG) (n := 1) k⁻¹) (g⁻¹ * g)
      (mfderiv IG IG (conjDiffeomorph (I := IG) (n := 1) k⁻¹) 1) := by
    rw [inv_mul_cancel]
    exact ((conjDiffeomorph (I := IG) (n := 1) k⁻¹).contMDiff.mdifferentiable
      one_ne_zero 1).hasMFDerivAt
  have hL := (hasMFDerivAt_inv_mul (IG := IG) (g * k)).comp g hmulR
  have hR := hconj.comp g (hasMFDerivAt_inv_mul g)
  rw [hfun] at hL
  rw [adjointContinuousLinearMap_apply]
  exact congrArg (fun f ↦ f w) (hL.mfderiv.symm.trans hR.mfderiv)

end LocalRepresentatives

/-! ### Flat local connection forms

A local trivialization `e` of `P` has a group coordinate `e₂ : π⁻¹(U) → G`, and
`A^e = e₂^* θ` is a connection form on `π⁻¹(U)`, where `θ` is the left Maurer-Cartan form. These
are the local pieces patched together in the proof of Proposition 5.2. -/

section FlatLocalForm

variable {B G : Type*}
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup IG ∞ G]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]
  [ContMDiffFiberBundle ∞ G P IB IG]

/-- The group coordinate `e₂ : P → G` of a local trivialization `e`. -/
private def fibreCoord (e : Trivialization G (π G P)) (y : ManifoldTotalSpace G P) : G :=
  (e ((ManifoldTotalSpace.homeomorph G P).symm y)).snd

/-- The group coordinate of an equivariant trivialization is equivariant:
`e₂(x · k) = e₂(x) k` over the base set of `e`. -/
private lemma fibreCoord_op_smul (e : Trivialization G (π G P)) [MemTrivializationAtlas e]
    {x : ManifoldTotalSpace G P} (hx : manifoldProj P x ∈ e.baseSet) (k : G) :
    fibreCoord e (op k • x) = fibreCoord e x * k := by
  -- Unfold the group coordinate.
  change (e ((ManifoldTotalSpace.homeomorph G P).symm (op k • x))).snd = _
  rw [ManifoldTotalSpace.homeomorph_symm_smul]
  exact e.snd_apply_smul hx ((ManifoldTotalSpace.homeomorph G P).symm x).snd k

omit [Group G] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P] in
/-- The part of the total space lying over the base set of a trivialization is open. -/
private lemma isOpen_preimage_baseSet (e : Trivialization G (π G P)) :
    IsOpen ((manifoldProj P : ManifoldTotalSpace G P → B) ⁻¹' e.baseSet) :=
  e.open_baseSet.preimage
    ((FiberBundle.continuous_proj G P).comp (ManifoldTotalSpace.homeomorph G P).symm.continuous)

omit [IsManifold IB ∞ B] [Group G] [LieGroup IG ∞ G] [∀ b, MulAction Gᵐᵒᵖ (P b)]
  [PrincipalBundle G P] in
/-- The group coordinate of a trivialization in the atlas is smooth over its base set. -/
private lemma contMDiffAt_fibreCoord (e : Trivialization G (π G P)) [MemTrivializationAtlas e]
    {x : ManifoldTotalSpace G P} (hx : manifoldProj P x ∈ e.baseSet) :
    ContMDiffAt (IB.prod IG) IG ∞ (fibreCoord e) x :=
  (TauCeti.ManifoldTotalSpace.contMDiffOn_trivialization_snd_comp (n := ∞) (F := G) (E := P)
    (IB := IB) (IF := IG) e contMDiffOn_id (fun _ hy ↦ hy)).contMDiffAt
    ((isOpen_preimage_baseSet e).mem_nhds hx)

omit [IsManifold IB ∞ B] [Group G] [LieGroup IG ∞ G] [∀ b, MulAction Gᵐᵒᵖ (P b)]
  [PrincipalBundle G P] in
/-- The group coordinate of a trivialization in the atlas is differentiable over its base
set. -/
private lemma mdifferentiableAt_fibreCoord (e : Trivialization G (π G P))
    [MemTrivializationAtlas e] {x : ManifoldTotalSpace G P} (hx : manifoldProj P x ∈ e.baseSet) :
    MDifferentiableAt (IB.prod IG) IG (fibreCoord e) x :=
  (contMDiffAt_fibreCoord (IB := IB) (IG := IG) e hx).mdifferentiableAt (by simp)

/-- The flat local connection form of a trivialization `e`, defined at points `x` over the base
set of `e` by `A^e_x(v) = (L_{g⁻¹})_* (d(e₂)_x v)` with `g = e₂(x)`. -/
private def flatTrivForm (e : Trivialization G (π G P)) (x : ManifoldTotalSpace G P) :
    TangentSpace (IB.prod IG) x →L[ℝ] GroupLieAlgebra IG G :=
  (leftMaurerCartan IG (fibreCoord e x)).comp (mfderiv (IB.prod IG) IG (fibreCoord e) x)

omit [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P] in
/-- The flat local form `A^e` is smooth over the base set of `e`. -/
private lemma flatTrivForm_contMDiffAt (e : Trivialization G (π G P)) [MemTrivializationAtlas e]
    {v₀ : TangentBundle (IB.prod IG) (ManifoldTotalSpace G P)}
    (hv₀ : manifoldProj P v₀.proj ∈ e.baseSet) :
    ContMDiffAt (IB.prod IG).tangent 𝓘(ℝ, EG) ∞
      (fun v : TangentBundle (IB.prod IG) (ManifoldTotalSpace G P) ↦
        show EG from flatTrivForm (IB := IB) (IG := IG) e v.proj v.snd) v₀ := by
  obtain ⟨_, _, _⟩ := c1Instances (G := G) IB IG P
  have htan : ContMDiffAt (IB.prod IG).tangent IG.tangent ∞
      (tangentMap (IB.prod IG) IG (fibreCoord e)) v₀ :=
    (contMDiffAt_fibreCoord (IB := IB) (IG := IG) e hv₀).contMDiffAt_tangentMap (by simp)
  exact (contMDiff_leftMaurerCartan (IG := IG) (G := G)
    (tangentMap (IB.prod IG) IG (fibreCoord e) v₀)).comp v₀ htan

/-- The flat local form `A^e` reproduces the generators of fundamental vector fields. -/
private lemma flatTrivForm_fundamental (e : Trivialization G (π G P)) [MemTrivializationAtlas e]
    {x : ManifoldTotalSpace G P} (hx : manifoldProj P x ∈ e.baseSet)
    (ξ : GroupLieAlgebra IG G) :
    flatTrivForm (IB := IB) (IG := IG) e x (rightFundamentalVectorField (IB.prod IG) ξ x) = ξ := by
  obtain ⟨_, _, _⟩ := c1Instances (G := G) IB IG P
  -- Along the orbit through `x` the group coordinate is left translation by `e₂(x)`.
  have hfun : fibreCoord e ∘ (fun h : G ↦ op h • x) = fun h : G ↦ fibreCoord e x * h :=
    funext fun h ↦ fibreCoord_op_smul e hx h
  have h1 : HasMFDerivAt (IB.prod IG) IG (fibreCoord e) (op (1 : G) • x)
      (mfderiv (IB.prod IG) IG (fibreCoord e) x) := by
    rw [op_one, one_smul]
    exact (mdifferentiableAt_fibreCoord (IB := IB) (IG := IG) e hx).hasMFDerivAt
  have h2 := h1.comp (1 : G) (TauCeti.PrincipalBundle.mdifferentiableAt_orbit (n := ∞)
    (IB := IB) (IG := IG) (by simp) x 1).hasMFDerivAt
  rw [hfun] at h2
  have hval := congrArg (fun f ↦ f ξ) h2.mfderiv
  -- Unfold `flatTrivForm` as `leftMaurerCartan IG g ∘ d(e₂)_x`.
  change leftMaurerCartan IG (fibreCoord e x) (mfderiv (IB.prod IG) IG (fibreCoord e) x
    (rightFundamentalVectorField (IB.prod IG) ξ x)) = ξ
  rw [rightFundamentalVectorField_apply]
  exact (congrArg (leftMaurerCartan IG (fibreCoord e x)) hval).symm.trans
    (leftMaurerCartan_mfderiv_mul_left (fibreCoord e x) ξ)

/-- The flat local form `A^e` is equivariant: `R_k^* A^e = Ad(k⁻¹) A^e`. -/
private lemma flatTrivForm_equivariant (e : Trivialization G (π G P)) [MemTrivializationAtlas e]
    {x : ManifoldTotalSpace G P} (hx : manifoldProj P x ∈ e.baseSet) (k : G)
    (v : TangentSpace (IB.prod IG) x) :
    flatTrivForm (IB := IB) (IG := IG) e (op k • x)
        (mfderiv (IB.prod IG) (IB.prod IG) (fun y : ManifoldTotalSpace G P ↦ op k • y) x v) =
      adjointContinuousLinearMap (I := IG) k⁻¹ (flatTrivForm (IB := IB) (IG := IG) e x v) := by
  obtain ⟨_, _, _⟩ := c1Instances (G := G) IB IG P
  let g := fibreCoord e x
  have hxk : manifoldProj P (op k • x) ∈ e.baseSet := by rwa [manifoldProj_op_smul]
  -- Differentiate `e₂ ∘ R_k = (· * k) ∘ e₂` at `x` in two ways.
  have he₂_eq : fibreCoord e ∘ (fun y : ManifoldTotalSpace G P ↦ op k • y) =ᶠ[𝓝 x]
      (fun h : G ↦ h * k) ∘ fibreCoord e := by
    filter_upwards [(isOpen_preimage_baseSet e).mem_nhds hx] with y hy
    exact fibreCoord_op_smul e hy k
  have hmulR : MDifferentiableAt IG IG (fun h : G ↦ h * k) g :=
    (contMDiff_mul_right (I := IG) (n := ∞) (a := k)).mdifferentiable (by simp) g
  have hL := (mdifferentiableAt_fibreCoord (IB := IB) (IG := IG) e hxk).hasMFDerivAt.comp x
    (mdifferentiableAt_const_op_smul (IB := IB) k x).hasMFDerivAt
  have hR := (hmulR.hasMFDerivAt.comp x
    (mdifferentiableAt_fibreCoord (IB := IB) (IG := IG) e hx).hasMFDerivAt).congr_of_eventuallyEq
    he₂_eq
  have h1 := congrArg (fun f ↦ f v) (hL.mfderiv.symm.trans hR.mfderiv)
  -- Unfold `flatTrivForm` on both sides.
  change leftMaurerCartan IG (fibreCoord e (op k • x))
      (mfderiv (IB.prod IG) IG (fibreCoord e) (op k • x)
        (mfderiv (IB.prod IG) (IB.prod IG) (fun y : ManifoldTotalSpace G P ↦ op k • y) x v)) =
    adjointContinuousLinearMap (I := IG) k⁻¹
      (leftMaurerCartan IG g (mfderiv (IB.prod IG) IG (fibreCoord e) x v))
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe] at h1
  dsimp only [Function.comp_apply] at h1
  rw [h1]
  have hcast : ∀ (y : G) (_ : y = g * k) (z : TangentSpace IG (g * k)),
      leftMaurerCartan IG y (tangentSpaceCast IG (g * k) y z) =
        leftMaurerCartan IG (g * k) z := by
    rintro _ rfl z; rfl
  rw [hcast (fibreCoord e (op k • x)) (fibreCoord_op_smul e hx k)]
  exact leftMaurerCartan_mfderiv_mul_right g k (mfderiv (IB.prod IG) IG (fibreCoord e) x v)

/-! ### Patching flat local forms

The form `∑ᵢ fᵢ(π x) • A^{eᵢ}_x` is a connection form on all of `P` whenever `(fᵢ)` is a
partition of unity on the base subordinate to the base sets of the trivializations `eᵢ`. -/

/-- The form `∑ᵢ fᵢ(π x) • A^{eᵢ}_x` obtained by patching the flat local forms of the preferred
trivializations `eᵢ` with a partition of unity `(fᵢ)` on the base. -/
private def patchedForm (f : SmoothPartitionOfUnity B IB B Set.univ)
    (x : ManifoldTotalSpace G P) : TangentSpace (IB.prod IG) x →L[ℝ] GroupLieAlgebra IG G :=
  ∑ᶠ i, f i (manifoldProj P x) •
    flatTrivForm (IB := IB) (IG := IG) (trivializationAt G P i) x

omit [IsManifold IB ∞ B] [LieGroup IG ∞ G] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]
  [ContMDiffFiberBundle ∞ G P IB IG] in
/-- The patched form is evaluated termwise. -/
private lemma patchedForm_apply (f : SmoothPartitionOfUnity B IB B Set.univ)
    (x : ManifoldTotalSpace G P) (v : TangentSpace (IB.prod IG) x) :
    patchedForm (IG := IG) f x v =
      ∑ᶠ i, f i (manifoldProj P x) •
        flatTrivForm (IB := IB) (IG := IG) (trivializationAt G P i) x v := by
  have hfin : (Function.support fun i ↦ f i (manifoldProj P x) •
      flatTrivForm (IB := IB) (IG := IG) (trivializationAt G P i) x).Finite := by
    refine (f.locallyFinite.point_finite (manifoldProj P x)).subset fun i hi ↦ ?_
    simp only [Function.mem_support] at hi ⊢
    intro hf0
    exact hi (by simp [hf0])
  exact map_finsum (AddMonoidHom.mk'
    (fun L : TangentSpace (IB.prod IG) x →L[ℝ] GroupLieAlgebra IG G ↦ L v)
    (fun _ _ ↦ rfl)) hfin

omit [IsManifold IB ∞ B] in
/-- A function of a subordinate partition of unity vanishes outside its open set. -/
private lemma weight_eq_zero {f : SmoothPartitionOfUnity B IB B Set.univ} {U : B → Set B}
    (hf_sub : f.IsSubordinate U) {i b : B} (hb : b ∉ U i) : f i b = 0 := by
  by_contra hne
  exact hb (hf_sub i (subset_closure hne))

omit [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P] in
/-- Each weighted flat local form `fᵢ(π x) • A^{eᵢ}_x` is smooth on all of `TP`, since `fᵢ`
vanishes near every point outside the base set of `eᵢ`. -/
private lemma weighted_flatTrivForm_contMDiff
    (f : SmoothPartitionOfUnity B IB B Set.univ)
    (hf_sub : f.IsSubordinate fun b ↦ (trivializationAt G P b).baseSet)
    (i : B) :
    ContMDiff (IB.prod IG).tangent 𝓘(ℝ, EG) ∞
      (fun v : TangentBundle (IB.prod IG) (ManifoldTotalSpace G P) ↦
        (f i (manifoldProj P v.proj)) •
          show EG from flatTrivForm (IB := IB) (IG := IG)
            (trivializationAt G P i) v.proj v.snd) := by
  obtain ⟨_, _, _⟩ := c1Instances (G := G) IB IG P
  have hproj_smooth : ContMDiff (IB.prod IG).tangent IB ∞
      (fun v : TangentBundle (IB.prod IG) (ManifoldTotalSpace G P) ↦ manifoldProj P v.proj) :=
    (TauCeti.ManifoldTotalSpace.contMDiff_proj (n := ∞) (F := G) (E := P) (IB := IB)
      (IF := IG)).comp (contMDiff_proj (TangentSpace (IB.prod IG)))
  intro v₀
  by_cases hmem : manifoldProj P v₀.proj ∈ (trivializationAt G P i).baseSet
  · exact ((f i).contMDiff.comp hproj_smooth v₀).smul
      (flatTrivForm_contMDiffAt (IB := IB) (IG := IG) _ hmem)
  · have hnot : manifoldProj P v₀.proj ∉ tsupport (f i) := fun h ↦ hmem (hf_sub i h)
    have hopen : IsOpen ((fun v : TangentBundle (IB.prod IG) (ManifoldTotalSpace G P) ↦
        manifoldProj P v.proj) ⁻¹' (tsupport (f i))ᶜ) :=
      (isClosed_tsupport _).isOpen_compl.preimage hproj_smooth.continuous
    refine (contMDiffAt_const (c := (0 : EG))).congr_of_eventuallyEq ?_
    filter_upwards [hopen.mem_nhds hnot] with v hv
    have hf0 : f i (manifoldProj P v.proj) = 0 := image_eq_zero_of_notMem_tsupport hv
    rw [hf0, zero_smul]

omit [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P] in
/-- The patched form is smooth: near each point it is a finite sum of smooth weighted flat
local forms. -/
private lemma patchedForm_contMDiff (f : SmoothPartitionOfUnity B IB B Set.univ)
    (hf_sub : f.IsSubordinate fun b ↦ (trivializationAt G P b).baseSet) :
    ContMDiff (IB.prod IG).tangent 𝓘(ℝ, EG) ∞
      (fun v : TangentBundle (IB.prod IG) (ManifoldTotalSpace G P) ↦
        show EG from patchedForm (IG := IG) f v.proj v.snd) := by
  obtain ⟨_, _, _⟩ := c1Instances (G := G) IB IG P
  intro v₀
  have hproj_cont : Continuous (fun v : TangentBundle (IB.prod IG) (ManifoldTotalSpace G P) ↦
      manifoldProj P v.proj) :=
    (TauCeti.ManifoldTotalSpace.contMDiff_proj (n := ∞) (F := G) (E := P) (IB := IB)
      (IF := IG)).continuous.comp
      (FiberBundle.continuous_proj (EB × EG) (TangentSpace (IB.prod IG)))
  obtain ⟨V, hV_nhds, hV_fin⟩ := f.locallyFinite (manifoldProj P v₀.proj)
  have hsum_smooth : ContMDiffAt (IB.prod IG).tangent 𝓘(ℝ, EG) ∞
      (fun v : TangentBundle (IB.prod IG) (ManifoldTotalSpace G P) ↦
        ∑ i ∈ hV_fin.toFinset, (f i (manifoldProj P v.proj)) •
          show EG from
            flatTrivForm (IB := IB) (IG := IG) (trivializationAt G P i) v.proj v.snd) v₀ :=
    ContMDiffAt.sum fun i _ ↦ weighted_flatTrivForm_contMDiff f hf_sub i v₀
  refine hsum_smooth.congr_of_eventuallyEq ?_
  filter_upwards [hproj_cont.continuousAt.preimage_mem_nhds hV_nhds] with v hv
  rw [patchedForm_apply f v.proj v.snd]
  refine finsum_eq_sum_of_support_subset _ fun i hi ↦ ?_
  rw [Finset.mem_coe, Set.Finite.mem_toFinset]
  refine ⟨manifoldProj P v.proj, ?_, hv⟩
  intro hf0
  exact hi (by simp only [hf0, zero_smul]; rfl)

/-- The patched form reproduces the generators of fundamental vector fields, because each
flat local form does and the weights sum to `1`. -/
private lemma patchedForm_fundamental (f : SmoothPartitionOfUnity B IB B Set.univ)
    (hf_sub : f.IsSubordinate fun b ↦ (trivializationAt G P b).baseSet)
    (x : ManifoldTotalSpace G P) (ξ : GroupLieAlgebra IG G) :
    patchedForm (IG := IG) f x (rightFundamentalVectorField (IB.prod IG) ξ x) = ξ := by
  have hterm : ∀ i, f i (manifoldProj P x) •
      flatTrivForm (IB := IB) (IG := IG) (trivializationAt G P i) x
        (rightFundamentalVectorField (IB.prod IG) ξ x) = f i (manifoldProj P x) • ξ := by
    intro i
    by_cases hmem : manifoldProj P x ∈ (trivializationAt G P i).baseSet
    · rw [flatTrivForm_fundamental _ hmem]
    · rw [weight_eq_zero hf_sub hmem, zero_smul, zero_smul]
  have hsmul_sum : (∑ᶠ i, f i (manifoldProj P x) • ξ) = (∑ᶠ i, f i (manifoldProj P x)) • ξ :=
    (map_finsum (AddMonoidHom.mk' (fun c : ℝ ↦ c • ξ) (fun a b ↦ add_smul a b ξ))
      (f.locallyFinite.point_finite (manifoldProj P x))).symm
  rw [patchedForm_apply, finsum_congr hterm, hsmul_sum, f.sum_eq_one (Set.mem_univ _), one_smul]

/-- The patched form is equivariant, because each flat local form is and the weights are
constant along the fibres. -/
private lemma patchedForm_equivariant (f : SmoothPartitionOfUnity B IB B Set.univ)
    (hf_sub : f.IsSubordinate fun b ↦ (trivializationAt G P b).baseSet)
    (x : ManifoldTotalSpace G P) (k : G) (v : TangentSpace (IB.prod IG) x) :
    patchedForm (IG := IG) f (op k • x)
        (mfderiv (IB.prod IG) (IB.prod IG) (fun y : ManifoldTotalSpace G P ↦ op k • y) x v) =
      adjointContinuousLinearMap (I := IG) k⁻¹ (patchedForm (IG := IG) f x v) := by
  have hfin : (Function.support fun i ↦ f i (manifoldProj P x) •
      flatTrivForm (IB := IB) (IG := IG) (trivializationAt G P i) x v).Finite := by
    refine (f.locallyFinite.point_finite (manifoldProj P x)).subset fun i hi ↦ ?_
    simp only [Function.mem_support] at hi ⊢
    intro hf0
    exact hi (by simp [hf0])
  rw [patchedForm_apply, patchedForm_apply,
    map_finsum (adjointContinuousLinearMap (I := IG) k⁻¹) hfin]
  refine finsum_congr fun i ↦ ?_
  rw [manifoldProj_op_smul, map_smul]
  by_cases hmem : manifoldProj P x ∈ (trivializationAt G P i).baseSet
  · rw [flatTrivForm_equivariant _ hmem k v]
  · rw [weight_eq_zero hf_sub hmem, zero_smul, zero_smul]

end FlatLocalForm

/-! ### Existence of connections (Lemma C.1, Proposition 5.2 and its Corollaries) -/

section Existence

variable {B G : Type*}
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B] [T2Space B] [SigmaCompactSpace B]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup IG ∞ G]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]
  [ContMDiffFiberBundle ∞ G P IB IG]

/-- **Lemma C.1**: every open cover `(U_i)` of a Hausdorff `σ`-compact finite-dimensional smooth
manifold `B` admits a smooth partition of unity subordinate to `(U_i)`. -/
theorem exists_smoothPartitionOfUnity {ι : Type*} (U : ι → Set B)
    (hU_open : ∀ i, IsOpen (U i)) (hU_cover : (Set.univ : Set B) ⊆ ⋃ i, U i) :
    ∃ f : SmoothPartitionOfUnity ι IB B Set.univ, f.IsSubordinate U :=
  SmoothPartitionOfUnity.exists_isSubordinate IB isClosed_univ U hU_open hU_cover

/-- **Proposition 5.2** (proved in Subsection C.1): every smooth principal `G`-bundle `P → B`
over a Hausdorff `σ`-compact finite-dimensional smooth manifold `B` admits a smooth connection
form. The proof patches the flat connection forms of local trivializations together with a
smooth partition of unity (Lemma C.1). -/
theorem exists_principalConnectionForm :
    Nonempty (PrincipalConnectionForm (G := G) IB IG P) := by
  obtain ⟨f, hf_sub⟩ := exists_smoothPartitionOfUnity (IB := IB)
    (fun b ↦ (trivializationAt G P b).baseSet) (fun b ↦ (trivializationAt G P b).open_baseSet)
    (fun b _ ↦ Set.mem_iUnion.mpr ⟨b, FiberBundle.mem_baseSet_trivializationAt G P b⟩)
  exact ⟨{
    toFun := patchedForm f
    contMDiff_toFun := patchedForm_contMDiff f hf_sub
    reproduces_fundamental := patchedForm_fundamental f hf_sub
    equivariant := patchedForm_equivariant f hf_sub }⟩

section FrameBundleCorollaries

open scoped Matrix.Norms.Operator Papers.arxiv_math_ph_0106007
attribute [local instance] Matrix.linftyOpTopologicalSpace

/- The base manifold `B`, a Hausdorff `σ`-compact finite-dimensional smooth manifold, is the
section variable of `Existence`. -/

/-- **First Corollary to Proposition 5.2**: the linear frame bundle `LinearFrame IB n B` of a
Hausdorff `σ`-compact `n`-dimensional smooth manifold `B` admits a smooth principal
`GL(n, ℝ)`-connection form. -/
theorem exists_frameBundle_connectionForm {n : ℕ} [Fact (Module.finrank ℝ EB = n)] :
    Nonempty (PrincipalConnectionForm (G := Matrix.GeneralLinearGroup (Fin n) ℝ)
      IB 𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ) (LinearFrame IB n B)) :=
  exists_principalConnectionForm

/-- **Second Corollary to Proposition 5.2**: every smooth principal `H`-bundle `R → B` that
reduces the linear frame bundle `LinearFrame IB n B` along a continuous homomorphism
`ι : H →ₜ* GL(n, ℝ)` admits a smooth principal connection form. -/
theorem exists_reducedFrameBundle_connectionForm
    {n : ℕ} [Fact (Module.finrank ℝ EB = n)] {H : Type*}
    {EH : Type*} [NormedAddCommGroup EH] [NormedSpace ℝ EH]
    {HH : Type*} [TopologicalSpace HH] {IH : ModelWithCorners ℝ EH HH}
    [Group H] [TopologicalSpace H] [ChartedSpace HH H] [LieGroup IH ∞ H]
    (R : B → Type*) [TopologicalSpace (TotalSpace H R)] [∀ b, TopologicalSpace (R b)]
    [FiberBundle H R] [∀ b, MulAction Hᵐᵒᵖ (R b)] [PrincipalBundle H R]
    [ContMDiffFiberBundle ∞ H R IB IH]
    {ι : H →ₜ* Matrix.GeneralLinearGroup (Fin n) ℝ}
    (_r : PrincipalReduction ι R (LinearFrame IB n B)) :
    Nonempty (PrincipalConnectionForm (G := H) IB IH R) :=
  exists_principalConnectionForm

/-- **Second Corollary to Proposition 5.2**, for `O(p, q)`: the orthonormal frame bundle
`OrthonormalFrame IB g` of a pseudo-Riemannian manifold `(B, g)` of signature `(p, q)` admits a
smooth principal `O(p, q)`-connection form. -/
theorem exists_orthonormalFrame_connectionForm
    {p q : ℕ} [Fact (Module.finrank ℝ EB = p + q)] (g : PseudoRiemannianMetric IB p q B) :
    Nonempty (PrincipalConnectionForm (G := IndefOrthogonalGroup p q)
      IB 𝓘(ℝ, indefOrthogonalLieModel p q) (OrthonormalFrame IB g)) :=
  exists_reducedFrameBundle_connectionForm (OrthonormalFrame IB g)
    (orthonormalFrameReduction IB g)

/-- **Second Corollary to Proposition 5.2**, for `SO(p, q)`: the oriented orthonormal frame
bundle `OrientedOrthonormalFrame IB g ori` of an oriented pseudo-Riemannian manifold
`(B, g, ori)` of positive dimension `p + q` admits a smooth principal `SO(p, q)`-connection
form. -/
theorem exists_orientedOrthonormalFrame_connectionForm
    {p q : ℕ} [NeZero (p + q)] [Fact (Module.finrank ℝ EB = p + q)]
    (g : PseudoRiemannianMetric IB p q B) (ori : ManifoldOrientation IB (p + q) B) :
    Nonempty (PrincipalConnectionForm (G := IndefSpecialOrthogonalGroup p q)
      IB 𝓘(ℝ, indefSpecialOrthogonalLieModel p q) (OrientedOrthonormalFrame IB g ori)) :=
  exists_reducedFrameBundle_connectionForm (OrientedOrthonormalFrame IB g ori)
    (orientedOrthonormalFrameReduction IB g ori)

end FrameBundleCorollaries

end Existence

/-! ### The flat connection on a trivial bundle

An explicit connection form, which shows unconditionally that `PrincipalConnectionForm` is
inhabited. -/

section NonVacuityWitness

variable {B G : Type*}
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] (IB : ModelWithCorners ℝ EB HB)
  [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  {HG : Type*} [TopologicalSpace HG] (IG : ModelWithCorners ℝ EG HG)
  [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup IG ∞ G]

/-- The flat connection on the trivial principal `G`-bundle `B × G → B`, given by
`A_{(b, g)}(α, β) = (L_{g⁻¹})_* β`. -/
def trivialBundleFlatConnection :
    PrincipalConnectionForm (G := G) IB IG (Bundle.Trivial B G) := by
  let e : Trivialization G (π G (Bundle.Trivial B G)) :=
    Bundle.Trivial.trivialization B G
  haveI : MemTrivializationAtlas e := ⟨Set.mem_singleton e⟩
  have hbase : ∀ x : ManifoldTotalSpace G (Bundle.Trivial B G),
      manifoldProj (Bundle.Trivial B G) x ∈ e.baseSet := fun _ ↦ Set.mem_univ _
  exact
    { toFun := flatTrivForm (IB := IB) (IG := IG) e
      contMDiff_toFun := fun v₀ ↦
        flatTrivForm_contMDiffAt (IB := IB) (IG := IG) e (hbase v₀.proj)
      reproduces_fundamental := fun x ξ ↦
        flatTrivForm_fundamental (IB := IB) (IG := IG) e (hbase x) ξ
      equivariant := fun x k v ↦
        flatTrivForm_equivariant (IB := IB) (IG := IG) e (hbase x) k v }

/-- The flat connection on the trivial bundle vanishes along the constant section
`y ↦ (y, 1)`: its local representative in that section is zero. -/
theorem trivialBundleFlatConnection_apply_section_one (m : B) (v : TangentSpace IB m) :
    let eP := ManifoldTotalSpace.diffeomorphProd (∞ : ℕ∞ω) B G IB IG
    let s₀ : B → ManifoldTotalSpace G (Bundle.Trivial B G) := fun y ↦ eP.symm (y, 1)
    (trivialBundleFlatConnection IB IG (B := B) (G := G)).toFun (s₀ m)
      (mfderiv IB (IB.prod IG) s₀ m v) = 0 := by
  intro eP s₀
  let e : Trivialization G (π G (Bundle.Trivial B G)) := Bundle.Trivial.trivialization B G
  have : MemTrivializationAtlas e := ⟨Set.mem_singleton e⟩
  -- The group coordinate is constant along the section `s₀`.
  have hconst : fibreCoord e ∘ s₀ = fun _ ↦ (1 : G) := by
    funext y
    have hs : s₀ y = ManifoldTotalSpace.homeomorph G (Bundle.Trivial B G) ⟨y, 1⟩ := by
      apply eP.injective
      -- Unfold `s₀ y` to `eP.symm (y, 1)` before cancelling `eP`.
      change eP (eP.symm (y, 1)) =
        eP (ManifoldTotalSpace.homeomorph G (Bundle.Trivial B G) ⟨y, 1⟩)
      rw [eP.apply_symm_apply, ManifoldTotalSpace.diffeomorphProd_homeomorph]
    -- Unfold the composition and the group coordinate at `y` before rewriting `s₀ y`.
    change (e ((ManifoldTotalSpace.homeomorph G (Bundle.Trivial B G)).symm (s₀ y))).snd = 1
    rw [hs, Homeomorph.symm_apply_apply]; rfl
  have he₂_diff : MDifferentiableAt (IB.prod IG) IG (fibreCoord e) (s₀ m) :=
    mdifferentiableAt_fibreCoord (IB := IB) (IG := IG) e (Set.mem_univ _)
  have hs₀_diff : MDifferentiableAt IB (IB.prod IG) s₀ m :=
    (eP.symm.contMDiff.comp (contMDiff_id.prodMk contMDiff_const)).mdifferentiable (by simp) m
  have hval : mfderiv (IB.prod IG) IG (fibreCoord e) (s₀ m) (mfderiv IB (IB.prod IG) s₀ m v) =
      (0 : TangentSpace IG (fibreCoord e (s₀ m))) := by
    have h1 := congrArg (fun f ↦ f v) (mfderiv_comp m he₂_diff hs₀_diff).symm
    rw [ContinuousLinearMap.comp_apply, hconst, mfderiv_const, zero_apply] at h1
    exact h1
  -- Unfold `trivialBundleFlatConnection` to `leftMaurerCartan` applied to the fibre derivative.
  change leftMaurerCartan IG _ (mfderiv (IB.prod IG) IG (fibreCoord e) (s₀ m)
    (mfderiv IB (IB.prod IG) s₀ m v)) = 0
  rw [hval, map_zero]

/-- A concrete inhabitant of `PrincipalConnectionForm`: the flat connection on the trivial
`Multiplicative ℝ`-bundle over `ℝ`. -/
def realFlatConnectionWitness :
    PrincipalConnectionForm (G := Multiplicative ℝ) 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ)
      (Bundle.Trivial ℝ (Multiplicative ℝ)) :=
  trivialBundleFlatConnection 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ)

end NonVacuityWitness

end Papers.arxiv_math_ph_0106007
