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


/-!
# Extending a connection from a reduced bundle (Appendix C.2)

Let `r : R → P` be a reduction of a principal `G`-bundle `P` to a principal `H`-bundle `R` over
a homomorphism `ι : H → G`, and let `ω` be a connection form on `R`, with horizontal lifting
map `σ`. Appendix C.2 of `arXiv:math-ph/0106007v2` extends `ω` to a connection form `ω̃` on `P`:
the horizontal lifting map of `ω̃` is prescribed at points of the image of `r` by
`σ̃_{r x} = r_* ∘ σ_x` (Eq. (C.2)), and at all other points by the elevator property of
Lemma C.3, `σ̃_{q · g} = (R_g)_* ∘ σ̃_q` (Eq. (C.3)). **Proposition C.4** states that this
prescription is well defined and gives a connection form on `P`.

## Main declarations

* `SmoothPrincipalReduction`: a smooth (`C^∞`) principal bundle reduction `r : R → P` over a
  smooth Lie group homomorphism `ι : H →* G`.
* `SmoothPrincipalReduction.mfderiv_fundamental`: a reduction maps fundamental vector fields to
  fundamental vector fields, `r_*(ξ♯ x) = (ι_{*e} ξ)♯ (r x)`.
* `PrincipalConnectionForm.extendOfReduction`: **Proposition C.4**, the extended connection
  form `ω̃` on `P`.
* `PrincipalConnectionForm.extendOfReduction_comp_mfderiv`: the extended form restricts to the
  original one, `ω̃_{r x}(r_* w) = ι_{*e}(ω_x w)`.
* `PrincipalConnectionForm.extendOfReduction_horizontalLift`: Eq. (C.2),
  `σ̃_{r x} = r_* ∘ σ_x`.
* `SmoothPrincipalReduction.id`, `realIdentityReductionWitness`: non-vacuity witnesses for
  `SmoothPrincipalReduction`.

## Outline of the construction

In terms of connection forms, the prescription reads as follows. At a point `r x` of the image
of `r`, the form `ω̃_{r x}` sends `u` to the Lie algebra element whose fundamental vector is the
vertical vector `u - r_*(σ_x(π_* u))` (`reducedRestrictedForm`). At a general point
`q = r x · g`, one sets `ω̃_q = Ad(g⁻¹) ∘ ω̃_{r x} ∘ (R_{g⁻¹})_*` (`extendOfReductionToFun`).
Independence of the factorization `q = r x · g` is `reducedRestrictedForm_welldef`. Smoothness
is proved by comparing with the local representative formula of Proposition 5.5 along a smooth
local section of `R` (`extendOfReductionToFun_eq_localFormula`).
-/

public section

noncomputable section

open Bundle Function Manifold MulOpposite Set Topology
open TauCeti TauCeti.Lie TauCeti.PrincipalBundle
open scoped ContDiff Manifold

namespace Papers.arxiv_math_ph_0106007

section ExtendingConnections

variable {B H G : Type*}
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B]
  {EH : Type*} [NormedAddCommGroup EH] [NormedSpace ℝ EH]
  {HH : Type*} [TopologicalSpace HH] {IH : ModelWithCorners ℝ EH HH}
  [Group H] [TopologicalSpace H] [ChartedSpace HH H] [LieGroup IH ∞ H]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup IG ∞ G]
  {R : B → Type*} [TopologicalSpace (TotalSpace H R)] [∀ b, TopologicalSpace (R b)]
  [FiberBundle H R] [∀ b, MulAction Hᵐᵒᵖ (R b)] [PrincipalBundle H R]
  [ContMDiffFiberBundle ∞ H R IB IH]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]
  [ContMDiffFiberBundle ∞ G P IB IG]

/-! ### `C¹` structures and calculus on a single principal bundle

The fundamental vector fields and the vertical isomorphism of TauCeti are stated for `C¹`
principal bundles. The `C^∞` structures fixed above are in particular `C¹`; we register this
as local instances once, for the whole module. -/

private lemma ext_one_le_infty : (1 : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.mpr le_top

private theorem lieGroup_one : LieGroup IG 1 G := LieGroup.of_le ext_one_le_infty

omit [IsManifold IB ∞ B] [Group G] [LieGroup IG ∞ G] [∀ b, MulAction Gᵐᵒᵖ (P b)]
  [PrincipalBundle G P] in
private theorem contMDiffFiberBundle_one : ContMDiffFiberBundle 1 G P IB IG :=
  ContMDiffFiberBundle.of_le ext_one_le_infty

attribute [local instance] lieGroup_one contMDiffFiberBundle_one

omit [IsManifold IB ∞ B] [ContMDiffFiberBundle ∞ G P IB IG] in
/-- Right translation `R_g : P → P` is differentiable at every point. -/
private lemma mdifferentiableAt_rightSmul (g : G) (x : ManifoldTotalSpace G P) :
    MDifferentiableAt (IB.prod IG) (IB.prod IG)
      (fun y : ManifoldTotalSpace G P ↦ op g • y) x :=
  ((TauCeti.PrincipalBundle.contMDiff_op_smul (n := 1) (IB := IB) (IG := IG)
    (P := P)).comp (contMDiff_id.prodMk contMDiff_const)).mdifferentiable one_ne_zero x

omit [IsManifold IB ∞ B] [Group G] [LieGroup IG ∞ G] [∀ b, MulAction Gᵐᵒᵖ (P b)]
  [PrincipalBundle G P] [ContMDiffFiberBundle ∞ G P IB IG] in
/-- The bundle projection `π : P → B` is differentiable at every point. -/
private lemma mdifferentiableAt_bundleProj (q : ManifoldTotalSpace G P) :
    MDifferentiableAt (IB.prod IG) IB (manifoldProj P) q :=
  (TauCeti.ManifoldTotalSpace.contMDiff_proj (n := 1) (F := G) (E := P) (IB := IB)
    (IF := IG)).mdifferentiable one_ne_zero q

omit [IsManifold IB ∞ B] [ContMDiffFiberBundle ∞ G P IB IG] in
/-- `π ∘ R_g = π` at the level of tangent vectors: `π_*((R_g)_* v) = π_* v`. -/
private lemma mfderiv_proj_mfderiv_op_smul (q : ManifoldTotalSpace G P) (g : G)
    (v : TangentSpace (IB.prod IG) q) :
    mfderiv (IB.prod IG) IB (manifoldProj P) (op g • q)
        (mfderiv (IB.prod IG) (IB.prod IG) (fun y : ManifoldTotalSpace G P ↦ op g • y) q v) =
      tangentSpaceCast IB (manifoldProj P q) (manifoldProj P (op g • q))
        (mfderiv (IB.prod IG) IB (manifoldProj P) q v) := by
  have hfun : manifoldProj P ∘ (fun y : ManifoldTotalSpace G P ↦ op g • y) = manifoldProj P :=
    funext (manifoldProj_op_smul P g)
  have hL := (mdifferentiableAt_bundleProj (IB := IB) (IG := IG) (op g • q)).hasMFDerivAt.comp q
    (mdifferentiableAt_rightSmul (IB := IB) (IG := IG) (P := P) g q).hasMFDerivAt
  have hR := (mdifferentiableAt_bundleProj (IB := IB) (IG := IG) q).hasMFDerivAt
    |>.congr_of_eventuallyEq (Filter.EventuallyEq.of_eq hfun)
  exact congrArg (fun f ↦ f v) (hL.mfderiv.symm.trans hR.mfderiv)

omit [IsManifold IB ∞ B] [Group G] [LieGroup IG ∞ G] [∀ b, MulAction Gᵐᵒᵖ (P b)]
  [PrincipalBundle G P] [ContMDiffFiberBundle ∞ G P IB IG] in
/-- The projection commutes with the transport of tangent vectors along an equality of
points of `P`. -/
private lemma mfderiv_proj_tangentSpaceCast {q q' : ManifoldTotalSpace G P} (hq : q = q')
    (z : TangentSpace (IB.prod IG) q) :
    mfderiv (IB.prod IG) IB (manifoldProj P) q' (tangentSpaceCast (IB.prod IG) q q' z) =
      tangentSpaceCast IB (manifoldProj P q) (manifoldProj P q')
        (mfderiv (IB.prod IG) IB (manifoldProj P) q z) := by
  subst hq; rfl

omit [IsManifold IB ∞ B] in
/-- The inverse `ψ_q⁻¹` of the vertical isomorphism `ξ ↦ ξ♯ q` transforms by `Ad(g⁻¹)` under
right translation: if `v` is vertical at `q`, then `ψ_{q · g}⁻¹((R_g)_* v) = Ad(g⁻¹)(ψ_q⁻¹ v)`.
The statement allows a point `q₁` equal to `q · g`, for use along `r (x · h) = r x · ι h`. -/
private lemma verticalLinearEquiv_symm_cast_op_smul {q q₁ : ManifoldTotalSpace G P} {g : G}
    (hq : q₁ = op g • q) (v : TangentSpace (IB.prod IG) q)
    (hv : v ∈ (mfderiv (IB.prod IG) IB (manifoldProj P) q).ker)
    (v₁ : TangentSpace (IB.prod IG) q₁)
    (hv₁ : v₁ ∈ (mfderiv (IB.prod IG) IB (manifoldProj P) q₁).ker)
    (h : v₁ = tangentSpaceCast (IB.prod IG) (op g • q) q₁
      (mfderiv (IB.prod IG) (IB.prod IG) (fun y : ManifoldTotalSpace G P ↦ op g • y) q v)) :
    (verticalLinearEquiv IB IG q₁).symm ⟨v₁, hv₁⟩ =
      adjointContinuousLinearMap (I := IG) g⁻¹ ((verticalLinearEquiv IB IG q).symm ⟨v, hv⟩) := by
  subst hq
  subst h
  apply (verticalLinearEquiv IB IG (op g • q)).injective
  apply Subtype.ext
  -- Both sides are `(R_g)_* v`, by the `Ad`-equivariance of fundamental vector fields.
  rw [LinearEquiv.apply_symm_apply, coe_verticalLinearEquiv_apply,
    ← mfderiv_op_smul_rightFundamentalVectorField g _ q,
    rightFundamentalVectorField_verticalLinearEquiv_symm]
  rfl

omit [IsManifold IB ∞ B] [ContMDiffFiberBundle ∞ G P IB IG] in
/-- The derivative of the local trivialization `ψ(m, g) = σ(m) · g` attached to a local section
`σ` of `P`: `ψ_*(α, β) = (R_g)_*(σ_* α) + ((L_{g⁻¹})_* β)♯`. -/
private lemma mfderiv_smul_section (σ : B → ManifoldTotalSpace G P) {m : B}
    (hσ : MDifferentiableAt IB (IB.prod IG) σ m) (g : G) (α : TangentSpace IB m)
    (β : TangentSpace IG g) :
    mfderiv (IB.prod IG) (IB.prod IG) (fun p : B × G ↦ op p.snd • σ p.fst) (m, g) (α, β) =
      mfderiv (IB.prod IG) (IB.prod IG) (fun y : ManifoldTotalSpace G P ↦ op g • y) (σ m)
        (mfderiv IB (IB.prod IG) σ m α) +
      rightFundamentalVectorField (IB.prod IG) (leftMaurerCartan IG g β) (op g • σ m) := by
  let ψ : B × G → ManifoldTotalSpace G P := fun p ↦ op p.snd • σ p.fst
  have hψ : MDifferentiableAt (IB.prod IG) (IB.prod IG) ψ (m, g) :=
    ((TauCeti.PrincipalBundle.contMDiff_op_smul (n := 1) (IB := IB) (IG := IG)
      (P := P)).mdifferentiable one_ne_zero (σ m, g)).comp (m, g)
      ((hσ.comp (m, g) mdifferentiableAt_fst).prodMk mdifferentiableAt_snd)
  let vα : TangentSpace (IB.prod IG) (m, g) := ((α : EB), (0 : EG))
  let vβ : TangentSpace (IB.prod IG) (m, g) := ((0 : EB), (β : EG))
  have hsplit : (((α : EB), (β : EG)) : TangentSpace (IB.prod IG) (m, g)) = vα + vβ :=
    Prod.ext (add_zero (α : EB)).symm (zero_add (β : EG)).symm
  -- Base direction: `ψ ∘ (y ↦ (y, g)) = R_g ∘ σ`.
  have hbase : mfderiv (IB.prod IG) (IB.prod IG) ψ (m, g) vα =
      mfderiv (IB.prod IG) (IB.prod IG) (fun y : ManifoldTotalSpace G P ↦ op g • y) (σ m)
        (mfderiv IB (IB.prod IG) σ m α) := by
    have hinj : MDifferentiableAt IB (IB.prod IG) (fun y : B ↦ (y, g)) m :=
      mdifferentiableAt_id.prodMk mdifferentiableAt_const
    have hcomp1 := mfderiv_comp m hψ hinj
    have hcomp2 := mfderiv_comp m
      (mdifferentiableAt_rightSmul (IB := IB) (IG := IG) (P := P) g (σ m)) hσ
    have hval := congrArg (fun f ↦ f α) (hcomp1.symm.trans hcomp2)
    have hinj_α : mfderiv IB (IB.prod IG) (fun y : B ↦ (y, g)) m α = vα :=
      congrArg (fun f ↦ f α) ((hasMFDerivAt_id (I := IB) (x := m)).prodMk
        (hasMFDerivAt_const (I := IB) (I' := IG) g m)).mfderiv
    simpa [hinj_α] using hval
  -- Fibre direction: `ψ ∘ (h ↦ (m, h))` is the orbit map through `σ m`.
  have hfibre : mfderiv (IB.prod IG) (IB.prod IG) ψ (m, g) vβ =
      rightFundamentalVectorField (IB.prod IG) (leftMaurerCartan IG g β) (op g • σ m) := by
    have hinj : MDifferentiableAt IG (IB.prod IG) (fun h : G ↦ (m, h)) g :=
      mdifferentiableAt_const.prodMk mdifferentiableAt_id
    have hval := congrArg (fun f ↦ f β) (mfderiv_comp g hψ hinj).symm
    have hinj_β : mfderiv IG (IB.prod IG) (fun h : G ↦ (m, h)) g β = vβ :=
      congrArg (fun f ↦ f β) ((hasMFDerivAt_const (I := IG) (I' := IB) m g).prodMk
        (hasMFDerivAt_id (I := IG) (x := g))).mfderiv
    simpa [hinj_β, ψ] using hval.trans (mfderiv_orbit_eq_fundamental (σ m) g β)
  -- Split `(α, β) = (α, 0) + (0, β)`.
  change mfderiv (IB.prod IG) (IB.prod IG) ψ (m, g)
    (((α : EB), (β : EG)) : TangentSpace (IB.prod IG) (m, g)) = _
  rw [hsplit, map_add, hbase, hfibre]

/-! ### Smooth reductions of principal bundles -/

/-- A smooth (`C^∞`) reduction of the principal `G`-bundle `P` to the principal `H`-bundle `R`
over a smooth Lie group homomorphism `ι : H →* G`: a smooth map `r : R → P` of total spaces
covering the identity of `B` with `r (x · h) = r x · ι h` (Appendix C.2). -/
structure SmoothPrincipalReduction (IB : ModelWithCorners ℝ EB HB) (IH : ModelWithCorners ℝ EH HH)
    (IG : ModelWithCorners ℝ EG HG) (ι : H →* G) (R : B → Type*) (P : B → Type*)
    [TopologicalSpace (TotalSpace H R)] [∀ b, TopologicalSpace (R b)]
    [FiberBundle H R] [∀ b, MulAction Hᵐᵒᵖ (R b)] [PrincipalBundle H R]
    [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
    [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P] where
  /-- Total-space map `r : R → P`. -/
  toFun : ManifoldTotalSpace H R → ManifoldTotalSpace G P
  /-- `C^∞` smoothness of `r`. -/
  contMDiff : ContMDiff (IB.prod IH) (IB.prod IG) ∞ toFun
  /-- `C^∞` smoothness of the structure-group homomorphism `ι : H →* G`. -/
  hom_contMDiff : ContMDiff IH IG ∞ ι
  /-- Compatibility with projections `π_P ∘ r = π_R`. -/
  proj_eq : ∀ x, manifoldProj P (toFun x) = manifoldProj R x
  /-- Right `ι`-equivariance `r(x · h) = r(x) · ι(h)`. -/
  equivariant : ∀ (x : ManifoldTotalSpace H R) (h : H),
    toFun (op h • x) = op (ι h) • toFun x

variable {ι : H →* G} (r : SmoothPrincipalReduction IB IH IG ι R P)

omit [IsManifold IB ∞ B] [LieGroup IH ∞ H] [LieGroup IG ∞ G]
  [ContMDiffFiberBundle ∞ H R IB IH] [ContMDiffFiberBundle ∞ G P IB IG] in
/-- A smooth reduction is differentiable at every point. -/
private lemma SmoothPrincipalReduction.mdifferentiableAt (x : ManifoldTotalSpace H R) :
    MDifferentiableAt (IB.prod IH) (IB.prod IG) r.toFun x :=
  r.contMDiff.mdifferentiable (by simp) x

omit [IsManifold IB ∞ B] [ContMDiffFiberBundle ∞ H R IB IH]
  [ContMDiffFiberBundle ∞ G P IB IG] in
/-- A reduction maps fundamental vector fields to fundamental vector fields:
`r_*(ξ♯ x) = (ι_{*e} ξ)♯ (r x)` for `x ∈ R` and `ξ` in the Lie algebra of `H`. -/
theorem SmoothPrincipalReduction.mfderiv_fundamental
    (x : ManifoldTotalSpace H R) (ξ : GroupLieAlgebra IH H) :
    mfderiv (IB.prod IH) (IB.prod IG) r.toFun x (rightFundamentalVectorField (IB.prod IH) ξ x) =
      rightFundamentalVectorField (IB.prod IG) (ι.groupLieAlgebraMap IH IG ξ) (r.toFun x) := by
  -- Differentiate `r ∘ (h ↦ x · h) = (g ↦ r x · g) ∘ ι` at the identity in two ways.
  have hfun : r.toFun ∘ (fun h : H ↦ op h • x) = (fun g : G ↦ op g • r.toFun x) ∘ ι := by
    funext h; exact r.equivariant x h
  have hd1 : HasMFDerivAt (IB.prod IH) (IB.prod IG) r.toFun (op (1 : H) • x)
      (mfderiv (IB.prod IH) (IB.prod IG) r.toFun x) := by
    rw [op_one, one_smul]
    exact (r.mdifferentiableAt x).hasMFDerivAt
  have hd2 : HasMFDerivAt IH (IB.prod IH) (fun h : H ↦ op h • x) 1
      (mfderiv IH (IB.prod IH) (fun h : H ↦ op h • x) 1) :=
    ((TauCeti.PrincipalBundle.contMDiff_orbit (n := ∞) (IB := IB) (IG := IH)
      x).mdifferentiable (by simp) 1).hasMFDerivAt
  have hd3 : HasMFDerivAt IG (IB.prod IG) (fun g : G ↦ op g • r.toFun x) (ι 1)
      (mfderiv IG (IB.prod IG) (fun g : G ↦ op g • r.toFun x) 1) := by
    rw [map_one]
    exact ((TauCeti.PrincipalBundle.contMDiff_orbit (n := ∞) (IB := IB) (IG := IG)
      (r.toFun x)).mdifferentiable (by simp) 1).hasMFDerivAt
  have hd4 : HasMFDerivAt IH IG ι 1 (mfderiv IH IG ι 1) :=
    (r.hom_contMDiff.mdifferentiable (by simp) 1).hasMFDerivAt
  have hL := (hd1.comp (1 : H) hd2).mfderiv
  have hR := (hd3.comp (1 : H) hd4).mfderiv
  rw [hfun] at hL
  -- The fundamental vector field `ξ♯` is by definition the derivative of the orbit map at `1`.
  rw [rightFundamentalVectorField_apply, rightFundamentalVectorField_apply,
    MonoidHom.groupLieAlgebraMap_apply]
  exact congrArg (fun f ↦ f ξ) (hL.symm.trans hR)

omit [IsManifold IB ∞ B] [LieGroup IH ∞ H] [LieGroup IG ∞ G]
  [ContMDiffFiberBundle ∞ H R IB IH] [ContMDiffFiberBundle ∞ G P IB IG] in
/-- `π_P ∘ r = π_R` at the level of tangent vectors: `π_{P*}(r_* w) = π_{R*} w`. -/
private lemma mfderiv_proj_mfderiv_reduction (x : ManifoldTotalSpace H R)
    (w : TangentSpace (IB.prod IH) x) :
    tangentSpaceCast IB (manifoldProj P (r.toFun x)) (manifoldProj R x)
        (mfderiv (IB.prod IG) IB (manifoldProj P) (r.toFun x)
          (mfderiv (IB.prod IH) (IB.prod IG) r.toFun x w)) =
      mfderiv (IB.prod IH) IB (manifoldProj R) x w := by
  have h1 := congrArg (fun f ↦ f w) (mfderiv_comp x
    (mdifferentiableAt_bundleProj (IB := IB) (IG := IG) (r.toFun x)) (r.mdifferentiableAt x)).symm
  rw [ContinuousLinearMap.comp_apply] at h1
  have h2 : ∀ (f : ManifoldTotalSpace H R → B), f = manifoldProj R →
      tangentSpaceCast IB (f x) (manifoldProj R x) (mfderiv (IB.prod IH) IB f x w) =
        mfderiv (IB.prod IH) IB (manifoldProj R) x w := by
    rintro _ rfl; rfl
  rw [h1]
  exact h2 (manifoldProj P ∘ r.toFun) (funext r.proj_eq)

omit [IsManifold IB ∞ B] [LieGroup IH ∞ H] [LieGroup IG ∞ G]
  [ContMDiffFiberBundle ∞ H R IB IH] [ContMDiffFiberBundle ∞ G P IB IG] in
/-- Every point `q` of `P` factors as `q = r x · g` for some `x ∈ R` and `g ∈ G`. -/
private lemma reduction_exists_factor (q : ManifoldTotalSpace G P) :
    ∃ (x : ManifoldTotalSpace H R) (g : G), q = op g • r.toFun x := by
  let b := manifoldProj P q
  let r₀ : R b := (FiberBundle.homeomorphAt H R b).symm 1
  let x := ManifoldTotalSpace.homeomorph H R ⟨b, r₀⟩
  have hpx : manifoldProj P (r.toFun x) = b := by
    rw [r.proj_eq x]; exact congrArg TotalSpace.proj (Homeomorph.symm_apply_apply _ _)
  let q' := (ManifoldTotalSpace.homeomorph G P).symm q
  let rx' := (ManifoldTotalSpace.homeomorph G P).symm (r.toFun x)
  let g := division G (cast (congrArg P hpx) rx'.snd) q'.snd
  refine ⟨x, g, ?_⟩
  apply (ManifoldTotalSpace.homeomorph G P).symm.injective
  have htot : TotalSpace.mk' G b (op g • cast (congrArg P hpx) rx'.snd) = q' :=
    TotalSpace.ext rfl (heq_of_eq (smul_division _ _))
  have hrx : TotalSpace.mk' G b (cast (congrArg P hpx) rx'.snd) = rx' :=
    TotalSpace.ext hpx.symm (cast_heq _ _)
  have hact : TotalSpace.mk' G b (op g • cast (congrArg P hpx) rx'.snd) = op g • rx' :=
    congrArg (op g • ·) hrx
  rw [ManifoldTotalSpace.homeomorph_symm_smul]
  exact (hact.symm.trans htot).symm

omit [IsManifold IB ∞ B] [LieGroup IH ∞ H] [LieGroup IG ∞ G]
  [ContMDiffFiberBundle ∞ H R IB IH] [ContMDiffFiberBundle ∞ G P IB IG] in
/-- The factorization `q = r x · g` is unique up to the action of `H`: if
`r x · g = r x' · g'`, then `x' = x · h` and `g' = (ι h)⁻¹ g` for some `h ∈ H`. -/
private lemma reduction_factor_unique {x x' : ManifoldTotalSpace H R} {g g' : G}
    (heq : op g • r.toFun x = op g' • r.toFun x') :
    ∃ h : H, x' = op h • x ∧ g' = (ι h)⁻¹ * g := by
  -- `x` and `x'` lie in the same fibre of `R`, so they differ by some `h ∈ H`.
  have hproj_eq : manifoldProj R x' = manifoldProj R x := by
    rw [← r.proj_eq x', ← r.proj_eq x, ← manifoldProj_op_smul P g' (r.toFun x'),
      ← manifoldProj_op_smul P g (r.toFun x), heq]
  let x0 := (ManifoldTotalSpace.homeomorph H R).symm x
  let x'0 := (ManifoldTotalSpace.homeomorph H R).symm x'
  let h := division H x0.snd (cast (congrArg R hproj_eq) x'0.snd)
  have hx' : x' = op h • x := by
    apply (ManifoldTotalSpace.homeomorph H R).symm.injective
    have h1 : TotalSpace.mk' H x0.proj (op h • x0.snd) =
        TotalSpace.mk' H x0.proj (cast (congrArg R hproj_eq) x'0.snd) :=
      TotalSpace.ext rfl (heq_of_eq (smul_division _ _))
    have h2 : TotalSpace.mk' H x0.proj (cast (congrArg R hproj_eq) x'0.snd) = x'0 :=
      TotalSpace.ext hproj_eq.symm (cast_heq _ _)
    rw [ManifoldTotalSpace.homeomorph_symm_smul]
    exact (h1.trans h2).symm
  refine ⟨h, hx', eq_inv_mul_of_mul_eq ?_⟩
  -- Then `r x · g = r x · (ι h g')`, and the action of `G` on the fibres of `P` is free.
  have h1 : op g • r.toFun x = op (ι h * g') • r.toFun x := by
    rw [heq, hx', r.equivariant, ← mul_smul, ← op_mul]
  have h2 := congrArg (ManifoldTotalSpace.homeomorph G P).symm h1
  rw [ManifoldTotalSpace.homeomorph_symm_smul, ManifoldTotalSpace.homeomorph_symm_smul] at h2
  have h3 : op g • ((ManifoldTotalSpace.homeomorph G P).symm (r.toFun x)).snd =
      op (ι h * g') • ((ManifoldTotalSpace.homeomorph G P).symm (r.toFun x)).snd :=
    eq_of_heq ((TotalSpace.mk.injEq _ _ _ _).mp h2).right
  have h4 : op (ι h * g' * g⁻¹) •
      ((ManifoldTotalSpace.homeomorph G P).symm (r.toFun x)).snd =
      ((ManifoldTotalSpace.homeomorph G P).symm (r.toFun x)).snd := by
    rw [op_mul, mul_smul, ← h3, ← mul_smul, ← op_mul, mul_inv_cancel, op_one, one_smul]
  exact eq_of_mul_inv_eq_one ((PrincipalBundle.smul_eq_self_iff (G := G)).mp h4)

omit [IsManifold IB ∞ B] [LieGroup IH ∞ H] [ContMDiffFiberBundle ∞ H R IB IH]
  [ContMDiffFiberBundle ∞ G P IB IG] in
/-- Change of factorization at the level of tangent vectors. With `q = r x · g`, the
translation `R_{((ι h)⁻¹ g)⁻¹}` back to `r (x · h)` is `R_{ι h} ∘ R_{g⁻¹}`. -/
private lemma mfderiv_op_smul_inv_factor (x : ManifoldTotalSpace H R) (h : H) (g : G)
    (heq : op g • r.toFun x = op ((ι h)⁻¹ * g) • r.toFun (op h • x))
    (u : TangentSpace (IB.prod IG) (op g • r.toFun x)) :
    mfderiv (IB.prod IG) (IB.prod IG) (fun y : ManifoldTotalSpace G P ↦ op ((ι h)⁻¹ * g)⁻¹ • y)
        (op ((ι h)⁻¹ * g) • r.toFun (op h • x)) (heq ▸ u) =
      tangentSpaceCast (IB.prod IG) (op (ι h) • r.toFun x) (r.toFun (op h • x))
        (mfderiv (IB.prod IG) (IB.prod IG) (fun y : ManifoldTotalSpace G P ↦ op (ι h) • y)
          (r.toFun x)
          (tangentSpaceCast (IB.prod IG) (op g⁻¹ • op g • r.toFun x) (r.toFun x)
            (mfderiv (IB.prod IG) (IB.prod IG) (fun y : ManifoldTotalSpace G P ↦ op g⁻¹ • y)
              (op g • r.toFun x) u))) := by
  let q := op g • r.toFun x
  have hq_inv : op g⁻¹ • q = r.toFun x := by simp [q, ← mul_smul]
  have hfun : (fun y : ManifoldTotalSpace G P ↦ op ((ι h)⁻¹ * g)⁻¹ • y) =
      (fun y : ManifoldTotalSpace G P ↦ op (ι h) • y) ∘
        (fun y : ManifoldTotalSpace G P ↦ op g⁻¹ • y) := by
    funext y
    -- Right translation by `((ι h)⁻¹ * g)⁻¹ = g⁻¹ * ι h`.
    change op ((ι h)⁻¹ * g)⁻¹ • y = op (ι h) • op g⁻¹ • y
    rw [mul_inv_rev, inv_inv, ← mul_smul, ← op_mul]
  have hd1 : HasMFDerivAt (IB.prod IG) (IB.prod IG)
      (fun y : ManifoldTotalSpace G P ↦ op (ι h) • y) (op g⁻¹ • q)
      (mfderiv (IB.prod IG) (IB.prod IG)
        (fun y : ManifoldTotalSpace G P ↦ op (ι h) • y) (r.toFun x)) := by
    rw [hq_inv]
    exact (mdifferentiableAt_rightSmul (IB := IB) (IG := IG) (P := P) (ι h) _).hasMFDerivAt
  have hd2 := (mdifferentiableAt_rightSmul (IB := IB) (IG := IG) (P := P) g⁻¹ q).hasMFDerivAt
  have hcomp := (hd1.comp q hd2).mfderiv
  rw [← hfun] at hcomp
  have hval := congrArg (fun f ↦ f u) hcomp
  -- Transport along `heq` and along `r (x · h) = r x · ι h`.
  have hgen : ∀ (q₁ : ManifoldTotalSpace G P) (hq₁ : q = q₁) (r₁ : ManifoldTotalSpace G P)
      (_ : op ((ι h)⁻¹ * g)⁻¹ • q₁ = r₁),
      tangentSpaceCast (IB.prod IG) (op ((ι h)⁻¹ * g)⁻¹ • q₁) r₁
        (mfderiv (IB.prod IG) (IB.prod IG)
          (fun y : ManifoldTotalSpace G P ↦ op ((ι h)⁻¹ * g)⁻¹ • y) q₁ (hq₁ ▸ u)) =
      tangentSpaceCast (IB.prod IG) (op (ι h) • r.toFun x) r₁
        (mfderiv (IB.prod IG) (IB.prod IG) (fun y : ManifoldTotalSpace G P ↦ op (ι h) • y)
          (r.toFun x)
          (tangentSpaceCast (IB.prod IG) (op g⁻¹ • q) (r.toFun x)
            (mfderiv (IB.prod IG) (IB.prod IG) (fun y : ManifoldTotalSpace G P ↦ op g⁻¹ • y)
              q u))) := by
    rintro _ rfl _ rfl; exact hval
  exact hgen (op ((ι h)⁻¹ * g) • r.toFun (op h • x)) heq (r.toFun (op h • x))
    (by simp [← mul_smul])

omit [IsManifold IB ∞ B] [LieGroup IH ∞ H] [∀ b, MulAction Hᵐᵒᵖ (R b)] [PrincipalBundle H R] in
/-- Near any point `b₀` of the base there is a smooth local section of `R`. -/
private lemma exists_contMDiffOn_localSection (b₀ : B) :
    ∃ (U : Set B) (s : B → ManifoldTotalSpace H R), IsOpen U ∧ b₀ ∈ U ∧
      ContMDiffOn IB (IB.prod IH) ∞ s U ∧ ∀ b ∈ U, manifoldProj R (s b) = b := by
  let eR := FiberBundle.trivializationAt H R b₀
  let s : B → ManifoldTotalSpace H R := fun b ↦
    ManifoldTotalSpace.homeomorph H R (eR.toOpenPartialHomeomorph.symm (b, (1 : H)))
  refine ⟨eR.baseSet, s, eR.open_baseSet, FiberBundle.mem_baseSet_trivializationAt H R b₀,
    ?_, fun b hb ↦ ?_⟩
  · exact (TauCeti.ManifoldTotalSpace.contMDiffOn_trivialization_symm (n := ∞) (F := H) (E := R)
      (IB := IB) (IF := IH) eR).comp (contMDiffOn_id.prodMk contMDiffOn_const)
      fun b hb ↦ eR.mem_target.mpr hb
  · -- Unfold `manifoldProj R (s b)` to the projection of `eR.symm (b, 1)`.
    change ((ManifoldTotalSpace.homeomorph H R).symm
      (ManifoldTotalSpace.homeomorph H R (eR.toOpenPartialHomeomorph.symm (b, (1 : H))))).proj = b
    rw [Homeomorph.symm_apply_apply]
    exact eR.proj_symm_apply (eR.mem_target.mpr hb)

omit [IsManifold IB ∞ B] [LieGroup IH ∞ H] [ContMDiffFiberBundle ∞ G P IB IG] in
/-- Smooth local factorization through the reduction: near any point `b₀` of the base there are
a smooth local section `s` of `R` and a smooth map `g` into `G`, defined over a neighbourhood
`U` of `b₀`, with `y = r(s(π y)) · g(y)` for all `y ∈ π⁻¹(U)`. -/
private lemma exists_contMDiffOn_factorization (b₀ : B) :
    ∃ (U : Set B) (s : B → ManifoldTotalSpace H R) (g : ManifoldTotalSpace G P → G),
      IsOpen U ∧ b₀ ∈ U ∧ ContMDiffOn IB (IB.prod IH) ∞ s U ∧
      ContMDiffOn (IB.prod IG) IG ∞ g (manifoldProj P ⁻¹' U) ∧
      ∀ y ∈ manifoldProj P ⁻¹' U, op (g y) • r.toFun (s (manifoldProj P y)) = y := by
  classical
  obtain ⟨U, s, hU, hb₀, hs_on, hs_proj⟩ :=
    exists_contMDiffOn_localSection (IB := IB) (H := H) (IH := IH) (R := R) b₀
  let W : Set (ManifoldTotalSpace G P) := manifoldProj P ⁻¹' U
  -- The point `r(s(π y))`, as an element of the fibre of `P` through `y`.
  let pRS : ∀ y : ManifoldTotalSpace G P, P (manifoldProj P y) := fun y ↦
    if hy : y ∈ W then
      cast (congrArg P ((r.proj_eq (s (manifoldProj P y))).trans (hs_proj _ hy)))
        ((ManifoldTotalSpace.homeomorph G P).symm (r.toFun (s (manifoldProj P y)))).snd
    else ((ManifoldTotalSpace.homeomorph G P).symm y).snd
  have hpRS_eq : ∀ y ∈ W,
      ManifoldTotalSpace.homeomorph G P ⟨manifoldProj P y, pRS y⟩ =
        r.toFun (s (manifoldProj P y)) := fun y hy ↦ by
    apply (ManifoldTotalSpace.homeomorph G P).symm.injective
    rw [Homeomorph.symm_apply_apply]
    simp only [pRS, hy, ↓reduceDIte]
    exact TotalSpace.ext ((r.proj_eq (s (manifoldProj P y))).trans (hs_proj _ hy)).symm
      (cast_heq _ _)
  have hpRS_on : ContMDiffOn (IB.prod IG) (IB.prod IG) ∞
      (fun y : ManifoldTotalSpace G P ↦
        ManifoldTotalSpace.homeomorph G P ⟨manifoldProj P y, pRS y⟩) W :=
    ((r.contMDiff.comp_contMDiffOn (hs_on.comp
      (TauCeti.ManifoldTotalSpace.contMDiff_proj (n := ∞) (F := G) (E := P) (IB := IB)
        (IF := IG)).contMDiffOn (fun _ hy ↦ hy)))).congr hpRS_eq
  -- `g y` is the group element carrying `r(s(π y))` to `y`.
  let g : ManifoldTotalSpace G P → G := fun y ↦
    division G (pRS y) ((ManifoldTotalSpace.homeomorph G P).symm y).snd
  have hg_on : ContMDiffOn (IB.prod IG) IG ∞ g W :=
    hpRS_on.division (contMDiffOn_id.congr fun y _ ↦
      Homeomorph.apply_symm_apply (ManifoldTotalSpace.homeomorph G P) y)
  refine ⟨U, s, g, hU, hb₀, hs_on, hg_on, fun y hy ↦ ?_⟩
  rw [← hpRS_eq y hy, ManifoldTotalSpace.smul_homeomorph]
  apply (ManifoldTotalSpace.homeomorph G P).symm.injective
  rw [Homeomorph.symm_apply_apply]
  exact TotalSpace.ext rfl (heq_of_eq (smul_division _ _))

/-! ### The extended form at points of the image of `r` -/

section Extension

variable (A : PrincipalConnectionForm (G := H) IB IH R)

omit [ContMDiffFiberBundle ∞ G P IB IG] in
/-- `r_*` carries the horizontal lift at `x · h` to the right translate by `ι h` of the image of
the horizontal lift at `x`: `r_*(σ_{x · h} w) = (R_{ι h})_*(r_*(σ_x w))`. This is Lemma C.3
for the connection on `R`, pushed forward along `r`. -/
private lemma mfderiv_reduction_horizontalLift_op_smul (x : ManifoldTotalSpace H R) (h : H)
    (w : TangentSpace IB (manifoldProj R x)) :
    mfderiv (IB.prod IH) (IB.prod IG) r.toFun (op h • x)
        (A.horizontalLift (op h • x) (manifoldProj_op_smul R h x ▸ w)) =
      tangentSpaceCast (IB.prod IG) (op (ι h) • r.toFun x) (r.toFun (op h • x))
        (mfderiv (IB.prod IG) (IB.prod IG) (fun y : ManifoldTotalSpace G P ↦ op (ι h) • y)
          (r.toFun x) (mfderiv (IB.prod IH) (IB.prod IG) r.toFun x (A.horizontalLift x w))) := by
  rw [A.horizontalLift_op_smul x h w]
  -- Differentiate `r ∘ R_h = R_{ι h} ∘ r` at `x` in two ways.
  have hfun : r.toFun ∘ (fun y : ManifoldTotalSpace H R ↦ op h • y) =
      (fun y : ManifoldTotalSpace G P ↦ op (ι h) • y) ∘ r.toFun :=
    funext (fun y ↦ r.equivariant y h)
  have hL := (r.mdifferentiableAt (op h • x)).hasMFDerivAt.comp x
    (mdifferentiableAt_rightSmul (IB := IB) (IG := IH) (P := R) h x).hasMFDerivAt
  have hR := ((mdifferentiableAt_rightSmul (IB := IB) (IG := IG) (P := P) (ι h)
      (r.toFun x)).hasMFDerivAt.comp x (r.mdifferentiableAt x).hasMFDerivAt).congr_of_eventuallyEq
    (Filter.EventuallyEq.of_eq hfun)
  exact congrArg (fun f ↦ f (A.horizontalLift x w)) (hL.mfderiv.symm.trans hR.mfderiv)

omit [LieGroup IG ∞ G] [ContMDiffFiberBundle ∞ G P IB IG] in
/-- For `u ∈ T_{r x} P`, the vector `u - r_*(σ_x(π_* u))` is vertical. -/
private lemma sub_mfderiv_horizontalLift_mem_ker (x : ManifoldTotalSpace H R)
    (u : TangentSpace (IB.prod IG) (r.toFun x)) :
    u - mfderiv (IB.prod IH) (IB.prod IG) r.toFun x (A.horizontalLift x
        (tangentSpaceCast IB (manifoldProj P (r.toFun x)) (manifoldProj R x)
          (mfderiv (IB.prod IG) IB (manifoldProj P) (r.toFun x) u))) ∈
      (mfderiv (IB.prod IG) IB (manifoldProj P) (r.toFun x)).ker := by
  -- Membership in the kernel of `π_*` unfolds to `π_* u = π_*(r_*(σ_x(π_* u)))`.
  change mfderiv (IB.prod IG) IB (manifoldProj P) (r.toFun x) (u - _) = 0
  rw [map_sub, sub_eq_zero]
  exact ((mfderiv_proj_mfderiv_reduction r x _).trans
    (A.mfderiv_proj_horizontalLift x _)).symm

variable [FiniteDimensional ℝ EB] [FiniteDimensional ℝ EG]

/-- The extended connection form at a point `r x` of the image of the reduction: it sends
`u ∈ T_{r x} P` to the Lie algebra element `ξ` with `ξ♯(r x) = u - r_*(σ_x(π_* u))`. This is
the form whose horizontal lifting map is `r_* ∘ σ_x`, as prescribed by Eq. (C.2). -/
private def reducedRestrictedForm (x : ManifoldTotalSpace H R) :
    TangentSpace (IB.prod IG) (r.toFun x) →L[ℝ] GroupLieAlgebra IG G :=
  LinearMap.toContinuousLinearMap
    ({ toFun := fun u ↦ (verticalLinearEquiv IB IG (r.toFun x)).symm
        ⟨u - mfderiv (IB.prod IH) (IB.prod IG) r.toFun x (A.horizontalLift x
            (tangentSpaceCast IB (manifoldProj P (r.toFun x)) (manifoldProj R x)
              (mfderiv (IB.prod IG) IB (manifoldProj P) (r.toFun x) u))),
          sub_mfderiv_horizontalLift_mem_ker r A x u⟩
       map_add' := fun u₁ u₂ ↦ by
        rw [← map_add]; congr 1; apply Subtype.ext; simp only [map_add, Submodule.coe_add]; abel
       map_smul' := fun c u ↦ by
        rw [← map_smul]; congr 1; apply Subtype.ext
        simp only [map_smul, SetLike.val_smul, smul_sub, RingHom.id_apply] } :
      TangentSpace (IB.prod IG) (r.toFun x) →ₗ[ℝ] GroupLieAlgebra IG G)

/-- The defining formula of `reducedRestrictedForm`. -/
private lemma reducedRestrictedForm_apply (x : ManifoldTotalSpace H R)
    (u : TangentSpace (IB.prod IG) (r.toFun x)) :
    reducedRestrictedForm r A x u = (verticalLinearEquiv IB IG (r.toFun x)).symm
      ⟨u - mfderiv (IB.prod IH) (IB.prod IG) r.toFun x (A.horizontalLift x
          (tangentSpaceCast IB (manifoldProj P (r.toFun x)) (manifoldProj R x)
            (mfderiv (IB.prod IG) IB (manifoldProj P) (r.toFun x) u))),
        sub_mfderiv_horizontalLift_mem_ker r A x u⟩ :=
  rfl

/-- To show `reducedRestrictedForm r A x u = ξ`, it suffices to show
`u - r_*(σ_x(π_* u)) = ξ♯(r x)`. -/
private lemma reducedRestrictedForm_eq_of {x : ManifoldTotalSpace H R}
    {u : TangentSpace (IB.prod IG) (r.toFun x)} {ξ : GroupLieAlgebra IG G}
    (h : u - mfderiv (IB.prod IH) (IB.prod IG) r.toFun x (A.horizontalLift x
        (tangentSpaceCast IB (manifoldProj P (r.toFun x)) (manifoldProj R x)
          (mfderiv (IB.prod IG) IB (manifoldProj P) (r.toFun x) u))) =
      rightFundamentalVectorField (IB.prod IG) ξ (r.toFun x)) :
    reducedRestrictedForm r A x u = ξ := by
  rw [reducedRestrictedForm_apply]
  apply (verticalLinearEquiv IB IG (r.toFun x)).injective
  apply Subtype.ext
  rw [LinearEquiv.apply_symm_apply, coe_verticalLinearEquiv_apply]
  exact h

/-- `reducedRestrictedForm` reproduces the generators of fundamental vector fields. -/
private lemma reducedRestrictedForm_fundamental (x : ManifoldTotalSpace H R)
    (ξ : GroupLieAlgebra IG G) :
    reducedRestrictedForm r A x (rightFundamentalVectorField (IB.prod IG) ξ (r.toFun x)) = ξ := by
  refine reducedRestrictedForm_eq_of r A ?_
  -- Fundamental vector fields are vertical, so the horizontal correction vanishes.
  rw [mfderiv_proj_rightFundamentalVectorField, map_zero, map_zero, map_zero, sub_zero]

/-- `reducedRestrictedForm` restricts to the original connection form along `r`:
`ω̃_{r x}(r_* w) = ι_{*e}(ω_x w)`. -/
private lemma reducedRestrictedForm_comp_mfderiv
    (x : ManifoldTotalSpace H R) (w : TangentSpace (IB.prod IH) x) :
    reducedRestrictedForm r A x (mfderiv (IB.prod IH) (IB.prod IG) r.toFun x w) =
      ι.groupLieAlgebraMap IH IG (A.toFun x w) := by
  -- Decompose `w` into its horizontal and vertical parts.
  have hw : w = A.horizontalLift x (mfderiv (IB.prod IH) IB (manifoldProj R) x w) +
      rightFundamentalVectorField (IB.prod IH) (A.toFun x w) x := by
    refine A.eq_of_proj_and_apply x ?_ ?_
    · rw [map_add, A.mfderiv_proj_horizontalLift, mfderiv_proj_rightFundamentalVectorField,
        add_zero]
    · rw [map_add, A.apply_horizontalLift, A.reproduces_fundamental, zero_add]
  -- `r_*` carries the vertical part to `(ι_{*e}(ω_x w))♯(r x)`.
  refine reducedRestrictedForm_eq_of r A ?_
  rw [mfderiv_proj_mfderiv_reduction r x w, ← r.mfderiv_fundamental x (A.toFun x w),
    sub_eq_iff_eq_add', ← map_add]
  exact congrArg _ hw

/-- Equivariance of `reducedRestrictedForm` under the action of `H`:
`ω̃_{r (x · h)} ∘ (R_{ι h})_* = Ad((ι h)⁻¹) ∘ ω̃_{r x}`. -/
private lemma reducedRestrictedForm_equivariant
    (x : ManifoldTotalSpace H R) (h : H) (v0 : TangentSpace (IB.prod IG) (r.toFun x)) :
    reducedRestrictedForm r A (op h • x)
      (tangentSpaceCast (IB.prod IG) (op (ι h) • r.toFun x) (r.toFun (op h • x))
        (mfderiv (IB.prod IG) (IB.prod IG) (fun y : ManifoldTotalSpace G P ↦ op (ι h) • y)
          (r.toFun x) v0)) =
      adjointContinuousLinearMap (I := IG) (ι h)⁻¹ (reducedRestrictedForm r A x v0) := by
  -- The base vector of `(R_{ι h})_* v0` is that of `v0`, transported to `π (x · h)`.
  have hbase : tangentSpaceCast IB (manifoldProj P (r.toFun (op h • x)))
      (manifoldProj R (op h • x))
      (mfderiv (IB.prod IG) IB (manifoldProj P) (r.toFun (op h • x))
        (tangentSpaceCast (IB.prod IG) (op (ι h) • r.toFun x) (r.toFun (op h • x))
          (mfderiv (IB.prod IG) (IB.prod IG) (fun y : ManifoldTotalSpace G P ↦ op (ι h) • y)
            (r.toFun x) v0))) =
      manifoldProj_op_smul R h x ▸
        tangentSpaceCast IB (manifoldProj P (r.toFun x)) (manifoldProj R x)
          (mfderiv (IB.prod IG) IB (manifoldProj P) (r.toFun x) v0) := by
    rw [mfderiv_proj_tangentSpaceCast (r.equivariant x h).symm, mfderiv_proj_mfderiv_op_smul]
    have hcast : ∀ (b₁ b₂ b₃ : B), b₁ = b₂ → b₁ = b₃ → ∀ (h23 : b₃ = b₂)
        (z : TangentSpace IB b₁),
        tangentSpaceCast IB b₁ b₂ z = h23 ▸ tangentSpaceCast IB b₁ b₃ z := by
      rintro _ _ _ rfl _ rfl z; rfl
    exact hcast _ _ _ ((r.proj_eq x).trans (manifoldProj_op_smul R h x).symm)
      (r.proj_eq x) (manifoldProj_op_smul R h x).symm _
  -- Both vertical parts correspond under `(R_{ι h})_*`, by the elevator property.
  rw [reducedRestrictedForm_apply, reducedRestrictedForm_apply]
  refine verticalLinearEquiv_symm_cast_op_smul (r.equivariant x h) _ _ _ _ ?_
  rw [hbase, mfderiv_reduction_horizontalLift_op_smul r A x h, map_sub, map_sub]

/-- Independence of the factorization: if `r x · g = r x' · g'`, then the two candidate values
`Ad(g⁻¹) ∘ ω̃_{r x} ∘ (R_{g⁻¹})_*` and `Ad(g'⁻¹) ∘ ω̃_{r x'} ∘ (R_{g'⁻¹})_*` of the extended
form agree. This is the "well defined" part of Proposition C.4. -/
private lemma reducedRestrictedForm_welldef
    (x x' : ManifoldTotalSpace H R) (g g' : G)
    (heq : op g • r.toFun x = op g' • r.toFun x')
    (u : TangentSpace (IB.prod IG) (op g • r.toFun x)) :
    adjointContinuousLinearMap (I := IG) g⁻¹
      (reducedRestrictedForm r A x
        (mfderiv (IB.prod IG) (IB.prod IG) (fun y : ManifoldTotalSpace G P ↦ op g⁻¹ • y)
          (op g • r.toFun x) u)) =
    adjointContinuousLinearMap (I := IG) g'⁻¹
      (reducedRestrictedForm r A x'
        (mfderiv (IB.prod IG) (IB.prod IG) (fun y : ManifoldTotalSpace G P ↦ op g'⁻¹ • y)
          (op g' • r.toFun x') (heq ▸ u))) := by
  -- The two factorizations differ by some `h ∈ H`: `x' = x · h` and `g' = (ι h)⁻¹ g`.
  obtain ⟨h, rfl, rfl⟩ := reduction_factor_unique r heq
  have hAd : adjointContinuousLinearMap (I := IG) ((ι h)⁻¹ * g)⁻¹ =
      (adjointContinuousLinearMap (I := IG) g⁻¹).comp
        (adjointContinuousLinearMap (I := IG) (ι h)) := by
    rw [mul_inv_rev, inv_inv, adjointContinuousLinearMap_mul]
  -- Now use the `H`-equivariance of `reducedRestrictedForm`.
  rw [mfderiv_op_smul_inv_factor r x h g heq u, hAd, ContinuousLinearMap.comp_apply]
  congr 1
  rw [reducedRestrictedForm_equivariant r A x h,
    adjointContinuousLinearMap_adjointContinuousLinearMap_inv]
  rfl

/-! ### The extended form at a general point -/

/-- The extended form `ω̃_q` of Proposition C.4 at a point `q` of `P`, before bundling
smoothness: choosing a factorization `q = r x · g`, it is
`Ad(g⁻¹) ∘ ω̃_{r x} ∘ (R_{g⁻¹})_*`, as prescribed by Eq. (C.3). -/
private def extendOfReductionToFun (q : ManifoldTotalSpace G P) :
    TangentSpace (IB.prod IG) q →L[ℝ] GroupLieAlgebra IG G :=
  let x := (reduction_exists_factor r q).choose
  let g := (reduction_exists_factor r q).choose_spec.choose
  (adjointContinuousLinearMap (I := IG) g⁻¹).comp
    ((reducedRestrictedForm r A x).comp
      (mfderiv (IB.prod IG) (IB.prod IG) (fun y : ManifoldTotalSpace G P ↦ op g⁻¹ • y) q))

/-- `extendOfReductionToFun` may be computed from any factorization `r x · g`. -/
private lemma extendOfReductionToFun_apply (x : ManifoldTotalSpace H R) (g : G)
    (u : TangentSpace (IB.prod IG) (op g • r.toFun x)) :
    extendOfReductionToFun r A (op g • r.toFun x) u =
      adjointContinuousLinearMap (I := IG) g⁻¹
        (reducedRestrictedForm r A x
          (mfderiv (IB.prod IG) (IB.prod IG) (fun y : ManifoldTotalSpace G P ↦ op g⁻¹ • y)
            (op g • r.toFun x) u)) := by
  let q := op g • r.toFun x
  let x' := (reduction_exists_factor r q).choose
  let g' := (reduction_exists_factor r q).choose_spec.choose
  have hq' : q = op g' • r.toFun x' := (reduction_exists_factor r q).choose_spec.choose_spec
  have hw := reducedRestrictedForm_welldef r A x x' g g' hq' u
  -- Transport `u` along `hq'`.
  have hgen : ∀ (q₁ : ManifoldTotalSpace G P) (hq₁ : q₁ = op g' • r.toFun x')
      (u₁ : TangentSpace (IB.prod IG) q₁),
      adjointContinuousLinearMap (I := IG) g'⁻¹
        (reducedRestrictedForm r A x'
          (mfderiv (IB.prod IG) (IB.prod IG) (fun y : ManifoldTotalSpace G P ↦ op g'⁻¹ • y)
            q₁ u₁)) =
      adjointContinuousLinearMap (I := IG) g'⁻¹
        (reducedRestrictedForm r A x'
          (mfderiv (IB.prod IG) (IB.prod IG) (fun y : ManifoldTotalSpace G P ↦ op g'⁻¹ • y)
            (op g' • r.toFun x') (hq₁ ▸ u₁))) := by
    rintro _ rfl u₁; rfl
  exact (hgen q hq' u).trans hw.symm

/-- `extendOfReductionToFun` reproduces the generators of fundamental vector fields:
`ω̃(ξ♯) = ξ`. -/
private lemma extendOfReductionToFun_fundamental
    (q : ManifoldTotalSpace G P) (ξ : GroupLieAlgebra IG G) :
    extendOfReductionToFun r A q (rightFundamentalVectorField (IB.prod IG) ξ q) = ξ := by
  obtain ⟨x, g, rfl⟩ := reduction_exists_factor r q
  -- `(R_{g⁻¹})_*` carries `ξ♯` at `r x · g` to `(Ad(g) ξ)♯` at `r x`.
  rw [extendOfReductionToFun_apply r A x g,
    mfderiv_op_smul_rightFundamentalVectorField g⁻¹ ξ (op g • r.toFun x)]
  have h1 : op g⁻¹ • op g • r.toFun x = r.toFun x := by simp [← mul_smul]
  have h2 : ∀ (q' : ManifoldTotalSpace G P), q' = r.toFun x →
      reducedRestrictedForm r A x
        (tangentSpaceCast (IB.prod IG) q' (r.toFun x)
          (rightFundamentalVectorField (IB.prod IG)
            (adjointContinuousLinearMap (I := IG) g⁻¹⁻¹ ξ) q')) =
      adjointContinuousLinearMap (I := IG) g ξ := by
    rintro _ rfl
    rw [inv_inv]
    exact reducedRestrictedForm_fundamental r A x _
  rw [show reducedRestrictedForm r A x
      (rightFundamentalVectorField (IB.prod IG)
        (adjointContinuousLinearMap (I := IG) g⁻¹⁻¹ ξ) (op g⁻¹ • op g • r.toFun x)) =
      adjointContinuousLinearMap (I := IG) g ξ from h2 _ h1,
    ← ContinuousLinearMap.comp_apply, ← adjointContinuousLinearMap_mul,
    inv_mul_cancel, adjointContinuousLinearMap_one, ContinuousLinearMap.id_apply]

/-- `extendOfReductionToFun` is equivariant: `ω̃_{q · k} ∘ (R_k)_* = Ad(k⁻¹) ∘ ω̃_q`. -/
private lemma extendOfReductionToFun_equivariant
    (q : ManifoldTotalSpace G P) (k : G) (v : TangentSpace (IB.prod IG) q) :
    extendOfReductionToFun r A (op k • q)
      (mfderiv (IB.prod IG) (IB.prod IG) (fun y : ManifoldTotalSpace G P ↦ op k • y) q v) =
      adjointContinuousLinearMap (I := IG) k⁻¹ (extendOfReductionToFun r A q v) := by
  obtain ⟨x, g, rfl⟩ := reduction_exists_factor r q
  -- Evaluate both sides through the factorizations `r x · g` and `r x · (g k)`.
  have hgk : op k • op g • r.toFun x = op (g * k) • r.toFun x := by rw [← mul_smul, ← op_mul]
  have hval := extendOfReductionToFun_apply r A x (g * k) (hgk ▸
    mfderiv (IB.prod IG) (IB.prod IG) (fun y : ManifoldTotalSpace G P ↦ op k • y)
      (op g • r.toFun x) v)
  rw [extendOfReductionToFun_apply r A x g v]
  have hAd : adjointContinuousLinearMap (I := IG) (g * k)⁻¹ =
      (adjointContinuousLinearMap (I := IG) k⁻¹).comp
        (adjointContinuousLinearMap (I := IG) g⁻¹) := by
    rw [mul_inv_rev, adjointContinuousLinearMap_mul]
  -- `R_{(g k)⁻¹} ∘ R_k = R_{g⁻¹}`.
  have hcomp_smul : mfderiv (IB.prod IG) (IB.prod IG)
      (fun y : ManifoldTotalSpace G P ↦ op (g * k)⁻¹ • y) (op k • op g • r.toFun x)
      (mfderiv (IB.prod IG) (IB.prod IG) (fun y : ManifoldTotalSpace G P ↦ op k • y)
        (op g • r.toFun x) v) =
      mfderiv (IB.prod IG) (IB.prod IG)
        (fun y : ManifoldTotalSpace G P ↦ op g⁻¹ • y) (op g • r.toFun x) v := by
    have hd1 := mdifferentiableAt_rightSmul (IB := IB) (IG := IG) (P := P) (g * k)⁻¹
      (op k • op g • r.toFun x)
    have hd2 := mdifferentiableAt_rightSmul (IB := IB) (IG := IG) (P := P) k (op g • r.toFun x)
    have hfun : (fun y : ManifoldTotalSpace G P ↦ op (g * k)⁻¹ • y) ∘
        (fun y : ManifoldTotalSpace G P ↦ op k • y) =
        fun y : ManifoldTotalSpace G P ↦ op g⁻¹ • y := by funext y; simp [← mul_smul, ← op_mul]
    have hc := mfderiv_comp (op g • r.toFun x) hd1 hd2
    rw [hfun] at hc
    exact congrArg (fun f ↦ f v) hc.symm
  -- Transport along `hgk`.
  have hgen : ∀ (q₁ : ManifoldTotalSpace G P) (hq₁ : q₁ = op (g * k) • r.toFun x)
      (w : TangentSpace (IB.prod IG) q₁),
      extendOfReductionToFun r A q₁ w =
        extendOfReductionToFun r A (op (g * k) • r.toFun x) (hq₁ ▸ w) := by
    rintro _ rfl w; rfl
  have hgen2 : ∀ (q₁ : ManifoldTotalSpace G P) (hq₁ : q₁ = op (g * k) • r.toFun x)
      (w : TangentSpace (IB.prod IG) q₁),
      adjointContinuousLinearMap (I := IG) (g * k)⁻¹
        (reducedRestrictedForm r A x
          (mfderiv (IB.prod IG) (IB.prod IG)
            (fun y : ManifoldTotalSpace G P ↦ op (g * k)⁻¹ • y)
            (op (g * k) • r.toFun x) (hq₁ ▸ w))) =
      adjointContinuousLinearMap (I := IG) (g * k)⁻¹
        (reducedRestrictedForm r A x
          (mfderiv (IB.prod IG) (IB.prod IG)
            (fun y : ManifoldTotalSpace G P ↦ op (g * k)⁻¹ • y) q₁ w)) := by
    rintro _ rfl w; rfl
  rw [hgen _ hgk, hval, hgen2 _ hgk, hAd, ContinuousLinearMap.comp_apply, hcomp_smul]

/-- At a point `r x` of the image of the reduction, `extendOfReductionToFun` agrees with
`reducedRestrictedForm r A x`. -/
private lemma extendOfReductionToFun_at_base
    (x : ManifoldTotalSpace H R) (u : TangentSpace (IB.prod IG) (r.toFun x)) :
    extendOfReductionToFun r A (r.toFun x) u = reducedRestrictedForm r A x u := by
  -- Use the factorization `r x = r x · 1`.
  have h1 : r.toFun x = op (1 : G) • r.toFun x := (one_smul Gᵐᵒᵖ (r.toFun x)).symm
  have hfun_id : (fun y : ManifoldTotalSpace G P ↦ op (1 : G)⁻¹ • y) = id := by funext y; simp
  have hmf1 : ∀ (q : ManifoldTotalSpace G P) (w : TangentSpace (IB.prod IG) q),
      mfderiv (IB.prod IG) (IB.prod IG) (fun y : ManifoldTotalSpace G P ↦ op (1 : G)⁻¹ • y) q w =
        tangentSpaceCast (IB.prod IG) q (op (1 : G)⁻¹ • q) w := fun q w ↦
    congrArg (fun f ↦ f w)
      ((hasMFDerivAt_id (I := IB.prod IG) (x := q)).congr_of_eventuallyEq
        (Filter.EventuallyEq.of_eq hfun_id)).mfderiv
  have heval1 := extendOfReductionToFun_apply r A x 1 (h1 ▸ u)
  rw [hmf1, inv_one, adjointContinuousLinearMap_one, ContinuousLinearMap.id_apply] at heval1
  -- Transport along `h1`.
  have hgen : ∀ (q₁ : ManifoldTotalSpace G P) (hq₁ : q₁ = op (1 : G) • r.toFun x)
      (w : TangentSpace (IB.prod IG) q₁),
      extendOfReductionToFun r A q₁ w =
        extendOfReductionToFun r A (op (1 : G) • r.toFun x) (hq₁ ▸ w) := by
    rintro _ rfl w; rfl
  have hgen2 : ∀ (q₁ q₂ : ManifoldTotalSpace G P) (hq₁ : r.toFun x = q₁) (hq₂ : q₁ = q₂),
      reducedRestrictedForm r A x (tangentSpaceCast (IB.prod IG) q₁ q₂ (hq₁ ▸ u)) =
        reducedRestrictedForm r A x u := by
    rintro _ _ rfl rfl; rfl
  rw [hgen (r.toFun x) h1, heval1]
  exact hgen2 (op (1 : G) • r.toFun x) (op (1 : G) • op (1 : G) • r.toFun x) h1
    (one_smul Gᵐᵒᵖ _).symm

/-! ### Smoothness of the extended form -/

/-- The local representative of `extendOfReductionToFun` (compare Proposition 5.5). Let `s` be a
local section of `R`, differentiable at `m`, and `ψ(y, g) = r(s(y)) · g` the associated local
trivialization of `P`. Then for `(α, β) ∈ T_m B ⊕ T_g G`,
`ω̃(ψ_*(α, β)) = Ad(g⁻¹)(ι_{*e}(ω_{s m}(s_* α))) + (L_{g⁻¹})_* β`. -/
private lemma extendOfReductionToFun_localTriv
    (s : B → ManifoldTotalSpace H R) {m : B} (hs : MDifferentiableAt IB (IB.prod IH) s m)
    (g : G) (α : TangentSpace IB m) (β : TangentSpace IG g) :
    extendOfReductionToFun r A (op g • r.toFun (s m))
        (mfderiv (IB.prod IG) (IB.prod IG)
          (fun p : B × G ↦ op p.snd • r.toFun (s p.fst)) (m, g) (α, β)) =
      adjointContinuousLinearMap (I := IG) g⁻¹
        (ι.groupLieAlgebraMap IH IG (A.toFun (s m) (mfderiv IB (IB.prod IH) s m α))) +
        leftMaurerCartan IG g β := by
  let sP : B → ManifoldTotalSpace G P := r.toFun ∘ s
  have hsP : MDifferentiableAt IB (IB.prod IG) sP m := (r.mdifferentiableAt (s m)).comp m hs
  -- Restate the left side in terms of the local section `sP = r ∘ s` of `P`.
  change extendOfReductionToFun r A (op g • sP m)
      (mfderiv (IB.prod IG) (IB.prod IG) (fun p : B × G ↦ op p.snd • sP p.fst) (m, g) (α, β)) = _
  -- Split `ψ_*(α, β)` into `(R_g)_*(sP_* α)` and a fundamental vector.
  rw [mfderiv_smul_section sP hsP g α β, map_add, extendOfReductionToFun_equivariant,
    extendOfReductionToFun_fundamental]
  congr 2
  have hsP_eq : mfderiv IB (IB.prod IG) sP m α =
      mfderiv (IB.prod IH) (IB.prod IG) r.toFun (s m) (mfderiv IB (IB.prod IH) s m α) :=
    congrArg (fun f ↦ f α) (mfderiv_comp m (r.mdifferentiableAt (s m)) hs)
  rw [hsP_eq]
  exact (extendOfReductionToFun_at_base r A (s m) _).trans
    (reducedRestrictedForm_comp_mfderiv r A (s m) _)

/-- The local formula for `extendOfReductionToFun`. Let `s` be a local section of `R` and
`g : P → G` a map with `y = r(s(π y)) · g(y)` near a point `q` of `P`, both differentiable.
Then for `v ∈ T_q P`,
`ω̃_q(v) = Ad(g(q)⁻¹)(ι_{*e}(ω_{s(π q)}(s_*(π_* v)))) + (L_{g(q)⁻¹})_*(g_* v)`. -/
private lemma extendOfReductionToFun_eq_localFormula
    (s : B → ManifoldTotalSpace H R) (g : ManifoldTotalSpace G P → G)
    {v : TangentBundle (IB.prod IG) (ManifoldTotalSpace G P)}
    (hs_diff : MDifferentiableAt IB (IB.prod IH) s (manifoldProj P v.proj))
    (hg_diff : MDifferentiableAt (IB.prod IG) IG g v.proj)
    (hg_eq : (fun y ↦ op (g y) • r.toFun (s (manifoldProj P y))) =ᶠ[𝓝 v.proj] id) :
    extendOfReductionToFun r A v.proj v.snd =
      adjointContinuousLinearMap (I := IG) (g v.proj)⁻¹
        (ι.groupLieAlgebraMap IH IG
          (A.toFun (s (manifoldProj P v.proj))
            (mfderiv IB (IB.prod IH) s (manifoldProj P v.proj)
              (mfderiv (IB.prod IG) IB (manifoldProj P) v.proj v.snd)))) +
      leftMaurerCartan IG (g v.proj) (mfderiv (IB.prod IG) IG g v.proj v.snd) := by
  -- Near `v.proj`, the identity of `P` factors as `ψ ∘ Φ` with `ψ(m, k) = r(s(m)) · k` and
  -- `Φ(y) = (π y, g y)`.
  let ψ : B × G → ManifoldTotalSpace G P := fun p ↦ op p.snd • r.toFun (s p.fst)
  let Φ : ManifoldTotalSpace G P → B × G := fun y ↦ (manifoldProj P y, g y)
  have hπ := mdifferentiableAt_bundleProj (IB := IB) (IG := IG) (P := P) v.proj
  have hΦ_diff : MDifferentiableAt (IB.prod IG) (IB.prod IG) Φ v.proj := hπ.prodMk hg_diff
  have hψ_diff : MDifferentiableAt (IB.prod IG) (IB.prod IG) ψ (Φ v.proj) :=
    ((TauCeti.PrincipalBundle.contMDiff_op_smul (n := 1) (IB := IB) (IG := IG)
      (P := P)).mdifferentiable one_ne_zero _).comp (Φ v.proj)
      ((((r.mdifferentiableAt _).comp _ hs_diff).comp (Φ v.proj)
        mdifferentiableAt_fst).prodMk mdifferentiableAt_snd)
  have hcomp_id : mfderiv (IB.prod IG) (IB.prod IG) ψ (Φ v.proj)
      (mfderiv (IB.prod IG) (IB.prod IG) Φ v.proj v.snd) =
      tangentSpaceCast (IB.prod IG) v.proj (ψ (Φ v.proj)) v.snd := by
    have hL := hψ_diff.hasMFDerivAt.comp v.proj hΦ_diff.hasMFDerivAt
    have hR := (hasMFDerivAt_id (I := IB.prod IG) (x := v.proj)).congr_of_eventuallyEq hg_eq
    exact congrArg (fun f ↦ f v.snd) (hL.mfderiv.symm.trans hR.mfderiv)
  have hdΦ : mfderiv (IB.prod IG) (IB.prod IG) Φ v.proj v.snd =
      ((mfderiv (IB.prod IG) IB (manifoldProj P) v.proj v.snd,
        mfderiv (IB.prod IG) IG g v.proj v.snd) : TangentSpace (IB.prod IG) (Φ v.proj)) :=
    congrArg (fun f ↦ f v.snd) (hπ.hasMFDerivAt.prodMk hg_diff.hasMFDerivAt).mfderiv
  -- Apply the local representative formula to `Φ_* v`.
  have hloc := extendOfReductionToFun_localTriv r A s hs_diff (g v.proj)
    (mfderiv (IB.prod IG) IB (manifoldProj P) v.proj v.snd)
    (mfderiv (IB.prod IG) IG g v.proj v.snd)
  rw [← hdΦ, hcomp_id] at hloc
  have hcast : ∀ (q₁ : ManifoldTotalSpace G P) (_ : q₁ = v.proj)
      (w : TangentSpace (IB.prod IG) v.proj),
      extendOfReductionToFun r A q₁ (tangentSpaceCast (IB.prod IG) v.proj q₁ w) =
        extendOfReductionToFun r A v.proj w := by
    rintro _ rfl w; rfl
  exact (hloc.symm.trans (hcast (ψ (Φ v.proj)) hg_eq.self_of_nhds v.snd)).symm

omit [PrincipalBundle H R] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]
  [FiniteDimensional ℝ EB] in
/-- Smoothness of the local formula of `extendOfReductionToFun_eq_localFormula` at a tangent
vector `v₀`, for `s` and `g` smooth near the relevant points. -/
private lemma contMDiffAt_localFormula
    (s : B → ManifoldTotalSpace H R) (g : ManifoldTotalSpace G P → G)
    (v₀ : TangentBundle (IB.prod IG) (ManifoldTotalSpace G P))
    (hs : ContMDiffAt IB (IB.prod IH) ∞ s (manifoldProj P v₀.proj))
    (hg : ContMDiffAt (IB.prod IG) IG ∞ g v₀.proj) :
    ContMDiffAt (IB.prod IG).tangent 𝓘(ℝ, EG) ∞
      (fun v : TangentBundle (IB.prod IG) (ManifoldTotalSpace G P) ↦ show EG from
          adjointContinuousLinearMap (I := IG) (g v.proj)⁻¹
            (ι.groupLieAlgebraMap IH IG
              (A.toFun (s (manifoldProj P v.proj))
                (mfderiv IB (IB.prod IH) s (manifoldProj P v.proj)
                  (mfderiv (IB.prod IG) IB (manifoldProj P) v.proj v.snd)))) +
          leftMaurerCartan IG (g v.proj) (mfderiv (IB.prod IG) IG g v.proj v.snd)) v₀ := by
  have : CompleteSpace EG := FiniteDimensional.completeSpace ℝ EG
  -- The term `ι_{*e}(ω(s_*(π_* v)))` is smooth in `v`.
  have hproj_at : ContMDiffAt (IB.prod IG).tangent IB.tangent ∞
      (tangentMap (IB.prod IG) IB (manifoldProj P)) v₀ :=
    ((TauCeti.ManifoldTotalSpace.contMDiff_proj (n := ∞) (F := G) (E := P) (IB := IB)
      (IF := IG)).contMDiff_tangentMap (by simp)) v₀
  have hs_tan : ContMDiffAt IB.tangent (IB.prod IH).tangent ∞
      (tangentMap IB (IB.prod IH) s) (tangentMap (IB.prod IG) IB (manifoldProj P) v₀) :=
    hs.contMDiffAt_tangentMap (by simp)
  have hA_term : ContMDiffAt (IB.prod IG).tangent 𝓘(ℝ, EG) ∞
      (fun v : TangentBundle (IB.prod IG) (ManifoldTotalSpace G P) ↦ show EG from
        ι.groupLieAlgebraMap IH IG
          (A.toFun (s (manifoldProj P v.proj))
            (mfderiv IB (IB.prod IH) s (manifoldProj P v.proj)
              (mfderiv (IB.prod IG) IB (manifoldProj P) v.proj v.snd)))) v₀ :=
    ((show EH →L[ℝ] EG from ι.groupLieAlgebraMap IH IG).contMDiff.contMDiffAt).comp v₀
      ((A.contMDiff_toFun _).comp v₀ (hs_tan.comp v₀ hproj_at))
  -- So is its image under `Ad(g(q)⁻¹)`.
  have hginv_at : ContMDiffAt (IB.prod IG).tangent IG ∞
      (fun v : TangentBundle (IB.prod IG) (ManifoldTotalSpace G P) ↦ (g v.proj)⁻¹) v₀ :=
    ((contMDiff_inv (I := IG) (n := ∞) (G := G)).contMDiffAt).comp v₀
      (hg.comp v₀ (contMDiff_proj (TangentSpace (IB.prod IG)) v₀))
  have hAd_term : ContMDiffAt (IB.prod IG).tangent 𝓘(ℝ, EG) ∞
      (fun v : TangentBundle (IB.prod IG) (ManifoldTotalSpace G P) ↦ show EG from
        adjointContinuousLinearMap (I := IG) (g v.proj)⁻¹
          (ι.groupLieAlgebraMap IH IG
            (A.toFun (s (manifoldProj P v.proj))
              (mfderiv IB (IB.prod IH) s (manifoldProj P v.proj)
                (mfderiv (IB.prod IG) IB (manifoldProj P) v.proj v.snd))))) v₀ :=
    ((TauCeti.Lie.contMDiff_adjointContinuousLinearMap (I := IG) (G := G) _).comp v₀
      hginv_at).clm_apply hA_term
  -- The Maurer-Cartan term `(L_{g(q)⁻¹})_*(g_* v)` is smooth in `v`.
  have hmc_term : ContMDiffAt (IB.prod IG).tangent 𝓘(ℝ, EG) ∞
      (fun v : TangentBundle (IB.prod IG) (ManifoldTotalSpace G P) ↦ show EG from
        leftMaurerCartan IG (g v.proj) (mfderiv (IB.prod IG) IG g v.proj v.snd))
      v₀ :=
    (contMDiff_leftMaurerCartan (IG := IG) (G := G) _).comp v₀
      (hg.contMDiffAt_tangentMap (by simp))
  exact hAd_term.add hmc_term

/-- Smoothness (`C^∞`) of `extendOfReductionToFun` on the tangent bundle of `P`: locally it is
given by the smooth formula of `extendOfReductionToFun_eq_localFormula`. -/
private lemma extendOfReductionToFun_contMDiff :
    ContMDiff (IB.prod IG).tangent 𝓘(ℝ, EG) ∞
      (fun v : TangentBundle (IB.prod IG) (ManifoldTotalSpace G P) ↦ show EG from
        extendOfReductionToFun r A v.proj v.snd) := by
  intro v₀
  -- A smooth factorization `y = r(s(π y)) · g(y)` over a neighbourhood `U` of `π v₀.proj`.
  obtain ⟨U, s, g, hU, hb₀, hs_on, hg_on, hg_eq⟩ :=
    exists_contMDiffOn_factorization r (manifoldProj P v₀.proj)
  have hW : IsOpen (manifoldProj P ⁻¹' U) := hU.preimage
    (TauCeti.ManifoldTotalSpace.contMDiff_proj (n := ∞) (F := G) (E := P) (IB := IB)
      (IF := IG)).continuous
  refine (contMDiffAt_localFormula (ι := ι) A s g v₀ (hs_on.contMDiffAt (hU.mem_nhds hb₀))
    (hg_on.contMDiffAt (hW.mem_nhds hb₀))).congr_of_eventuallyEq ?_
  -- On the open set of tangent vectors based in `π⁻¹(U)`, the two functions agree.
  have hW_tan : IsOpen ((TotalSpace.proj :
      TangentBundle (IB.prod IG) (ManifoldTotalSpace G P) → ManifoldTotalSpace G P) ⁻¹'
        (manifoldProj P ⁻¹' U)) :=
    hW.preimage (FiberBundle.continuous_proj (EB × EG) (TangentSpace (IB.prod IG)))
  filter_upwards [hW_tan.mem_nhds hb₀] with v hv
  exact extendOfReductionToFun_eq_localFormula r A s g
    ((hs_on.contMDiffAt (hU.mem_nhds hv)).mdifferentiableAt (by simp))
    ((hg_on.contMDiffAt (hW.mem_nhds hv)).mdifferentiableAt (by simp))
    (Filter.eventually_of_mem (hW.mem_nhds hv) hg_eq)

/-! ### Proposition C.4 -/

/-- **Proposition C.4**: let `r : R → P` be a smooth reduction of principal bundles over a
smooth homomorphism `ι : H →* G`, and let `ω` be a connection form on `R`. The prescription of
Eqs. (C.2) and (C.3) for the horizontal lifting map of the extension is well defined and gives
a (smooth) connection form `ω̃` on `P`. That `ω̃` realises the prescription is the content of
`extendOfReduction_horizontalLift` (Eq. (C.2)) together with Lemma C.3
(`PrincipalConnectionForm.horizontalLift_op_smul`) for `ω̃` (Eq. (C.3)). -/
def PrincipalConnectionForm.extendOfReduction : PrincipalConnectionForm (G := G) IB IG P where
  toFun := extendOfReductionToFun r A
  contMDiff_toFun := extendOfReductionToFun_contMDiff r A
  reproduces_fundamental := extendOfReductionToFun_fundamental r A
  equivariant := extendOfReductionToFun_equivariant r A

/-- The extension of Proposition C.4 restricts to the original connection form along the
reduction: `ω̃_{r x}(r_* w) = ι_{*e}(ω_x w)` for `x ∈ R` and `w ∈ T_x R`. -/
theorem PrincipalConnectionForm.extendOfReduction_comp_mfderiv
    (x : ManifoldTotalSpace H R) (w : TangentSpace (IB.prod IH) x) :
    (A.extendOfReduction r).toFun (r.toFun x) (mfderiv (IB.prod IH) (IB.prod IG) r.toFun x w) =
      ι.groupLieAlgebraMap IH IG (A.toFun x w) :=
  (extendOfReductionToFun_at_base r A x _).trans (reducedRestrictedForm_comp_mfderiv r A x w)

/-- **Eq. (C.2)** for the extension of Proposition C.4: the horizontal lifting map `σ̃` of the
extended connection satisfies `σ̃_{r x}(w) = r_*(σ_x w)` for `x ∈ R` and `w ∈ T_{π x} B`. -/
theorem PrincipalConnectionForm.extendOfReduction_horizontalLift
    (x : ManifoldTotalSpace H R) (w : TangentSpace IB (manifoldProj R x)) :
    (A.extendOfReduction r).horizontalLift (r.toFun x) ((r.proj_eq x).symm ▸ w) =
      mfderiv (IB.prod IH) (IB.prod IG) r.toFun x (A.horizontalLift x w) := by
  -- `r_*(σ_x w)` is horizontal for the extension and projects to `w`.
  symm
  refine (A.extendOfReduction r).eq_horizontalLift_of_hor_of_proj (r.toFun x) ?_ ?_
  · rw [A.extendOfReduction_comp_mfderiv r x, A.apply_horizontalLift, map_zero]
  · have hval := (mfderiv_proj_mfderiv_reduction r x (A.horizontalLift x w)).trans
      (A.mfderiv_proj_horizontalLift x w)
    have hcast : ∀ (b₁ b₂ : B) (hb : b₂ = b₁) (z : TangentSpace IB b₁) (w : TangentSpace IB b₂),
        tangentSpaceCast IB b₁ b₂ z = w → z = hb.symm ▸ w := by
      rintro _ _ rfl z w hz; exact hz
    exact hcast _ _ (r.proj_eq x).symm _ w hval

end Extension

/-! ### Unconditional non-vacuity witnesses for `SmoothPrincipalReduction` -/

/-- The identity reduction of any smooth principal `G`-bundle to itself. -/
def SmoothPrincipalReduction.id
    (IB : ModelWithCorners ℝ EB HB) (IG : ModelWithCorners ℝ EG HG) (P : B → Type*)
    [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
    [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P] :
    SmoothPrincipalReduction IB IG IG (MonoidHom.id G) P P where
  toFun := _root_.id
  contMDiff := contMDiff_id
  hom_contMDiff := contMDiff_id
  proj_eq _ := rfl
  equivariant _ _ := rfl

/-- Concrete unconditional witness showing `SmoothPrincipalReduction` is inhabited:
the identity reduction of the trivial `Multiplicative ℝ`-bundle over `ℝ`. -/
def realIdentityReductionWitness :
    SmoothPrincipalReduction 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (MonoidHom.id (Multiplicative ℝ))
      (Bundle.Trivial ℝ (Multiplicative ℝ)) (Bundle.Trivial ℝ (Multiplicative ℝ)) :=
  SmoothPrincipalReduction.id 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (Bundle.Trivial ℝ (Multiplicative ℝ))

end ExtendingConnections

end Papers.arxiv_math_ph_0106007
