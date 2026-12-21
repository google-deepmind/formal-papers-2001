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

public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import Papers.arxiv_math_ph_0106007.SpinorStructures
public import Papers.arxiv_math_ph_0106007.PrincipalConnections
public import Papers.arxiv_math_ph_0106007.SpinorAlgebraAndDirac
public import TauCeti.Geometry.Lie.Covering

/-!
# Connections on spinor structures (Section 9, Proposition 10.4, Subsection 14.1)

Let `u : Q → P` be a spinor structure over a covering homomorphism `ρ : G̃ → G` of Lie groups.
Section 9 of `arXiv:math-ph/0106007v2` shows that connections on `P` and on `Q` correspond
bijectively, and Subsection 10.2 computes how the connection on `Q` changes when the spinor
structure is twisted. This module formalizes both, with all forms and maps `C^∞`.

* **Proposition 9.2 and its Corollary** (`ker_le_center_of_isCoveringMap`, `ker_le_ker_adjoint`):
  the kernel of a covering homomorphism from a connected group is central, and it lies in the
  kernel of the adjoint representation.
* **Smooth spinor maps** (`SmoothSpinorMap`, `SpinorStructure.toSmoothSpinorMap`): the smooth
  data used in Section 9, namely a surjective local diffeomorphism `u` over the identity of the
  base that is equivariant along `ρ`. A smooth `SpinorStructure` gives one, because an
  equivariant bundle map over a local diffeomorphism of the groups is a local diffeomorphism.
  `SmoothSpinorMap.id` and `realSmoothSpinorMapWitness` show the structure is inhabited.
* **Proposition 9.1** (`liftForm`, `isConnectionForm_lift_iff`,
  `PrincipalConnectionForm.liftToSpinor`): `Â = (ρ_{*e})⁻¹ ∘ u^* A` is a connection form on `Q`
  if and only if `A` is a connection form on `P`.
* **Proposition 9.3** (`PrincipalConnectionForm.pushDown`,
  `PrincipalConnectionForm.liftToSpinor_pushDown`, `PrincipalConnectionForm.pushDown_unique`):
  every connection on `Q` is the lift of a unique connection on `P`.
* **Proposition 9.4** (`spinor_horizontalLift_comp`, `spinor_horizontalCurve_comp`): `u` carries
  horizontal lifts and horizontal curves in `Q` to horizontal lifts and horizontal curves in `P`.
* **Proposition 10.4** (`twistedTrivial_connectionForm_apply`,
  `twistedTrivial_flatConnection_apply`): the connection form on the trivial bundle obtained via
  the twisted spinor map `u_ζ (m, g̃) = (m, ζ m * ρ g̃)`.
* **Example of Subsection 14.1** (`s1ExampleL_eq_sl2RotZ_maurerCartan`): for the twist
  `θ ↦ sl2RotZ θ` on `ℝ³ × S¹`, the Maurer-Cartan term of Proposition 10.4 is the connection
  difference `s1ExampleL`.
-/

public section

noncomputable section

open Bundle Function Manifold MulOpposite Set Topology
open TauCeti TauCeti.Lie TauCeti.PrincipalBundle
open scoped ContDiff Manifold Matrix

namespace Papers.arxiv_math_ph_0106007

private lemma sc_one_le_infty : (1 : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.mpr le_top

/-! ### Section 9: the kernel of a covering homomorphism and smooth spinor maps -/

section SpinorConnections

/-- **Proposition 9.2**: If `ρ : Gtilde →ₜ* G` is a covering homomorphism from a connected
topological group `Gtilde`, then `ker ρ` is contained in the centre `Subgroup.center Gtilde`. -/
theorem ker_le_center_of_isCoveringMap {Gtilde G : Type*}
    [Group Gtilde] [TopologicalSpace Gtilde] [IsTopologicalGroup Gtilde] [ConnectedSpace Gtilde]
    [Group G] [TopologicalSpace G]
    (ρ : Gtilde →ₜ* G) (hρ : IsCoveringMap ρ) :
    ρ.toMonoidHom.ker ≤ Subgroup.center Gtilde := by
  intro k hk
  rw [Subgroup.mem_center_iff]
  intro g
  have : DiscreteTopology (ρ ⁻¹' {1}) := (hρ 1).left
  let f : Gtilde → ρ ⁻¹' {1} := fun x ↦
    ⟨x * k * x⁻¹, by
      -- Evaluate `ρ (x * k * x⁻¹) = 1` using `k ∈ ker ρ`.
      change ρ (x * k * x⁻¹) = 1
      rw [map_mul, map_mul, map_inv, show ρ k = 1 from hk, mul_one, mul_inv_cancel]⟩
  have hf_cont : Continuous f :=
    Continuous.subtype_mk ((continuous_id.mul continuous_const).mul continuous_inv) _
  have hclopen : IsClopen (f ⁻¹' {f 1}) :=
    ⟨(isClosed_discrete {f 1}).preimage hf_cont, (isOpen_discrete {f 1}).preimage hf_cont⟩
  have huniv : f ⁻¹' {f 1} = Set.univ :=
    (isClopen_iff.mp hclopen).resolve_left (Set.nonempty_iff_ne_empty.mp ⟨1, rfl⟩)
  have hconst : f g = f 1 := Set.mem_singleton_iff.mp (by rw [← Set.mem_preimage, huniv]; trivial)
  have hval : g * k * g⁻¹ = 1 * k * 1⁻¹ := congrArg Subtype.val hconst
  simp only [one_mul, inv_one, mul_one] at hval
  exact mul_inv_eq_iff_eq_mul.mp hval

/-- **Corollary to Proposition 9.2**: If `ρ : Gtilde →* G` is a Lie group homomorphism with
injective differential `ρ_{*e}` (in particular any covering homomorphism), then `ker ρ` lies in
the kernel of the adjoint representation of `Gtilde`. -/
theorem ker_le_ker_adjoint {EGtilde HGtilde EG HG : Type*}
    [NormedAddCommGroup EGtilde] [NormedSpace ℝ EGtilde] [TopologicalSpace HGtilde]
    {IGtilde : ModelWithCorners ℝ EGtilde HGtilde}
    {Gtilde : Type*} [TopologicalSpace Gtilde] [ChartedSpace HGtilde Gtilde] [Group Gtilde]
    [LieGroup IGtilde ∞ Gtilde]
    [NormedAddCommGroup EG] [NormedSpace ℝ EG] [TopologicalSpace HG]
    {IG : ModelWithCorners ℝ EG HG}
    {G : Type*} [TopologicalSpace G] [ChartedSpace HG G] [Group G] [LieGroup IG ∞ G]
    (ρ : Gtilde →* G) (hρ_inj : Function.Injective (ρ.groupLieAlgebraMap IGtilde IG))
    {k : Gtilde} (hk : k ∈ ρ.ker) :
    adjointContinuousLinearMap (I := IGtilde) k =
      ContinuousLinearMap.id ℝ (GroupLieAlgebra IGtilde Gtilde) := by
  have : LieGroup IGtilde 1 Gtilde := LieGroup.of_le sc_one_le_infty
  have : LieGroup IG 1 G := LieGroup.of_le sc_one_le_infty
  exact ρ.adjointContinuousLinearMap_eq_id_of_mem_ker hρ_inj hk

variable {B G Gtilde : Type*}
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup IG ∞ G]
  {EGtilde : Type*} [NormedAddCommGroup EGtilde] [NormedSpace ℝ EGtilde]
  {HGtilde : Type*} [TopologicalSpace HGtilde] {IGtilde : ModelWithCorners ℝ EGtilde HGtilde}
  [Group Gtilde] [TopologicalSpace Gtilde] [ChartedSpace HGtilde Gtilde] [LieGroup IGtilde ∞ Gtilde]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]
  [ContMDiffFiberBundle ∞ G P IB IG]
  {Q : B → Type*} [TopologicalSpace (TotalSpace Gtilde Q)] [∀ b, TopologicalSpace (Q b)]
  [FiberBundle Gtilde Q] [∀ b, MulAction Gtildeᵐᵒᵖ (Q b)] [PrincipalBundle Gtilde Q]
  [ContMDiffFiberBundle ∞ Gtilde Q IB IGtilde]

omit [LieGroup IG ∞ G] in
/-- At the identity, the left Maurer-Cartan form is the identity map of the Lie algebra. -/
private lemma leftMaurerCartan_one_apply (X : GroupLieAlgebra IG G) :
    leftMaurerCartan IG (1 : G) X = X := by
  -- Left translation by `1⁻¹` is the identity map of `G`.
  change mfderiv IG IG (fun h : G ↦ (1 : G)⁻¹ * h) 1 X = X
  have : (fun h : G ↦ (1 : G)⁻¹ * h) = id := by funext h; simp
  rw [this, mfderiv_id]; rfl

/-- Smooth (`C^∞`) spinor bundle map `u : ManifoldTotalSpace Gtilde Q → ManifoldTotalSpace G P`
over a smooth covering Lie homomorphism `ρ : Gtilde →* G`. Both `u` and `ρ` are `C^∞` surjective
local diffeomorphisms (constructed from any smooth `SpinorStructure` via
`SpinorStructure.toSmoothSpinorMap`). -/
structure SmoothSpinorMap (IB : ModelWithCorners ℝ EB HB)
    (IGtilde : ModelWithCorners ℝ EGtilde HGtilde) (IG : ModelWithCorners ℝ EG HG)
    (ρ : Gtilde →* G) (Q : B → Type*) (P : B → Type*)
    [TopologicalSpace (TotalSpace Gtilde Q)] [∀ b, TopologicalSpace (Q b)]
    [FiberBundle Gtilde Q] [∀ b, MulAction Gtildeᵐᵒᵖ (Q b)] [PrincipalBundle Gtilde Q]
    [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
    [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P] where
  /-- Underlying total-space map `u : Q → P`. -/
  toFun : ManifoldTotalSpace Gtilde Q → ManifoldTotalSpace G P
  /-- `u` is a `C^∞` local diffeomorphism (hence `C^∞` with invertible differentials and smooth
  local inverses). -/
  isLocalDiffeomorph : IsLocalDiffeomorph (IB.prod IGtilde) (IB.prod IG) ∞ toFun
  /-- Surjectivity of `u` (automatic for connected `P` since `u` is a covering map). -/
  surjective : Function.Surjective toFun
  /-- `ρ` is a `C^∞` local diffeomorphism. -/
  rho_isLocalDiffeomorph : IsLocalDiffeomorph IGtilde IG ∞ ρ
  /-- Surjectivity of `ρ`. -/
  rho_surjective : Function.Surjective ρ
  /-- Projection compatibility `π_P ∘ u = π_Q`. -/
  proj_eq : ∀ q, manifoldProj P (toFun q) = manifoldProj Q q
  /-- Right `ρ`-equivariance `u(q · g̃) = u(q) · ρ(g̃)`. -/
  equivariant : ∀ (q : ManifoldTotalSpace Gtilde Q) (g : Gtilde),
    toFun (op g • q) = op (ρ g) • toFun q

namespace SmoothSpinorMap

variable {ρ : Gtilde →* G}

omit [IsManifold IB ∞ B] [LieGroup IG ∞ G] [LieGroup IGtilde ∞ Gtilde]
  [ContMDiffFiberBundle ∞ G P IB IG] [ContMDiffFiberBundle ∞ Gtilde Q IB IGtilde] in
/-- A `SmoothSpinorMap` is `C^∞`. -/
theorem contMDiff (u : SmoothSpinorMap IB IGtilde IG ρ Q P) :
    ContMDiff (IB.prod IGtilde) (IB.prod IG) ∞ u.toFun :=
  u.isLocalDiffeomorph.contMDiff

omit [IsManifold IB ∞ B] [LieGroup IG ∞ G] [LieGroup IGtilde ∞ Gtilde]
  [ContMDiffFiberBundle ∞ G P IB IG] [ContMDiffFiberBundle ∞ Gtilde Q IB IGtilde] in
/-- The covering Lie group homomorphism `ρ` of a `SmoothSpinorMap` is `C^∞`. -/
theorem rho_contMDiff (u : SmoothSpinorMap IB IGtilde IG ρ Q P) :
    ContMDiff IGtilde IG ∞ ρ :=
  u.rho_isLocalDiffeomorph.contMDiff

/-- The differential `ρ_{*e} : 𝔤̃ ≃L[ℝ] 𝔤` is a continuous linear isomorphism. -/
def lieEquiv (u : SmoothSpinorMap IB IGtilde IG ρ Q P) :
    GroupLieAlgebra IGtilde Gtilde ≃L[ℝ] GroupLieAlgebra IG G :=
  (u.rho_isLocalDiffeomorph.mfderivToContinuousLinearEquiv (by simp) 1).trans
    (tangentSpaceCast IG (ρ 1) (1 : G))

omit [IsManifold IB ∞ B] [LieGroup IG ∞ G] [LieGroup IGtilde ∞ Gtilde]
  [ContMDiffFiberBundle ∞ G P IB IG] [ContMDiffFiberBundle ∞ Gtilde Q IB IGtilde] in
/-- `u.lieEquiv` agrees with `ρ.groupLieAlgebraMap IGtilde IG`. -/
theorem lieEquiv_apply (u : SmoothSpinorMap IB IGtilde IG ρ Q P)
    (ξ : GroupLieAlgebra IGtilde Gtilde) :
    u.lieEquiv ξ = ρ.groupLieAlgebraMap IGtilde IG ξ := by
  have hcoe := congrArg (fun f ↦ f ξ)
    (u.rho_isLocalDiffeomorph.mfderivToContinuousLinearEquiv_coe (by simp) 1)
  rw [MonoidHom.groupLieAlgebraMap_apply]
  -- Unfold `lieEquiv` to `tangentSpaceCast` of `mfderivToContinuousLinearEquiv`.
  change tangentSpaceCast IG (ρ 1) (1 : G)
    ((u.rho_isLocalDiffeomorph.mfderivToContinuousLinearEquiv (by simp) 1 :
      GroupLieAlgebra IGtilde Gtilde →L[ℝ] TangentSpace IG (ρ 1)) ξ) =
    mfderiv IGtilde IG ρ 1 ξ
  rw [hcoe]
  rfl

/-- `du_q : T_q Q ≃L[ℝ] T_{u q} P` is a continuous linear isomorphism at every `q`. -/
def derivEquiv (u : SmoothSpinorMap IB IGtilde IG ρ Q P) (q : ManifoldTotalSpace Gtilde Q) :
    TangentSpace (IB.prod IGtilde) q ≃L[ℝ] TangentSpace (IB.prod IG) (u.toFun q) :=
  u.isLocalDiffeomorph.mfderivToContinuousLinearEquiv (by simp) q

omit [IsManifold IB ∞ B] [LieGroup IG ∞ G] [LieGroup IGtilde ∞ Gtilde]
  [ContMDiffFiberBundle ∞ G P IB IG] [ContMDiffFiberBundle ∞ Gtilde Q IB IGtilde] in
/-- `u.derivEquiv q` agrees with `mfderiv (IB.prod IGtilde) (IB.prod IG) u.toFun q`. -/
theorem derivEquiv_apply (u : SmoothSpinorMap IB IGtilde IG ρ Q P)
    (q : ManifoldTotalSpace Gtilde Q) (v : TangentSpace (IB.prod IGtilde) q) :
    u.derivEquiv q v = mfderiv (IB.prod IGtilde) (IB.prod IG) u.toFun q v :=
  congrArg (fun f ↦ f v) (u.isLocalDiffeomorph.mfderivToContinuousLinearEquiv_coe (by simp) q)

omit [IsManifold IB ∞ B] [ContMDiffFiberBundle ∞ G P IB IG]
  [ContMDiffFiberBundle ∞ Gtilde Q IB IGtilde] in
/-- Naturality of fundamental vector fields under a smooth spinor map:
`u_*(ξ♯ q) = (ρ_{*e} ξ)♯ (u q)`. -/
theorem mfderiv_fundamental (u : SmoothSpinorMap IB IGtilde IG ρ Q P)
    (q : ManifoldTotalSpace Gtilde Q) (ξ : GroupLieAlgebra IGtilde Gtilde) :
    mfderiv (IB.prod IGtilde) (IB.prod IG) u.toFun q
        (rightFundamentalVectorField (IB.prod IGtilde) ξ q) =
      rightFundamentalVectorField (IB.prod IG) (u.lieEquiv ξ) (u.toFun q) := by
  have hfun : u.toFun ∘ (fun g : Gtilde ↦ op g • q) = (fun h : G ↦ op h • u.toFun q) ∘ ρ := by
    funext g; exact u.equivariant q g
  have hd1 : HasMFDerivAt (IB.prod IGtilde) (IB.prod IG) u.toFun (op (1 : Gtilde) • q)
      (mfderiv (IB.prod IGtilde) (IB.prod IG) u.toFun q) := by
    rw [op_one, one_smul]
    exact (u.contMDiff.mdifferentiable (by simp) q).hasMFDerivAt
  have hd2 : HasMFDerivAt IGtilde (IB.prod IGtilde) (fun g : Gtilde ↦ op g • q) 1
      (mfderiv IGtilde (IB.prod IGtilde) (fun g : Gtilde ↦ op g • q) 1) :=
    ((TauCeti.PrincipalBundle.contMDiff_orbit (n := ∞) (IB := IB) (IG := IGtilde)
      q).mdifferentiable (by simp) 1).hasMFDerivAt
  have hd3 : HasMFDerivAt IG (IB.prod IG) (fun h : G ↦ op h • u.toFun q) (ρ 1)
      (mfderiv IG (IB.prod IG) (fun h : G ↦ op h • u.toFun q) 1) := by
    rw [map_one]
    exact ((TauCeti.PrincipalBundle.contMDiff_orbit (n := ∞) (IB := IB) (IG := IG)
      (u.toFun q)).mdifferentiable (by simp) 1).hasMFDerivAt
  have hd4 : HasMFDerivAt IGtilde IG ρ 1 (mfderiv IGtilde IG ρ 1) :=
    (u.rho_contMDiff.mdifferentiable (by simp) 1).hasMFDerivAt
  have hhasL := hd1.comp (1 : Gtilde) hd2
  have hhasR := hd3.comp (1 : Gtilde) hd4
  rw [hfun] at hhasL
  have hval := congrArg (fun f ↦ f ξ) (hhasL.mfderiv.symm.trans hhasR.mfderiv)
  -- Both orbit maps have derivative at `1` given by the fundamental vector field.
  have hfundQ := mfderiv_orbit_eq_fundamental (IB := IB) (IG := IGtilde) q 1 ξ
  rw [leftMaurerCartan_one_apply, op_one, one_smul] at hfundQ
  have hlie : mfderiv IGtilde IG ρ 1 ξ = u.lieEquiv ξ := by
    rw [u.lieEquiv_apply, MonoidHom.groupLieAlgebraMap_apply]
  have hidP : leftMaurerCartan IG (1 : G) (mfderiv IGtilde IG ρ 1 ξ) = u.lieEquiv ξ := by
    rw [hlie, leftMaurerCartan_one_apply]
  have hfundP := mfderiv_orbit_eq_fundamental (IB := IB) (IG := IG) (u.toFun q) 1
    (mfderiv IGtilde IG ρ 1 ξ)
  rw [hidP, op_one, one_smul] at hfundP
  exact (congrArg (mfderiv (IB.prod IGtilde) (IB.prod IG) u.toFun q) hfundQ.symm).trans
    (hval.trans hfundP)

omit [IsManifold IB ∞ B] [ContMDiffFiberBundle ∞ G P IB IG]
  [ContMDiffFiberBundle ∞ Gtilde Q IB IGtilde] in
/-- The differential `ρ_{*e}` intertwines the adjoint representations of `G̃` and `G`:
`(ρ_{*e})⁻¹ (Ad(ρ(g)⁻¹) X) = Ad(g⁻¹) ((ρ_{*e})⁻¹ X)`. -/
private theorem lieEquiv_symm_adjoint (u : SmoothSpinorMap IB IGtilde IG ρ Q P) (g : Gtilde)
    (X : GroupLieAlgebra IG G) :
    u.lieEquiv.symm (adjointContinuousLinearMap (I := IG) (ρ g)⁻¹ X) =
      adjointContinuousLinearMap (I := IGtilde) g⁻¹ (u.lieEquiv.symm X) := by
  have : LieGroup IG 1 G := LieGroup.of_le sc_one_le_infty
  have : LieGroup IGtilde 1 Gtilde := LieGroup.of_le sc_one_le_infty
  apply u.lieEquiv.injective
  rw [ContinuousLinearEquiv.apply_symm_apply, u.lieEquiv_apply,
    MonoidHom.groupLieAlgebraMap_adjointContinuousLinearMap, ← u.lieEquiv_apply,
    ContinuousLinearEquiv.apply_symm_apply, map_inv]

omit [IsManifold IB ∞ B] [ContMDiffFiberBundle ∞ G P IB IG]
  [ContMDiffFiberBundle ∞ Gtilde Q IB IGtilde] in
/-- The chain rule applied to the equivariance `u(q · g) = u(q) · ρ(g)`:
`u_* ∘ (R_g)_* = (R_{ρ(g)})_* ∘ u_*` on `T_q Q`. -/
private theorem mfderiv_smul (u : SmoothSpinorMap IB IGtilde IG ρ Q P)
    (q : ManifoldTotalSpace Gtilde Q) (g : Gtilde) (v : TangentSpace (IB.prod IGtilde) q) :
    mfderiv (IB.prod IGtilde) (IB.prod IG) u.toFun (op g • q)
        (mfderiv (IB.prod IGtilde) (IB.prod IGtilde)
          (fun y : ManifoldTotalSpace Gtilde Q ↦ op g • y) q v) =
      tangentSpaceCast (IB.prod IG) (op (ρ g) • u.toFun q) (u.toFun (op g • q))
        (mfderiv (IB.prod IG) (IB.prod IG) (fun y : ManifoldTotalSpace G P ↦ op (ρ g) • y)
          (u.toFun q) (mfderiv (IB.prod IGtilde) (IB.prod IG) u.toFun q v)) := by
  have hfun : u.toFun ∘ (fun y : ManifoldTotalSpace Gtilde Q ↦ op g • y) =
      (fun y : ManifoldTotalSpace G P ↦ op (ρ g) • y) ∘ u.toFun :=
    funext fun y ↦ u.equivariant y g
  have hdL1 := (u.contMDiff.mdifferentiable (by simp) (op g • q)).hasMFDerivAt
  have hdL2 := (((TauCeti.PrincipalBundle.contMDiff_op_smul (n := ∞) (IB := IB) (IG := IGtilde)
    (P := Q)).comp (contMDiff_id.prodMk (contMDiff_const (c := g)))).mdifferentiable
    (by simp) q).hasMFDerivAt
  have hdR1 := (((TauCeti.PrincipalBundle.contMDiff_op_smul (n := ∞) (IB := IB) (IG := IG)
    (P := P)).comp (contMDiff_id.prodMk (contMDiff_const (c := ρ g)))).mdifferentiable
    (by simp) (u.toFun q)).hasMFDerivAt
  have hdR2 := (u.contMDiff.mdifferentiable (by simp) q).hasMFDerivAt
  have hhasL := hdL1.comp q hdL2
  have hhasR := hdR1.comp q hdR2
  rw [hfun] at hhasL
  exact congrArg (fun f ↦ f v) (hhasL.mfderiv.symm.trans hhasR.mfderiv)

omit [IsManifold IB ∞ B] [ContMDiffFiberBundle ∞ G P IB IG]
  [ContMDiffFiberBundle ∞ Gtilde Q IB IGtilde] in
/-- A 1-form `A` on `P` evaluated on `u_* (R_g)_* v` equals `A` evaluated on
`(R_{ρ(g)})_* u_* v`. -/
private theorem apply_mfderiv_smul (u : SmoothSpinorMap IB IGtilde IG ρ Q P)
    (A : ∀ x : ManifoldTotalSpace G P, TangentSpace (IB.prod IG) x →L[ℝ] GroupLieAlgebra IG G)
    (q : ManifoldTotalSpace Gtilde Q) (g : Gtilde) (v : TangentSpace (IB.prod IGtilde) q) :
    A (u.toFun (op g • q))
        (mfderiv (IB.prod IGtilde) (IB.prod IG) u.toFun (op g • q)
          (mfderiv (IB.prod IGtilde) (IB.prod IGtilde)
            (fun y : ManifoldTotalSpace Gtilde Q ↦ op g • y) q v)) =
      A (op (ρ g) • u.toFun q)
        (mfderiv (IB.prod IG) (IB.prod IG) (fun y : ManifoldTotalSpace G P ↦ op (ρ g) • y)
          (u.toFun q) (mfderiv (IB.prod IGtilde) (IB.prod IG) u.toFun q v)) := by
  have hA_cast : ∀ (y₁ y₂ : ManifoldTotalSpace G P), y₁ = y₂ →
      ∀ (w : TangentSpace (IB.prod IG) y₁),
        A y₂ (tangentSpaceCast (IB.prod IG) y₁ y₂ w) = A y₁ w := by
    rintro _ _ rfl w; rfl
  rw [u.mfderiv_smul q g v, hA_cast _ _ (u.equivariant q g).symm]

/-- The identity `SmoothSpinorMap` on any smooth principal `G`-bundle. -/
def id (IB : ModelWithCorners ℝ EB HB) (IG : ModelWithCorners ℝ EG HG) (P : B → Type*)
    [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
    [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P] :
    SmoothSpinorMap IB IG IG (MonoidHom.id G) P P where
  toFun := _root_.id
  isLocalDiffeomorph :=
    (Diffeomorph.refl (IB.prod IG) (ManifoldTotalSpace G P) ∞).isLocalDiffeomorph
  surjective := Function.surjective_id
  rho_isLocalDiffeomorph := (Diffeomorph.refl IG G ∞).isLocalDiffeomorph
  rho_surjective := Function.surjective_id
  proj_eq _ := rfl
  equivariant _ _ := rfl

end SmoothSpinorMap

/-- Concrete unconditional non-vacuity witness for `SmoothSpinorMap`: the identity spinor map on
the trivial `Multiplicative ℝ`-bundle over `ℝ`. -/
def realSmoothSpinorMapWitness :
    SmoothSpinorMap 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (MonoidHom.id (Multiplicative ℝ))
      (Bundle.Trivial ℝ (Multiplicative ℝ)) (Bundle.Trivial ℝ (Multiplicative ℝ)) :=
  SmoothSpinorMap.id 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (Bundle.Trivial ℝ (Multiplicative ℝ))

/-! ### Local coordinates on a principal bundle

The preferred trivialization at `b₀`, read on the manifold copy of the total space, and its
compatibility with the right action. These are the coordinates in which the proof that an
equivariant bundle map over a local diffeomorphism of the groups is a local diffeomorphism is
carried out. -/

section LocalCoordinates

variable (G P) in
/-- The base set of the preferred trivialization of `P` at `b₀`. -/
private abbrev trivBase (b₀ : B) : Set B := (FiberBundle.trivializationAt G P b₀).baseSet

variable (P) in
/-- The coordinates `(π x, g)` of a point `x` of the total space in the preferred trivialization
at `b₀`. They are meaningful when `π x` lies in `trivBase G P b₀`. -/
private def trivCoord (b₀ : B) (x : ManifoldTotalSpace G P) : B × G :=
  FiberBundle.trivializationAt G P b₀ ((ManifoldTotalSpace.homeomorph G P).symm x)

variable (P) in
/-- The point of the total space with coordinates `c` in the preferred trivialization at `b₀`.
In particular `b ↦ trivInv P b₀ (b, 1)` is the local section defining the trivialization. -/
private def trivInv (b₀ : B) (c : B × G) : ManifoldTotalSpace G P :=
  ManifoldTotalSpace.homeomorph G P
    ((FiberBundle.trivializationAt G P b₀).toOpenPartialHomeomorph.symm c)

variable {b₀ : B} {x : ManifoldTotalSpace G P} {c : B × G}

omit [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P] [Group G] in
private lemma trivCoord_fst (hx : manifoldProj P x ∈ trivBase G P b₀) :
    (trivCoord P b₀ x).fst = manifoldProj P x :=
  (FiberBundle.trivializationAt G P b₀).coe_fst
    ((FiberBundle.trivializationAt G P b₀).mem_source.mpr hx)

omit [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P] [Group G] in
private lemma mk_proj_snd_trivCoord (hx : manifoldProj P x ∈ trivBase G P b₀) :
    (manifoldProj P x, (trivCoord P b₀ x).snd) = trivCoord P b₀ x :=
  Prod.ext (trivCoord_fst hx).symm rfl

omit [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P] [Group G] in
private lemma manifoldProj_trivInv (hc : c.fst ∈ trivBase G P b₀) :
    manifoldProj P (trivInv P b₀ c) = c.fst := by
  simp only [manifoldProj, trivInv, Homeomorph.symm_apply_apply]
  exact (FiberBundle.trivializationAt G P b₀).proj_symm_apply
    ((FiberBundle.trivializationAt G P b₀).mem_target.mpr hc)

omit [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P] [Group G] in
private lemma trivCoord_trivInv (hc : c.fst ∈ trivBase G P b₀) :
    trivCoord P b₀ (trivInv P b₀ c) = c := by
  simp only [trivCoord, trivInv, Homeomorph.symm_apply_apply]
  exact (FiberBundle.trivializationAt G P b₀).right_inv
    ((FiberBundle.trivializationAt G P b₀).mem_target.mpr hc)

omit [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P] [Group G] in
private lemma trivInv_trivCoord (hx : manifoldProj P x ∈ trivBase G P b₀) :
    trivInv P b₀ (trivCoord P b₀ x) = x := by
  apply (ManifoldTotalSpace.homeomorph G P).symm.injective
  simp only [trivCoord, trivInv, Homeomorph.symm_apply_apply]
  exact (FiberBundle.trivializationAt G P b₀).left_inv
    ((FiberBundle.trivializationAt G P b₀).mem_source.mpr hx)

/-- The right action multiplies the fibre coordinate on the right. -/
private lemma trivCoord_smul (hx : manifoldProj P x ∈ trivBase G P b₀) (g : G) :
    trivCoord P b₀ (op g • x) = (manifoldProj P x, (trivCoord P b₀ x).snd * g) := by
  simp only [trivCoord, ManifoldTotalSpace.homeomorph_symm_smul]
  exact Prod.ext ((FiberBundle.trivializationAt G P b₀).coe_fst
      ((FiberBundle.trivializationAt G P b₀).mem_source.mpr hx))
    ((FiberBundle.trivializationAt G P b₀).snd_apply_smul hx _ g)

/-- Every point over the base set is the translate, by its fibre coordinate, of the value of the
local section `b ↦ trivInv P b₀ (b, 1)` at its base point. -/
private lemma eq_smul_trivInv (hx : manifoldProj P x ∈ trivBase G P b₀) :
    x = op (trivCoord P b₀ x).snd • trivInv P b₀ (manifoldProj P x, (1 : G)) := by
  have hs : manifoldProj P (trivInv P b₀ (manifoldProj P x, (1 : G))) = manifoldProj P x :=
    manifoldProj_trivInv (c := (manifoldProj P x, (1 : G))) hx
  have hs' : manifoldProj P (trivInv P b₀ (manifoldProj P x, (1 : G))) ∈ trivBase G P b₀ :=
    Set.mem_of_eq_of_mem hs hx
  have h : trivCoord P b₀ (op (trivCoord P b₀ x).snd • trivInv P b₀ (manifoldProj P x, (1 : G))) =
      trivCoord P b₀ x := by
    simp only [trivCoord_smul hs', hs, trivCoord_trivInv (c := (manifoldProj P x, (1 : G))) hx,
      one_mul]
    exact mk_proj_snd_trivCoord hx
  have hsm : manifoldProj P (op (trivCoord P b₀ x).snd • trivInv P b₀ (manifoldProj P x, (1 : G))) ∈
      trivBase G P b₀ := Set.mem_of_eq_of_mem (manifoldProj_op_smul (P := P) _ _) hs'
  rw [← trivInv_trivCoord hsm, h, trivInv_trivCoord hx]

variable (IB IG) in
omit [IsManifold IB ∞ B] [LieGroup IG ∞ G] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]
  [ContMDiffFiberBundle ∞ G P IB IG] [Group G] in
private lemma contMDiff_manifoldProj :
    ContMDiff (IB.prod IG) IB ∞ (manifoldProj P : ManifoldTotalSpace G P → B) :=
  TauCeti.ManifoldTotalSpace.contMDiff_proj (n := ∞) (F := G) (E := P) (IB := IB) (IF := IG)

variable (IB IG) in
omit [IsManifold IB ∞ B] [LieGroup IG ∞ G] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]
  [Group G] in
private lemma contMDiffOn_trivCoord_snd (b₀ : B) :
    ContMDiffOn (IB.prod IG) IG ∞ (fun x : ManifoldTotalSpace G P ↦ (trivCoord P b₀ x).snd)
      (manifoldProj P ⁻¹' trivBase G P b₀) :=
  TauCeti.ManifoldTotalSpace.contMDiffOn_trivialization_snd_comp (n := ∞) (F := G) (E := P)
    (IB := IB) (IF := IG) (FiberBundle.trivializationAt G P b₀) contMDiffOn_id fun _ hx ↦ hx

variable (IB IG) in
omit [IsManifold IB ∞ B] [LieGroup IG ∞ G] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]
  [Group G] in
private lemma contMDiffOn_trivInv (b₀ : B) :
    ContMDiffOn (IB.prod IG) (IB.prod IG) ∞ (trivInv P b₀)
      (FiberBundle.trivializationAt G P b₀).target :=
  TauCeti.ManifoldTotalSpace.contMDiffOn_trivialization_symm (n := ∞) (F := G) (E := P)
    (IB := IB) (IF := IG) (FiberBundle.trivializationAt G P b₀)

end LocalCoordinates

/-! ### Equivariant bundle maps are local diffeomorphisms

Let `u : Q → P` be a smooth map over the identity of `B` with `u (q • g̃) = u q • ρ g̃`. Over the
common base set `U` of the trivializations of `Q` and `P` at `b₀` it reads
`(b, g̃) ↦ (b, κ b * ρ g̃)`, where `κ b` is the fibre coordinate of `u` on the local section of
`Q`. If `σ` is a partial diffeomorphism agreeing with `ρ` on its source, then
`(b, g) ↦ (b, σ⁻¹ ((κ b)⁻¹ * g))` is a smooth local inverse. -/

section EquivariantLocalDiffeomorph

variable {ρ : Gtilde →* G} (uFun : ManifoldTotalSpace Gtilde Q → ManifoldTotalSpace G P)

/-- The twist `κ b`: the fibre coordinate in `P` of `u` on the local section of `Q` at `b`. -/
private def localTwist (b₀ b : B) : G :=
  (trivCoord P b₀ (uFun (trivInv Q b₀ (b, (1 : Gtilde))))).snd

/-- The group element `(κ (π p))⁻¹ * g` for a point `p` of `P` with fibre coordinate `g`. For
`p = u q` it is `ρ` of the fibre coordinate of `q`. -/
private def localInvCoord (b₀ : B) (p : ManifoldTotalSpace G P) : G :=
  (localTwist uFun b₀ (manifoldProj P p))⁻¹ * (trivCoord P b₀ p).snd

/-- The local inverse of `u` determined by a partial diffeomorphism `σ` of the groups. -/
private def localInv (b₀ : B) (σ : PartialDiffeomorph IGtilde IG Gtilde G ∞)
    (p : ManifoldTotalSpace G P) : ManifoldTotalSpace Gtilde Q :=
  trivInv Q b₀ (manifoldProj P p, σ.invFun (localInvCoord uFun b₀ p))

/-- In the local trivializations at `b₀`, a `ρ`-equivariant bundle map `u` over the identity
has the coordinate expression `(b, g̃) ↦ (b, κ b * ρ g̃)`. -/
private lemma equivariant_trivCoord
    (hproj : ∀ q, manifoldProj P (uFun q) = manifoldProj Q q)
    (hequiv : ∀ q g, uFun (op g • q) = op (ρ g) • uFun q)
    (b₀ : B) (q : ManifoldTotalSpace Gtilde Q)
    (hq : manifoldProj Q q ∈ trivBase Gtilde Q b₀ ∩ trivBase G P b₀) :
    trivCoord P b₀ (uFun q) =
      (manifoldProj Q q, localTwist uFun b₀ (manifoldProj Q q) * ρ (trivCoord Q b₀ q).snd) := by
  have hs : manifoldProj Q (trivInv Q b₀ (manifoldProj Q q, (1 : Gtilde))) = manifoldProj Q q :=
    manifoldProj_trivInv (c := (manifoldProj Q q, (1 : Gtilde))) hq.left
  have hP : manifoldProj P (uFun (trivInv Q b₀ (manifoldProj Q q, (1 : Gtilde)))) ∈
      trivBase G P b₀ := Set.mem_of_eq_of_mem ((hproj _).trans hs) hq.right
  conv_lhs => rw [eq_smul_trivInv hq.left, hequiv]
  rw [trivCoord_smul hP, hproj, hs]
  rfl

private lemma localInvCoord_apply
    (hproj : ∀ q, manifoldProj P (uFun q) = manifoldProj Q q)
    (hequiv : ∀ q g, uFun (op g • q) = op (ρ g) • uFun q)
    (b₀ : B) (q : ManifoldTotalSpace Gtilde Q)
    (hq : manifoldProj Q q ∈ trivBase Gtilde Q b₀ ∩ trivBase G P b₀) :
    localInvCoord uFun b₀ (uFun q) = ρ (trivCoord Q b₀ q).snd := by
  have h : (trivCoord P b₀ (uFun q)).snd =
      localTwist uFun b₀ (manifoldProj Q q) * ρ (trivCoord Q b₀ q).snd :=
    congrArg Prod.snd (equivariant_trivCoord uFun hproj hequiv b₀ q hq)
  rw [localInvCoord, hproj, h, inv_mul_cancel_left]

omit [LieGroup IG ∞ G] [LieGroup IGtilde ∞ Gtilde] [∀ b, MulAction Gᵐᵒᵖ (P b)]
  [PrincipalBundle G P] [∀ b, MulAction Gtildeᵐᵒᵖ (Q b)] [PrincipalBundle Gtilde Q] in
private lemma manifoldProj_localInv {b₀ : B} (σ : PartialDiffeomorph IGtilde IG Gtilde G ∞)
    {p : ManifoldTotalSpace G P} (hp : manifoldProj P p ∈ trivBase Gtilde Q b₀) :
    manifoldProj Q (localInv uFun b₀ σ p) = manifoldProj P p :=
  manifoldProj_trivInv (c := (manifoldProj P p, σ.invFun (localInvCoord uFun b₀ p))) hp

omit [LieGroup IG ∞ G] [LieGroup IGtilde ∞ Gtilde] [∀ b, MulAction Gᵐᵒᵖ (P b)]
  [PrincipalBundle G P] [∀ b, MulAction Gtildeᵐᵒᵖ (Q b)] [PrincipalBundle Gtilde Q] in
private lemma trivCoord_localInv_snd {b₀ : B} (σ : PartialDiffeomorph IGtilde IG Gtilde G ∞)
    {p : ManifoldTotalSpace G P} (hp : manifoldProj P p ∈ trivBase Gtilde Q b₀) :
    (trivCoord Q b₀ (localInv uFun b₀ σ p)).snd = σ.invFun (localInvCoord uFun b₀ p) :=
  congrArg Prod.snd
    (trivCoord_trivInv (c := (manifoldProj P p, σ.invFun (localInvCoord uFun b₀ p))) hp)

omit [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P] [∀ b, MulAction Gtildeᵐᵒᵖ (Q b)]
  [PrincipalBundle Gtilde Q] [Group G] [Group Gtilde] in
private lemma isOpen_trivBase_inter (b₀ : B) :
    IsOpen (trivBase Gtilde Q b₀ ∩ trivBase G P b₀) :=
  (FiberBundle.trivializationAt Gtilde Q b₀).open_baseSet.inter
    (FiberBundle.trivializationAt G P b₀).open_baseSet

variable (hu_smooth : ContMDiff (IB.prod IGtilde) (IB.prod IG) ∞ uFun)
  (hproj : ∀ q, manifoldProj P (uFun q) = manifoldProj Q q)

include hu_smooth hproj

omit [IsManifold IB ∞ B] [LieGroup IG ∞ G] [LieGroup IGtilde ∞ Gtilde]
  [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P] [∀ b, MulAction Gtildeᵐᵒᵖ (Q b)]
  [PrincipalBundle Gtilde Q] [Group G] in
private lemma contMDiffOn_localTwist (b₀ : B) :
    ContMDiffOn IB IG ∞ (localTwist uFun b₀) (trivBase Gtilde Q b₀ ∩ trivBase G P b₀) := by
  have hs : ContMDiffOn IB (IB.prod IGtilde) ∞ (fun b ↦ trivInv Q b₀ (b, (1 : Gtilde)))
      (trivBase Gtilde Q b₀ ∩ trivBase G P b₀) :=
    (contMDiffOn_trivInv IB IGtilde b₀).comp (contMDiffOn_id.prodMk contMDiffOn_const)
      fun b hb ↦ (FiberBundle.trivializationAt Gtilde Q b₀).mem_target.mpr hb.left
  exact TauCeti.ManifoldTotalSpace.contMDiffOn_trivialization_snd_comp (n := ∞) (F := G) (E := P)
    (IB := IB) (IF := IG) (FiberBundle.trivializationAt G P b₀) (hu_smooth.comp_contMDiffOn hs)
    fun b hb ↦ Set.mem_of_eq_of_mem
      ((hproj _).trans (manifoldProj_trivInv (c := (b, (1 : Gtilde))) hb.left)) hb.right

omit [IsManifold IB ∞ B] [LieGroup IGtilde ∞ Gtilde] [∀ b, MulAction Gᵐᵒᵖ (P b)]
  [PrincipalBundle G P] [∀ b, MulAction Gtildeᵐᵒᵖ (Q b)] [PrincipalBundle Gtilde Q] in
private lemma contMDiffOn_localInvCoord (b₀ : B) :
    ContMDiffOn (IB.prod IG) IG ∞ (localInvCoord uFun b₀)
      (manifoldProj P ⁻¹' (trivBase Gtilde Q b₀ ∩ trivBase G P b₀)) :=
  ((contMDiff_inv (I := IG) (n := ∞)).comp_contMDiffOn
    ((contMDiffOn_localTwist uFun hu_smooth hproj b₀).comp
      (contMDiff_manifoldProj IB IG).contMDiffOn fun _ hp ↦ hp)).mul
    ((contMDiffOn_trivCoord_snd IB IG b₀).mono fun _ hp ↦ hp.right)

omit [IsManifold IB ∞ B] [LieGroup IGtilde ∞ Gtilde] [∀ b, MulAction Gᵐᵒᵖ (P b)]
  [PrincipalBundle G P] [∀ b, MulAction Gtildeᵐᵒᵖ (Q b)] [PrincipalBundle Gtilde Q] in
private lemma contMDiffOn_localInv (b₀ : B) (σ : PartialDiffeomorph IGtilde IG Gtilde G ∞) :
    ContMDiffOn (IB.prod IG) (IB.prod IGtilde) ∞ (localInv uFun b₀ σ)
      {p | manifoldProj P p ∈ trivBase Gtilde Q b₀ ∩ trivBase G P b₀ ∧
        localInvCoord uFun b₀ p ∈ σ.target} :=
  (contMDiffOn_trivInv IB IGtilde b₀).comp
    ((contMDiff_manifoldProj IB IG).contMDiffOn.prodMk (σ.contMDiffOn_invFun.comp
      ((contMDiffOn_localInvCoord uFun hu_smooth hproj b₀).mono fun _ hp ↦ hp.left)
      fun _ hp ↦ hp.right))
    fun _ hp ↦ (FiberBundle.trivializationAt Gtilde Q b₀).mem_target.mpr hp.left.left

/-- The partial diffeomorphism extending a smooth `ρ`-equivariant bundle map `u` near the points
over `b₀` whose fibre coordinate lies in the source of `σ`, where `σ` is a partial diffeomorphism
of the groups agreeing with `ρ` on its source. -/
private def equivariantPartialDiffeomorph
    (hequiv : ∀ q g, uFun (op g • q) = op (ρ g) • uFun q) (b₀ : B)
    (σ : PartialDiffeomorph IGtilde IG Gtilde G ∞) (hσ : EqOn ρ σ σ.source) :
    PartialDiffeomorph (IB.prod IGtilde) (IB.prod IG)
      (ManifoldTotalSpace Gtilde Q) (ManifoldTotalSpace G P) ∞ where
  toFun := uFun
  invFun := localInv uFun b₀ σ
  source := {q | manifoldProj Q q ∈ trivBase Gtilde Q b₀ ∩ trivBase G P b₀ ∧
    (trivCoord Q b₀ q).snd ∈ σ.source}
  target := {p | manifoldProj P p ∈ trivBase Gtilde Q b₀ ∩ trivBase G P b₀ ∧
    localInvCoord uFun b₀ p ∈ σ.target}
  map_source' q hq := ⟨Set.mem_of_eq_of_mem (hproj q) hq.left, by
    rw [localInvCoord_apply uFun hproj hequiv b₀ q hq.left, hσ hq.right]
    exact σ.map_source hq.right⟩
  map_target' p hp :=
    ⟨Set.mem_of_eq_of_mem (manifoldProj_localInv uFun σ hp.left.left) hp.left, by
      rw [trivCoord_localInv_snd uFun σ hp.left.left]
      exact σ.map_target hp.right⟩
  left_inv' q hq := by
    have h : σ.invFun (localInvCoord uFun b₀ (uFun q)) = (trivCoord Q b₀ q).snd := by
      rw [localInvCoord_apply uFun hproj hequiv b₀ q hq.left, hσ hq.right]
      exact σ.left_inv hq.right
    rw [localInv, h, hproj, mk_proj_snd_trivCoord hq.left.left, trivInv_trivCoord hq.left.left]
  right_inv' p hp := by
    have hq : manifoldProj Q (localInv uFun b₀ σ p) ∈ trivBase Gtilde Q b₀ ∩ trivBase G P b₀ :=
      Set.mem_of_eq_of_mem (manifoldProj_localInv uFun σ hp.left.left) hp.left
    have hρσ : ρ (σ.invFun (localInvCoord uFun b₀ p)) = localInvCoord uFun b₀ p :=
      (hσ (σ.map_target hp.right)).trans (σ.right_inv hp.right)
    have h : trivCoord P b₀ (uFun (localInv uFun b₀ σ p)) = trivCoord P b₀ p := by
      rw [equivariant_trivCoord uFun hproj hequiv b₀ _ hq,
        manifoldProj_localInv uFun σ hp.left.left, trivCoord_localInv_snd uFun σ hp.left.left,
        hρσ, localInvCoord, mul_inv_cancel_left, mk_proj_snd_trivCoord hp.left.right]
    have hP : manifoldProj P (uFun (localInv uFun b₀ σ p)) ∈ trivBase G P b₀ :=
      Set.mem_of_eq_of_mem (hproj _) hq.right
    rw [← trivInv_trivCoord hP, h, trivInv_trivCoord hp.left.right]
  open_source :=
    ((contMDiffOn_trivCoord_snd IB IGtilde b₀).continuousOn.mono
      (preimage_mono inter_subset_left)).isOpen_inter_preimage
      ((isOpen_trivBase_inter b₀).preimage (contMDiff_manifoldProj IB IGtilde).continuous)
      σ.open_source
  open_target :=
    (contMDiffOn_localInvCoord uFun hu_smooth hproj b₀).continuousOn.isOpen_inter_preimage
      ((isOpen_trivBase_inter b₀).preimage (contMDiff_manifoldProj IB IG).continuous)
      σ.open_target
  contMDiffOn_toFun := hu_smooth.contMDiffOn
  contMDiffOn_invFun := contMDiffOn_localInv uFun hu_smooth hproj b₀ σ

omit [IsManifold IB ∞ B] [LieGroup IGtilde ∞ Gtilde] in
/-- A smooth `ρ`-equivariant bundle map over the identity of the base is a local diffeomorphism
as soon as `ρ` is one. -/
private lemma isLocalDiffeomorphAt_of_equivariant
    (hequiv : ∀ q g, uFun (op g • q) = op (ρ g) • uFun q)
    (hρ_ld : IsLocalDiffeomorph IGtilde IG ∞ ρ)
    (q₀ : ManifoldTotalSpace Gtilde Q) :
    IsLocalDiffeomorphAt (IB.prod IGtilde) (IB.prod IG) ∞ uFun q₀ := by
  have hρ_at := hρ_ld (trivCoord Q (manifoldProj Q q₀) q₀).snd
  -- `ρ` agrees with the inverse of its chosen local inverse.
  have hσ : EqOn ρ hρ_at.localInverse.symm hρ_at.localInverse.symm.source := fun g hg ↦ by
    have h := hρ_at.localInverse_right_inv (hρ_at.localInverse.map_target hg)
    rw [hρ_at.localInverse.right_inv hg] at h
    exact h
  exact (equivariantPartialDiffeomorph uFun hu_smooth hproj hequiv (manifoldProj Q q₀)
    hρ_at.localInverse.symm hσ).isLocalDiffeomorphAt (IB.prod IGtilde) (IB.prod IG) ∞
    ⟨⟨FiberBundle.mem_baseSet_trivializationAt Gtilde Q _,
      FiberBundle.mem_baseSet_trivializationAt G P _⟩, hρ_at.localInverse_mem_target⟩

end EquivariantLocalDiffeomorph

/-- A smooth `SpinorStructure` over a covering homomorphism `ρ : Gtilde →ₜ* G` that is a local
diffeomorphism gives a `SmoothSpinorMap`. For finite-dimensional Lie groups the hypothesis
`hρ_ld` follows from `hρ_cov` by `MonoidHom.isLocalDiffeomorph_of_isLocalHomeomorph`. -/
def SpinorStructure.toSmoothSpinorMap
    [IsTopologicalGroup G] [IsTopologicalGroup Gtilde] [PreconnectedSpace G]
    [PathConnectedSpace (TotalSpace G P)]
    {ρ : Gtilde →ₜ* G} (hρ_cov : IsCoveringMap ρ)
    (hρ_ld : IsLocalDiffeomorph IGtilde IG ∞ ρ)
    (S : SpinorStructure ρ P)
    [Nonempty (TotalSpace Gtilde S.Q)]
    [ContMDiffFiberBundle ∞ Gtilde S.Q IB IGtilde]
    (hu_smooth : ContMDiff (IB.prod IGtilde) (IB.prod IG) ∞
      (fun q : ManifoldTotalSpace Gtilde S.Q ↦
        ManifoldTotalSpace.homeomorph G P
          (S.uTotal ((ManifoldTotalSpace.homeomorph Gtilde S.Q).symm q)))) :
    SmoothSpinorMap IB IGtilde IG ρ.toMonoidHom S.Q P := by
  let _ := S.topTotal
  let _ := S.topFiber
  let _ := S.fiberBundle
  let _ := S.mulAction
  let _ := S.principalBundle
  let uFun : ManifoldTotalSpace Gtilde S.Q → ManifoldTotalSpace G P := fun q ↦
    ManifoldTotalSpace.homeomorph G P
      (S.uTotal ((ManifoldTotalSpace.homeomorph Gtilde S.Q).symm q))
  have hproj : ∀ q, manifoldProj P (uFun q) = manifoldProj S.Q q := fun q ↦ by
    simp only [manifoldProj, uFun, Homeomorph.symm_apply_apply]; rfl
  have hequiv : ∀ q g, uFun (op g • q) = op (ρ g) • uFun q := fun q g ↦ by
    simp only [uFun, ManifoldTotalSpace.homeomorph_symm_smul, ManifoldTotalSpace.smul_homeomorph]
    exact congrArg (ManifoldTotalSpace.homeomorph G P)
      (TotalSpace.ext rfl (heq_of_eq (S.equivariant _ _ g)))
  have hsurj : Function.Surjective uFun := by
    have hu_surj := isCoveringMap_surjective (S.isCoveringMap_uTotal hρ_cov)
    intro p
    obtain ⟨q, hq⟩ := hu_surj ((ManifoldTotalSpace.homeomorph G P).symm p)
    refine ⟨ManifoldTotalSpace.homeomorph Gtilde S.Q q, ?_⟩
    simp only [uFun, Homeomorph.symm_apply_apply, hq, Homeomorph.apply_symm_apply]
  exact
    { toFun := uFun
      isLocalDiffeomorph := fun q₀ ↦
        isLocalDiffeomorphAt_of_equivariant uFun hu_smooth hproj hequiv hρ_ld q₀
      surjective := hsurj
      rho_isLocalDiffeomorph := hρ_ld
      rho_surjective := isCoveringMap_surjective hρ_cov
      proj_eq := hproj
      equivariant := hequiv }

/-- Predicate stating that a pointwise `𝔤`-valued 1-form `A` satisfies all axioms of Definition
5.1: `C^∞` smoothness on `TP`, vertical reproduction, and right `Ad`-equivariance. -/
def IsConnectionForm
    (P : B → Type*) [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
    [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)]
    [ContMDiffFiberBundle ∞ G P IB IG]
    (A : ∀ x : ManifoldTotalSpace G P, TangentSpace (IB.prod IG) x →L[ℝ] GroupLieAlgebra IG G) :
    Prop :=
  ContMDiff (IB.prod IG).tangent 𝓘(ℝ, EG) ∞
      (fun v : TangentBundle (IB.prod IG) (ManifoldTotalSpace G P) ↦ show EG from A v.proj v.snd) ∧
    (∀ x ξ, A x (rightFundamentalVectorField (IB.prod IG) ξ x) = ξ) ∧
    (∀ x (g : G) v,
      A (op g • x)
          (mfderiv (IB.prod IG) (IB.prod IG) (fun y : ManifoldTotalSpace G P ↦ op g • y) x v) =
        adjointContinuousLinearMap (I := IG) g⁻¹ (A x v))

/-- The pulled-back `𝔤̃`-valued 1-form `Â = (ρ_{*e})⁻¹ ∘ u^* A` on `Q` of
Proposition 9.1. -/
def liftForm {ρ : Gtilde →* G} (u : SmoothSpinorMap IB IGtilde IG ρ Q P)
    (A : ∀ x : ManifoldTotalSpace G P, TangentSpace (IB.prod IG) x →L[ℝ] GroupLieAlgebra IG G)
    (q : ManifoldTotalSpace Gtilde Q) :
    TangentSpace (IB.prod IGtilde) q →L[ℝ] GroupLieAlgebra IGtilde Gtilde :=
  u.lieEquiv.symm.toContinuousLinearMap.comp
    ((A (u.toFun q)).comp (mfderiv (IB.prod IGtilde) (IB.prod IG) u.toFun q))

omit [IsManifold IB ∞ B] [LieGroup IG ∞ G] [LieGroup IGtilde ∞ Gtilde]
  [ContMDiffFiberBundle ∞ G P IB IG] [ContMDiffFiberBundle ∞ Gtilde Q IB IGtilde] in
/-- On the source of a local inverse `s` of `u`, the form `A` is recovered from its lift:
`A_y w = ρ_{*e} (Â_{s y} (s_* w))`, because `u ∘ s` is the identity there. -/
private lemma apply_eq_lieEquiv_liftForm_localInverse {ρ : Gtilde →* G}
    (u : SmoothSpinorMap IB IGtilde IG ρ Q P)
    (A : ∀ x : ManifoldTotalSpace G P, TangentSpace (IB.prod IG) x →L[ℝ] GroupLieAlgebra IG G)
    {q₀ : ManifoldTotalSpace Gtilde Q}
    (hld : IsLocalDiffeomorphAt (IB.prod IGtilde) (IB.prod IG) ∞ u.toFun q₀)
    (y : ManifoldTotalSpace G P) (hy : y ∈ hld.localInverse.source)
    (w : TangentSpace (IB.prod IG) y) :
    A y w = u.lieEquiv (liftForm u A (hld.localInverse y)
      (mfderiv (IB.prod IG) (IB.prod IGtilde) hld.localInverse y w)) := by
  let s := hld.localInverse
  have hright_eq : u.toFun ∘ s =ᶠ[𝓝 y] id :=
    Filter.eventually_of_mem (hld.localInverse_open_source.mem_nhds hy)
      fun _ hy' ↦ hld.localInverse_right_inv hy'
  have hs_diff : MDifferentiableAt (IB.prod IG) (IB.prod IGtilde) s y :=
    (hld.contMDiffOn_localInverse.contMDiffAt
      (hld.localInverse_open_source.mem_nhds hy)).mdifferentiableAt (by simp)
  -- Transport along `u (s y) = y`, comparing tangent vectors in the model space `EB × EG`.
  have haux : ∀ (y' : ManifoldTotalSpace G P) (_ : y = y') (w' : TangentSpace (IB.prod IG) y')
      (_ : (show EB × EG from w') = (show EB × EG from w)), A y' w' = A y w := by
    rintro _ rfl w' hw; exact congrArg (A y) hw
  have hcomp_eq : mfderiv (IB.prod IG) (IB.prod IG) (u.toFun ∘ s) y =
      (mfderiv (IB.prod IGtilde) (IB.prod IG) u.toFun (s y)).comp
        (mfderiv (IB.prod IG) (IB.prod IGtilde) s y) :=
    mfderiv_comp y (u.contMDiff.mdifferentiable (by simp) (s y)) hs_diff
  have hvec : (show EB × EG from mfderiv (IB.prod IGtilde) (IB.prod IG) u.toFun (s y)
      (mfderiv (IB.prod IG) (IB.prod IGtilde) s y w)) = (show EB × EG from w) := by
    have h1 := congrArg (fun f ↦ f w) (hcomp_eq.symm.trans hright_eq.mfderiv_eq)
    rw [mfderiv_id] at h1
    exact h1
  simp only [liftForm, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.apply_symm_apply]
  exact (haux (u.toFun (s y)) (hld.localInverse_right_inv hy).symm _ hvec).symm

/-- Smoothness descends along a `SmoothSpinorMap`: if the lift `Â` of `A` is smooth on `TQ` then
`A` is smooth on `TP`. Near any point `A` is `ρ_{*e} ∘ Â ∘ s_*` for a smooth local inverse `s` of
`u`. -/
private lemma contMDiff_of_liftForm_contMDiff {ρ : Gtilde →* G}
    (u : SmoothSpinorMap IB IGtilde IG ρ Q P)
    (A : ∀ x : ManifoldTotalSpace G P, TangentSpace (IB.prod IG) x →L[ℝ] GroupLieAlgebra IG G)
    (hAhat : ContMDiff (IB.prod IGtilde).tangent 𝓘(ℝ, EGtilde) ∞
      (fun v : TangentBundle (IB.prod IGtilde) (ManifoldTotalSpace Gtilde Q) ↦
        show EGtilde from liftForm u A v.proj v.snd)) :
    ContMDiff (IB.prod IG).tangent 𝓘(ℝ, EG) ∞
      (fun v : TangentBundle (IB.prod IG) (ManifoldTotalSpace G P) ↦
        show EG from A v.proj v.snd) := by
  intro v₀
  obtain ⟨q₀, hq₀⟩ := u.surjective v₀.proj
  have hld := u.isLocalDiffeomorph q₀
  let s := hld.localInverse
  have hv₀_mem : v₀.proj ∈ s.source := hq₀ ▸ hld.localInverse_mem_source
  have hs_at : ContMDiffAt (IB.prod IG) (IB.prod IGtilde) ∞ s v₀.proj :=
    hld.contMDiffOn_localInverse.contMDiffAt (hld.localInverse_open_source.mem_nhds hv₀_mem)
  let F : TangentBundle (IB.prod IG) (ManifoldTotalSpace G P) → EG :=
    (fun w : EGtilde ↦ (u.lieEquiv.toContinuousLinearMap : EGtilde →L[ℝ] EG) w) ∘
      (fun v : TangentBundle (IB.prod IGtilde) (ManifoldTotalSpace Gtilde Q) ↦
        show EGtilde from liftForm u A v.proj v.snd) ∘
      tangentMap (IB.prod IG) (IB.prod IGtilde) s
  have hcomp_smooth : ContMDiffAt (IB.prod IG).tangent 𝓘(ℝ, EG) ∞ F v₀ :=
    ((show EGtilde →L[ℝ] EG from u.lieEquiv.toContinuousLinearMap).contMDiff.contMDiffAt).comp v₀
      ((hAhat _).comp v₀ (hs_at.contMDiffAt_tangentMap (by simp)))
  refine hcomp_smooth.congr_of_eventuallyEq ?_
  have hopen : IsOpen ((TotalSpace.proj :
      TangentBundle (IB.prod IG) (ManifoldTotalSpace G P) → ManifoldTotalSpace G P) ⁻¹' s.source) :=
    hld.localInverse_open_source.preimage
      (FiberBundle.continuous_proj (EB × EG) (TangentSpace (IB.prod IG)))
  filter_upwards [hopen.mem_nhds hv₀_mem] with v hv
  exact apply_eq_lieEquiv_liftForm_localInverse u A hld v.proj hv v.snd

/-- **Proposition 9.1**: Let `A` be any `𝔤`-valued 1-form on `P` and define
`Â = (ρ_{*e})⁻¹ ∘ u^* A` on `Q`. Then `Â` is a smooth (`C^∞`) connection form on `Q` if and only
if `A` is a smooth (`C^∞`) connection form on `P`. -/
theorem isConnectionForm_lift_iff {ρ : Gtilde →* G} (u : SmoothSpinorMap IB IGtilde IG ρ Q P)
    (A : ∀ x : ManifoldTotalSpace G P, TangentSpace (IB.prod IG) x →L[ℝ] GroupLieAlgebra IG G) :
    IsConnectionForm (IB := IB) (IG := IGtilde) Q (liftForm u A) ↔
      IsConnectionForm (IB := IB) (IG := IG) P A := by
  constructor
  · rintro ⟨hsmooth, hver, hequiv⟩
    refine ⟨contMDiff_of_liftForm_contMDiff u A hsmooth, fun x ξ ↦ ?_, fun x g v ↦ ?_⟩
    · -- Vertical vectors: use `u_*(ξ♯) = (ρ_{*e} ξ)♯` and surjectivity of `u`.
      obtain ⟨q, rfl⟩ := u.surjective x
      have h1 := hver q (u.lieEquiv.symm ξ)
      simp only [liftForm, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
        u.mfderiv_fundamental] at h1
      simpa using congrArg u.lieEquiv h1
    · -- Equivariance: lift `x`, `g` and `v` through `u`, `ρ` and `u_*`.
      obtain ⟨q, rfl⟩ := u.surjective x
      obtain ⟨gt, rfl⟩ := u.rho_surjective g
      let vt := (u.derivEquiv q).symm v
      have hvt : mfderiv (IB.prod IGtilde) (IB.prod IG) u.toFun q vt = v :=
        (u.derivEquiv_apply q vt).symm.trans ((u.derivEquiv q).apply_symm_apply v)
      have h1 := hequiv q gt vt
      simp only [liftForm, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe] at h1
      rw [u.apply_mfderiv_smul A q gt vt, hvt, ← u.lieEquiv_symm_adjoint] at h1
      exact u.lieEquiv.symm.injective h1
  · rintro ⟨hsmooth, hver, hequiv⟩
    refine ⟨?_, fun q ξ ↦ ?_, fun q g v ↦ ?_⟩
    · exact ((show EG →L[ℝ] EGtilde from u.lieEquiv.symm.toContinuousLinearMap).contMDiff.comp
        (hsmooth.comp (u.contMDiff.contMDiff_tangentMap (by simp))))
    · simp only [liftForm, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
        u.mfderiv_fundamental, hver, ContinuousLinearEquiv.symm_apply_apply]
    · simp only [liftForm, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
      rw [u.apply_mfderiv_smul A q g v, hequiv, u.lieEquiv_symm_adjoint]

/-- Lift a smooth `PrincipalConnectionForm` `A` on `P` to `Q` (forward direction of Prop 9.1). -/
def PrincipalConnectionForm.liftToSpinor {ρ : Gtilde →* G}
    (u : SmoothSpinorMap IB IGtilde IG ρ Q P)
    (A : PrincipalConnectionForm (G := G) IB IG P) :
    PrincipalConnectionForm (G := Gtilde) IB IGtilde Q :=
  have h := (isConnectionForm_lift_iff u A.toFun).mpr
    ⟨A.contMDiff_toFun, A.reproduces_fundamental, A.equivariant⟩
  ⟨liftForm u A.toFun, h.left, h.right.left, h.right.right⟩

/-- Two points of `Q` in the same fibre over `B` differ by the action of an element of `G̃`. -/
private lemma exists_smul_eq_of_manifoldProj_eq (q₁ q₂ : ManifoldTotalSpace Gtilde Q)
    (hproj : manifoldProj Q q₁ = manifoldProj Q q₂) : ∃ k : Gtilde, q₂ = op k • q₁ := by
  let q₁' := (ManifoldTotalSpace.homeomorph Gtilde Q).symm q₁
  let q₂' := (ManifoldTotalSpace.homeomorph Gtilde Q).symm q₂
  let k := division Gtilde q₁'.snd (cast (congrArg Q hproj.symm) q₂'.snd)
  refine ⟨k, ?_⟩
  apply (ManifoldTotalSpace.homeomorph Gtilde Q).symm.injective
  have h1 : TotalSpace.mk' Gtilde q₁'.proj (op k • q₁'.snd) =
      TotalSpace.mk' Gtilde q₁'.proj (cast (congrArg Q hproj.symm) q₂'.snd) :=
    TotalSpace.ext rfl (heq_of_eq (smul_division _ _))
  have h2 : TotalSpace.mk' Gtilde q₁'.proj (cast (congrArg Q hproj.symm) q₂'.snd) = q₂' :=
    TotalSpace.ext hproj (cast_heq _ _)
  rw [ManifoldTotalSpace.homeomorph_symm_smul]
  exact (h1.trans h2).symm

omit [IsManifold IB ∞ B] [LieGroup IG ∞ G] [LieGroup IGtilde ∞ Gtilde]
  [ContMDiffFiberBundle ∞ G P IB IG] [ContMDiffFiberBundle ∞ Gtilde Q IB IGtilde] in
/-- If `u(q · k) = u(q)` then `k ∈ ker ρ`, because `G` acts freely on `P`. -/
private lemma SmoothSpinorMap.mem_ker_of_toFun_smul_eq {ρ : Gtilde →* G}
    (u : SmoothSpinorMap IB IGtilde IG ρ Q P) (q : ManifoldTotalSpace Gtilde Q) (k : Gtilde)
    (h : u.toFun (op k • q) = u.toFun q) : k ∈ ρ.ker := by
  have h1 : u.toFun q = op (ρ k) • u.toFun q := h.symm.trans (u.equivariant q k)
  have h2 := congrArg (ManifoldTotalSpace.homeomorph G P).symm h1
  rw [ManifoldTotalSpace.homeomorph_symm_smul] at h2
  have h3 : op (ρ k) • ((ManifoldTotalSpace.homeomorph G P).symm (u.toFun q)).snd =
      ((ManifoldTotalSpace.homeomorph G P).symm (u.toFun q)).snd :=
    (eq_of_heq ((TotalSpace.mk.injEq _ _ _ _).mp h2).right).symm
  exact (PrincipalBundle.smul_eq_self_iff (G := G)).mp h3

omit [ContMDiffFiberBundle ∞ G P IB IG] in
/-- The form `ρ_{*e} ∘ Â_q ∘ (u_{*q})⁻¹` on `T_{u(q)} P` does not depend on the choice of the
point `q` in a fibre of `u`. This is the key step of Proposition 9.3: two such points differ by
`k ∈ ker ρ`, and `Ad(k⁻¹)` is the identity by the Corollary to Proposition 9.2. -/
private lemma spinor_pushDown_indep {ρ : Gtilde →* G}
    (u : SmoothSpinorMap IB IGtilde IG ρ Q P)
    (Ahat : PrincipalConnectionForm (G := Gtilde) IB IGtilde Q)
    (q₁ q₂ : ManifoldTotalSpace Gtilde Q) (hq : u.toFun q₁ = u.toFun q₂)
    (v : TangentSpace (IB.prod IG) (u.toFun q₁)) :
    u.lieEquiv (Ahat.toFun q₁ ((u.derivEquiv q₁).symm v)) =
      u.lieEquiv (Ahat.toFun q₂ ((u.derivEquiv q₂).symm
        (tangentSpaceCast (IB.prod IG) (u.toFun q₁) (u.toFun q₂) v))) := by
  have hproj : manifoldProj Q q₁ = manifoldProj Q q₂ := by
    rw [← u.proj_eq q₁, ← u.proj_eq q₂, hq]
  obtain ⟨k, rfl⟩ := exists_smul_eq_of_manifoldProj_eq q₁ q₂ hproj
  have hk_ker : k ∈ ρ.ker := u.mem_ker_of_toFun_smul_eq q₁ k hq.symm
  have hAd_k : adjointContinuousLinearMap (I := IGtilde) k⁻¹ =
      ContinuousLinearMap.id ℝ (GroupLieAlgebra IGtilde Gtilde) := by
    have hρ_inj : Function.Injective (ρ.groupLieAlgebraMap IGtilde IG) := by
      intro ξ₁ ξ₂ h
      apply u.lieEquiv.injective
      rw [u.lieEquiv_apply, u.lieEquiv_apply]
      exact h
    exact ker_le_ker_adjoint ρ hρ_inj (ρ.ker.inv_mem hk_ker)
  have hpush : (u.derivEquiv (op k • q₁)).symm
      (tangentSpaceCast (IB.prod IG) (u.toFun q₁) (u.toFun (op k • q₁)) v) =
      mfderiv (IB.prod IGtilde) (IB.prod IGtilde)
        (fun y : ManifoldTotalSpace Gtilde Q ↦ op k • y) q₁ ((u.derivEquiv q₁).symm v) := by
    apply (u.derivEquiv (op k • q₁)).injective
    rw [ContinuousLinearEquiv.apply_symm_apply, u.derivEquiv_apply]
    have hfun : u.toFun ∘ (fun y : ManifoldTotalSpace Gtilde Q ↦ op k • y) = u.toFun := by
      funext y
      rw [Function.comp_apply, u.equivariant, show ρ k = 1 from hk_ker, op_one, one_smul]
    have hd1 := (u.contMDiff.mdifferentiable (by simp) (op k • q₁)).hasMFDerivAt
    have hd2 := (((TauCeti.PrincipalBundle.contMDiff_op_smul (n := ∞) (IB := IB) (IG := IGtilde)
      (P := Q)).comp (contMDiff_id.prodMk (contMDiff_const (c := k)))).mdifferentiable (by simp)
      q₁).hasMFDerivAt
    have hhasL := hd1.comp q₁ hd2
    have hhasR := (u.contMDiff.mdifferentiable (by simp) q₁).hasMFDerivAt
    rw [hfun] at hhasL
    have hval := congrArg (fun f ↦ f ((u.derivEquiv q₁).symm v))
      (hhasL.mfderiv.symm.trans hhasR.mfderiv)
    have h1 : mfderiv (IB.prod IGtilde) (IB.prod IG) u.toFun q₁ ((u.derivEquiv q₁).symm v) = v :=
      (u.derivEquiv_apply q₁ _).symm.trans ((u.derivEquiv q₁).apply_symm_apply v)
    exact (hval.trans (congrArg (tangentSpaceCast (IB.prod IG) _ _) h1)).symm
  rw [hpush, Ahat.equivariant, hAd_k, ContinuousLinearMap.id_apply]

/-- The form on `P` underlying `PrincipalConnectionForm.pushDown`: at `x ∈ P`, choose `q` with
`u(q) = x` and transport `Â_q` along `u_{*q}` and `ρ_{*e}`. -/
private def pushDownFun {ρ : Gtilde →* G} (u : SmoothSpinorMap IB IGtilde IG ρ Q P)
    (Ahat : PrincipalConnectionForm (G := Gtilde) IB IGtilde Q) (x : ManifoldTotalSpace G P) :
    TangentSpace (IB.prod IG) x →L[ℝ] GroupLieAlgebra IG G :=
  let q := (u.surjective x).choose
  (u.lieEquiv.toContinuousLinearMap.comp
    ((Ahat.toFun q).comp (u.derivEquiv q).symm.toContinuousLinearMap)).comp
    (tangentSpaceCast (IB.prod IG) x (u.toFun q)).toContinuousLinearMap

omit [ContMDiffFiberBundle ∞ G P IB IG] in
/-- The form `pushDownFun u Â` on `P` lifts back to `Â`. -/
private lemma liftForm_pushDownFun {ρ : Gtilde →* G} (u : SmoothSpinorMap IB IGtilde IG ρ Q P)
    (Ahat : PrincipalConnectionForm (G := Gtilde) IB IGtilde Q) :
    liftForm u (pushDownFun u Ahat) = Ahat.toFun := by
  funext q; ext v
  simp only [liftForm, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
  let q' := (u.surjective (u.toFun q)).choose
  have hq' : u.toFun q' = u.toFun q := (u.surjective (u.toFun q)).choose_spec
  have hind := spinor_pushDown_indep u Ahat q q' hq'.symm
    (mfderiv (IB.prod IGtilde) (IB.prod IG) u.toFun q v)
  have h1 : (u.derivEquiv q).symm (mfderiv (IB.prod IGtilde) (IB.prod IG) u.toFun q v) = v := by
    rw [← u.derivEquiv_apply]; exact (u.derivEquiv q).symm_apply_apply v
  rw [h1] at hind
  -- Unfold `pushDownFun` at `u q`, whose chosen preimage is `q'`.
  change u.lieEquiv.symm (u.lieEquiv (Ahat.toFun q' ((u.derivEquiv q').symm
    (tangentSpaceCast (IB.prod IG) (u.toFun q) (u.toFun q')
      (mfderiv (IB.prod IGtilde) (IB.prod IG) u.toFun q v))))) = Ahat.toFun q v
  rw [← hind, ContinuousLinearEquiv.symm_apply_apply]

/-- **Proposition 9.3** (existence): any smooth connection form `Â` on the spinor bundle `Q`
is `(ρ_{*e})⁻¹ ∘ u^* A` for a smooth connection form `A` on `P`, namely `A = Â.pushDown u`.
See `PrincipalConnectionForm.liftToSpinor_pushDown` and
`PrincipalConnectionForm.pushDown_unique`. -/
def PrincipalConnectionForm.pushDown {ρ : Gtilde →* G}
    (u : SmoothSpinorMap IB IGtilde IG ρ Q P)
    (Ahat : PrincipalConnectionForm (G := Gtilde) IB IGtilde Q) :
    PrincipalConnectionForm (G := G) IB IG P :=
  have h : IsConnectionForm (IB := IB) (IG := IG) P (pushDownFun u Ahat) :=
    (isConnectionForm_lift_iff u (pushDownFun u Ahat)).mp (by
      rw [liftForm_pushDownFun]
      exact ⟨Ahat.contMDiff_toFun, Ahat.reproduces_fundamental, Ahat.equivariant⟩)
  ⟨pushDownFun u Ahat, h.left, h.right.left, h.right.right⟩

/-- **Proposition 9.3** (the push-down lifts back): `Â.pushDown u` lifts to `Â`. -/
theorem PrincipalConnectionForm.liftToSpinor_pushDown {ρ : Gtilde →* G}
    (u : SmoothSpinorMap IB IGtilde IG ρ Q P)
    (Ahat : PrincipalConnectionForm (G := Gtilde) IB IGtilde Q) :
    (Ahat.pushDown u).liftToSpinor u = Ahat := by
  ext q v
  exact congrArg (fun f ↦ f q v) (liftForm_pushDownFun u Ahat)

/-- **Proposition 9.3 (uniqueness)**: Two smooth connections on `P` with the same spinor lift
coincide. -/
theorem PrincipalConnectionForm.pushDown_unique {ρ : Gtilde →* G}
    (u : SmoothSpinorMap IB IGtilde IG ρ Q P)
    (A₁ A₂ : PrincipalConnectionForm (G := G) IB IG P)
    (h : A₁.liftToSpinor u = A₂.liftToSpinor u) : A₁ = A₂ := by
  ext x v
  obtain ⟨q, rfl⟩ := u.surjective x
  let vt := (u.derivEquiv q).symm v
  have hvt : mfderiv (IB.prod IGtilde) (IB.prod IG) u.toFun q vt = v :=
    (u.derivEquiv_apply q vt).symm.trans ((u.derivEquiv q).apply_symm_apply v)
  have h1 := congrArg (fun A : PrincipalConnectionForm (G := Gtilde) IB IGtilde Q ↦ A.toFun q vt) h
  -- Evaluate both lifted forms on `vt` and cancel `u.lieEquiv.symm`.
  change u.lieEquiv.symm (A₁.toFun (u.toFun q)
      (mfderiv (IB.prod IGtilde) (IB.prod IG) u.toFun q vt)) =
    u.lieEquiv.symm (A₂.toFun (u.toFun q)
      (mfderiv (IB.prod IGtilde) (IB.prod IG) u.toFun q vt)) at h1
  rw [hvt] at h1
  exact u.lieEquiv.symm.injective h1

/-- **Proposition 9.4 (infinitesimal horizontal lift compatibility)**: For `Â = A.liftToSpinor u`,
`u_*(σ̂_q w) = σ_{u q} w` for every `q ∈ Q` and `w ∈ T_{π q} B`. -/
theorem spinor_horizontalLift_comp {ρ : Gtilde →* G}
    (u : SmoothSpinorMap IB IGtilde IG ρ Q P)
    (A : PrincipalConnectionForm (G := G) IB IG P)
    (q : ManifoldTotalSpace Gtilde Q) (w : TangentSpace IB (manifoldProj Q q)) :
    mfderiv (IB.prod IGtilde) (IB.prod IG) u.toFun q
        ((A.liftToSpinor u).horizontalLift q w) =
      A.horizontalLift (u.toFun q) (u.proj_eq q ▸ w) := by
  refine A.eq_horizontalLift_of_hor_of_proj (u.toFun q) ?_ ?_
  · apply u.lieEquiv.symm.injective
    rw [map_zero]
    exact (A.liftToSpinor u).apply_horizontalLift q w
  · have hcomp := mfderiv_comp q
      ((TauCeti.ManifoldTotalSpace.contMDiff_proj (n := ∞) (F := G) (E := P) (IB := IB)
        (IF := IG)).mdifferentiable (by simp) (u.toFun q))
      (u.contMDiff.mdifferentiable (by simp) q)
    have hval := congrArg (fun f ↦ f ((A.liftToSpinor u).horizontalLift q w)) hcomp.symm
    rw [ContinuousLinearMap.comp_apply] at hval
    rw [hval]
    have h1 : ∀ (f : ManifoldTotalSpace Gtilde Q → B) (_ : f = manifoldProj Q)
        (hq : f q = manifoldProj Q q),
        mfderiv (IB.prod IGtilde) IB f q ((A.liftToSpinor u).horizontalLift q w) = hq ▸ w := by
      rintro _ rfl hq; exact (A.liftToSpinor u).mfderiv_proj_horizontalLift q w
    exact h1 (manifoldProj P ∘ u.toFun) (funext u.proj_eq) (u.proj_eq q)

/-- **Proposition 9.4 (parallel-transport curve compatibility)**: If `αQ : ℝ → Q` is a `C¹`
horizontal curve over `α : ℝ → B` for `Â = A.liftToSpinor u` (meaning `π_Q ∘ αQ = α` and
`Â(αQ'(t)) = 0`), then `u ∘ αQ` is a `C¹` horizontal curve over `α` for `A` starting at
`u(αQ(0))`, with velocity `(u ∘ αQ)'(t) = σ_{u(αQ(t))}(α'(t))` at every `t`. -/
theorem spinor_horizontalCurve_comp {ρ : Gtilde →* G}
    (u : SmoothSpinorMap IB IGtilde IG ρ Q P)
    (A : PrincipalConnectionForm (G := G) IB IG P)
    (α : ℝ → B) (αQ : ℝ → ManifoldTotalSpace Gtilde Q)
    (hαQ_diff : ∀ t, MDifferentiableAt 𝓘(ℝ, ℝ) (IB.prod IGtilde) αQ t)
    (hproj : ∀ t, manifoldProj Q (αQ t) = α t)
    (hhor : ∀ t, (A.liftToSpinor u).toFun (αQ t)
      (mfderiv 𝓘(ℝ, ℝ) (IB.prod IGtilde) αQ t 1) = 0) :
    (∀ t, manifoldProj P (u.toFun (αQ t)) = α t) ∧
      (∀ t, A.toFun (u.toFun (αQ t))
        (mfderiv 𝓘(ℝ, ℝ) (IB.prod IG) (u.toFun ∘ αQ) t 1) = 0) ∧
      (∀ t, mfderiv 𝓘(ℝ, ℝ) (IB.prod IG) (u.toFun ∘ αQ) t 1 =
        A.horizontalLift (u.toFun (αQ t))
          (mfderiv (IB.prod IG) IB (manifoldProj P) (u.toFun (αQ t))
            (mfderiv 𝓘(ℝ, ℝ) (IB.prod IG) (u.toFun ∘ αQ) t 1))) := by
  have hhorP : ∀ t, A.toFun (u.toFun (αQ t))
      (mfderiv 𝓘(ℝ, ℝ) (IB.prod IG) (u.toFun ∘ αQ) t 1) = 0 := by
    intro t
    have hcomp := mfderiv_comp t (u.contMDiff.mdifferentiable (by simp) (αQ t)) (hαQ_diff t)
    have hval := congrArg (fun f ↦ f 1) hcomp
    rw [ContinuousLinearMap.comp_apply] at hval
    rw [hval]
    apply u.lieEquiv.symm.injective
    rw [map_zero]
    exact hhor t
  refine ⟨fun t ↦ (u.proj_eq (αQ t)).trans (hproj t), hhorP, fun t ↦ ?_⟩
  exact A.eq_horizontalLift_of_hor_of_proj (u.toFun (αQ t)) (hhorP t) rfl

end SpinorConnections

/-! ### Proposition 10.4 (Subsection 10.2) and the example of Subsection 14.1 -/

section Prop10_4

variable {B G Gtilde : Type*}
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup IG ∞ G]
  {EGtilde : Type*} [NormedAddCommGroup EGtilde] [NormedSpace ℝ EGtilde]
  {HGtilde : Type*} [TopologicalSpace HGtilde] {IGtilde : ModelWithCorners ℝ EGtilde HGtilde}
  [Group Gtilde] [TopologicalSpace Gtilde] [ChartedSpace HGtilde Gtilde] [LieGroup IGtilde ∞ Gtilde]

omit [IsManifold IB ∞ B] [LieGroup IGtilde ∞ Gtilde] in
/-- The coordinate expression `(m, g̃) ↦ (m, ζ m * ρ g̃)` of the twisted spinor map is
differentiable at `(m, 1)`. -/
private lemma mdifferentiableAt_twistedProd
    (ρ : Gtilde →* G) (hρ : ContMDiff IGtilde IG ∞ ρ)
    (ζ : B → G) {m : B} (hζ : MDifferentiableAt IB IG ζ m) :
    MDifferentiableAt (IB.prod IGtilde) (IB.prod IG)
      (fun p : B × Gtilde ↦ (p.fst, ζ p.fst * ρ p.snd)) (m, 1) := by
  refine mdifferentiableAt_fst.prodMk ?_
  have hmul := (contMDiff_mul (I := IG) (n := ∞)).mdifferentiable (by simp) (ζ m, ρ 1)
  exact hmul.comp (m, 1) ((hζ.comp (m, 1) mdifferentiableAt_fst).prodMk
    ((hρ.mdifferentiable (by simp) 1).comp (m, 1) mdifferentiableAt_snd))

/-- The left Maurer-Cartan form at `a` undoes the derivative at `1` of left translation by
`a`. -/
private lemma leftMaurerCartan_cast_mfderiv_mul_left (a : G) (Y : GroupLieAlgebra IG G) :
    leftMaurerCartan IG a (tangentSpaceCast IG (a * 1) a
      (mfderiv IG IG (fun h : G ↦ a * h) 1 Y)) = Y := by
  have hd1 : HasMFDerivAt IG IG (fun h : G ↦ a⁻¹ * h) (a * 1) (leftMaurerCartan IG a) := by
    rw [mul_one]
    exact ((contMDiff_mul_left (I := IG) (n := ∞) (a := a⁻¹)).mdifferentiable
      (by simp) _).hasMFDerivAt
  have hd2 := ((contMDiff_mul_left (I := IG) (n := ∞) (a := a)).mdifferentiable
    (by simp) 1).hasMFDerivAt
  have hid : ((fun h : G ↦ a⁻¹ * h) ∘ fun h : G ↦ a * h) = id := by funext h; simp
  have hc := hd1.comp (1 : G) hd2
  rw [hid] at hc
  exact congrArg (fun f ↦ f Y) (hc.mfderiv.symm.trans (mfderiv_id (I := IG) (x := (1 : G))))

omit [IsManifold IB ∞ B] [LieGroup IGtilde ∞ Gtilde] in
/-- The differential at `(m, 1)` of the coordinate expression `(y, g̃) ↦ (y, ζ y * ρ g̃)` of the
twisted spinor map. -/
private lemma mfderiv_twistedProd
    (ρ : Gtilde →* G) (hρ : ContMDiff IGtilde IG ∞ ρ)
    (lieEquiv : GroupLieAlgebra IGtilde Gtilde ≃L[ℝ] GroupLieAlgebra IG G)
    (hlie : ∀ ξ, lieEquiv ξ = ρ.groupLieAlgebraMap IGtilde IG ξ)
    (ζ : B → G) {m : B} (hζ : MDifferentiableAt IB IG ζ m)
    (v : TangentSpace IB m) (X : GroupLieAlgebra IGtilde Gtilde) :
    mfderiv (IB.prod IGtilde) (IB.prod IG)
        (fun p : B × Gtilde ↦ (p.fst, ζ p.fst * ρ p.snd)) (m, (1 : Gtilde)) (v, X) =
      ((v, mfderiv IB IG ζ m v +
        tangentSpaceCast IG (ζ m * 1) (ζ m)
          (mfderiv IG IG (fun h : G ↦ ζ m * h) 1 (lieEquiv X))) :
        TangentSpace (IB.prod IG) (m, ζ m)) := by
  let Φ : B × Gtilde → B × G := fun p ↦ (p.fst, ζ p.fst * ρ p.snd)
  have hΦ_diff : MDifferentiableAt (IB.prod IGtilde) (IB.prod IG) Φ (m, 1) :=
    mdifferentiableAt_twistedProd ρ hρ ζ hζ
  let p₁ : TangentSpace (IB.prod IGtilde) (m, (1 : Gtilde)) :=
    (v, (0 : GroupLieAlgebra IGtilde Gtilde))
  let p₂ : TangentSpace (IB.prod IGtilde) (m, (1 : Gtilde)) := ((0 : TangentSpace IB m), X)
  have hsplit : ((v, X) : TangentSpace (IB.prod IGtilde) (m, (1 : Gtilde))) = p₁ + p₂ :=
    Prod.ext (add_zero v).symm (zero_add X).symm
  -- Split `(v, X)` into base and fibre tangent vectors.
  change mfderiv (IB.prod IGtilde) (IB.prod IG) Φ (m, (1 : Gtilde))
      ((v, X) : TangentSpace (IB.prod IGtilde) (m, (1 : Gtilde))) = _
  rw [hsplit, map_add]
  have h1 : mfderiv (IB.prod IGtilde) (IB.prod IG) Φ (m, 1) p₁ = (v, mfderiv IB IG ζ m v) := by
    have hinj := (hasMFDerivAt_id (I := IB) (x := m)).prodMk
      (hasMFDerivAt_const (I := IB) (I' := IGtilde) (1 : Gtilde) m)
    have hhas_comp := hΦ_diff.hasMFDerivAt.comp m hinj
    have hfun : Φ ∘ (fun y : B ↦ (id y, (1 : Gtilde))) = fun y : B ↦ (y, ζ y) := by
      funext y; simp [Φ, map_one]
    rw [hfun] at hhas_comp
    have hhas_prod := (hasMFDerivAt_id (I := IB) (x := m)).prodMk hζ.hasMFDerivAt
    exact congrArg (fun f ↦ f v) (hhas_comp.mfderiv.symm.trans hhas_prod.mfderiv)
  have h2 : mfderiv (IB.prod IGtilde) (IB.prod IG) Φ (m, 1) p₂ =
      (0, tangentSpaceCast IG (ζ m * 1) (ζ m)
        (mfderiv IG IG (fun h : G ↦ ζ m * h) 1 (lieEquiv X))) := by
    have hinj := (hasMFDerivAt_const (I := IGtilde) (I' := IB) m (1 : Gtilde)).prodMk
      (hasMFDerivAt_id (I := IGtilde) (x := (1 : Gtilde)))
    have hhas_comp := hΦ_diff.hasMFDerivAt.comp (1 : Gtilde) hinj
    have hhasL : HasMFDerivAt IG IG (fun h : G ↦ ζ m * h) (ρ 1)
        (mfderiv IG IG (fun h : G ↦ ζ m * h) 1) := by
      rw [map_one]
      exact ((contMDiff_mul_left (I := IG) (n := ∞) (a := ζ m)).mdifferentiable
        (by simp) 1).hasMFDerivAt
    have hhas_prod := (hasMFDerivAt_const (I := IGtilde) (I' := IB) m (1 : Gtilde)).prodMk
      (hhasL.comp (1 : Gtilde) (hρ.mdifferentiable (by simp) 1).hasMFDerivAt)
    have hval := congrArg (fun f ↦ f X) (hhas_comp.mfderiv.symm.trans hhas_prod.mfderiv)
    have hlieX : mfderiv IGtilde IG ρ 1 X = lieEquiv X := by
      rw [hlie, MonoidHom.groupLieAlgebraMap_apply]
    -- Substitute `ρ_* X = lieEquiv X` in the second coordinate.
    change mfderiv (IB.prod IGtilde) (IB.prod IG) Φ (m, 1) p₂ =
      (0, tangentSpaceCast IG (ζ m * 1) (ζ m)
        (mfderiv IG IG (fun h : G ↦ ζ m * h) 1 (mfderiv IGtilde IG ρ 1 X))) at hval
    rwa [hlieX] at hval
  rw [h1, h2]
  exact Prod.ext (add_zero v) rfl

omit [IsManifold IB ∞ B] [LieGroup IG ∞ G] in
/-- On the trivial bundle, the point with coordinates `p` is the translate by `p.snd` of the unit
section at `p.fst`. -/
private lemma trivial_op_smul_section (p : B × G) :
    let eP := ManifoldTotalSpace.diffeomorphProd (∞ : ℕ∞ω) B G IB IG
    op p.snd • eP.symm (p.fst, (1 : G)) = eP.symm p := by
  intro eP
  have h1 : eP.symm (p.fst, (1 : G)) =
      ManifoldTotalSpace.homeomorph G (Bundle.Trivial B G) ⟨p.fst, 1⟩ := by
    apply eP.injective
    -- Rewrite `eP (eP.symm _)` and `eP (homeomorph _)`.
    change eP (eP.symm (p.fst, 1)) =
      eP (ManifoldTotalSpace.homeomorph G (Bundle.Trivial B G) ⟨p.fst, 1⟩)
    rw [eP.apply_symm_apply, ManifoldTotalSpace.diffeomorphProd_homeomorph]
  have h2 : eP.symm p =
      ManifoldTotalSpace.homeomorph G (Bundle.Trivial B G) ⟨p.fst, p.snd⟩ := by
    apply eP.injective
    -- Rewrite `eP (eP.symm p)` and `eP (homeomorph _)`.
    change eP (eP.symm p) =
      eP (ManifoldTotalSpace.homeomorph G (Bundle.Trivial B G) ⟨p.fst, p.snd⟩)
    rw [eP.apply_symm_apply, ManifoldTotalSpace.diffeomorphProd_homeomorph]
  have hsmul : (op p.snd • (1 : G) : Bundle.Trivial B G p.fst) = p.snd := by
    have h := division_eq_iff.mp
      ((division_trivial (B := B) (G := G) (b := p.fst) (1 : G) (1 * p.snd)).trans
        (inv_mul_cancel_left 1 p.snd))
    rwa [one_mul] at h
  rw [h1, h2, ManifoldTotalSpace.smul_homeomorph]
  exact congrArg (ManifoldTotalSpace.homeomorph G (Bundle.Trivial B G))
    (TotalSpace.ext rfl (heq_of_eq hsmul))

omit [LieGroup IGtilde ∞ Gtilde] in
/-- **Proposition 10.4**: On the trivial bundles `P = B × G` and `Q = B × Gtilde`, let
`u_ζ(m, g̃) = (m, ζ(m) * ρ(g̃))` for a `C¹` map `ζ : B → G` and a `C^∞` homomorphism
`ρ : Gtilde →* G` with Lie-algebra isomorphism `ρ_{*e} : 𝔤̃ ≃L[ℝ] 𝔤`. For any smooth connection
form `A` on `Bundle.Trivial B G`, the pulled-back spinor connection `Â' = (ρ_{*e})⁻¹ ∘ u_ζ^* A`
satisfies at `(m, 1)`: `Â'_{(m, 1)}(v, X)` equals
`(ρ_{*e})⁻¹(Ad(ζ(m)⁻¹)(A_{(m, 1)}(v, 0))) + (ρ_{*e})⁻¹((L_{ζ(m)⁻¹})_*(dζ_m v)) + X`. -/
theorem twistedTrivial_connectionForm_apply
    (A : PrincipalConnectionForm (G := G) IB IG (Bundle.Trivial B G))
    (ρ : Gtilde →* G) (hρ : ContMDiff IGtilde IG ∞ ρ)
    (lieEquiv : GroupLieAlgebra IGtilde Gtilde ≃L[ℝ] GroupLieAlgebra IG G)
    (hlie : ∀ ξ, lieEquiv ξ = ρ.groupLieAlgebraMap IGtilde IG ξ)
    (ζ : B → G) {m : B} (hζ : MDifferentiableAt IB IG ζ m)
    (v : TangentSpace IB m) (X : GroupLieAlgebra IGtilde Gtilde) :
    let eP := ManifoldTotalSpace.diffeomorphProd (∞ : ℕ∞ω) B G IB IG
    let uζ : B × Gtilde → ManifoldTotalSpace G (Bundle.Trivial B G) :=
      fun p ↦ eP.symm (p.fst, ζ p.fst * ρ p.snd)
    let s₀ : B → ManifoldTotalSpace G (Bundle.Trivial B G) := fun y ↦ eP.symm (y, 1)
    lieEquiv.symm
        (A.toFun (uζ (m, 1)) (mfderiv (IB.prod IGtilde) (IB.prod IG) uζ (m, 1) (v, X))) =
      lieEquiv.symm (adjointContinuousLinearMap (I := IG) (ζ m)⁻¹
        (A.toFun (s₀ m) (mfderiv IB (IB.prod IG) s₀ m v))) +
      lieEquiv.symm (leftMaurerCartan IG (ζ m) (mfderiv IB IG ζ m v)) + X := by
  intro eP uζ s₀
  let ψ : B × G → ManifoldTotalSpace G (Bundle.Trivial B G) := fun p ↦ op p.snd • s₀ p.fst
  have hψ_eq : ψ = eP.symm := funext (trivial_op_smul_section (IB := IB) (IG := IG))
  have hs₀_diff : MDifferentiableAt IB (IB.prod IG) s₀ m :=
    (eP.symm.contMDiff.comp (contMDiff_id.prodMk contMDiff_const)).mdifferentiable (by simp) m
  let Φ : B × Gtilde → B × G := fun p ↦ (p.fst, ζ p.fst * ρ p.snd)
  have hΦ_diff : MDifferentiableAt (IB.prod IGtilde) (IB.prod IG) Φ (m, 1) :=
    mdifferentiableAt_twistedProd ρ hρ ζ hζ
  have hψ_diff : MDifferentiableAt (IB.prod IG) (IB.prod IG) ψ (m, ζ m) := by
    rw [hψ_eq]; exact eP.symm.contMDiff.mdifferentiable (by simp) (m, ζ m)
  have huζ_eq : uζ = ψ ∘ Φ := funext fun p ↦ (congrFun hψ_eq (Φ p)).symm
  have hΦ_m1 : Φ (m, 1) = (m, ζ m) := by simp [Φ, map_one]
  have hcomp : mfderiv (IB.prod IGtilde) (IB.prod IG) uζ (m, 1) (v, X) =
      mfderiv (IB.prod IG) (IB.prod IG) ψ (m, ζ m)
        (mfderiv (IB.prod IGtilde) (IB.prod IG) Φ (m, 1) (v, X)) := by
    rw [huζ_eq]
    have h1 : HasMFDerivAt (IB.prod IG) (IB.prod IG) ψ (Φ (m, 1))
        (mfderiv (IB.prod IG) (IB.prod IG) ψ (m, ζ m)) := by
      rw [hΦ_m1]; exact hψ_diff.hasMFDerivAt
    exact congrArg (fun f ↦ f (v, X)) (h1.comp (m, 1) hΦ_diff.hasMFDerivAt).mfderiv
  have hmc : leftMaurerCartan IG (ζ m) (tangentSpaceCast IG (ζ m * 1) (ζ m)
      (mfderiv IG IG (fun h : G ↦ ζ m * h) 1 (lieEquiv X))) = lieEquiv X :=
    leftMaurerCartan_cast_mfderiv_mul_left (ζ m) (lieEquiv X)
  have h55 := pullback_localTriv_connectionForm A s₀ hs₀_diff (ζ m) v
    (mfderiv IB IG ζ m v + tangentSpaceCast IG (ζ m * 1) (ζ m)
      (mfderiv IG IG (fun h : G ↦ ζ m * h) 1 (lieEquiv X)))
  rw [map_add, hmc, ← add_assoc] at h55
  have huζ_m1 : uζ (m, 1) = op (ζ m) • s₀ m := by rw [huζ_eq, Function.comp_apply, hΦ_m1]
  rw [hcomp, mfderiv_twistedProd ρ hρ lieEquiv hlie ζ hζ v X]
  have hrew : A.toFun (uζ (m, 1))
      (mfderiv (IB.prod IG) (IB.prod IG) ψ (m, ζ m)
        ((v, mfderiv IB IG ζ m v + tangentSpaceCast IG (ζ m * 1) (ζ m)
          (mfderiv IG IG (fun h : G ↦ ζ m * h) 1 (lieEquiv X))) :
          TangentSpace (IB.prod IG) (m, ζ m))) =
      adjointContinuousLinearMap (I := IG) (ζ m)⁻¹
        (A.toFun (s₀ m) (mfderiv IB (IB.prod IG) s₀ m v)) +
      leftMaurerCartan IG (ζ m) (mfderiv IB IG ζ m v) + lieEquiv X := by
    rw [huζ_m1]; exact h55
  exact (congrArg lieEquiv.symm hrew).trans
    (by rw [map_add, map_add, ContinuousLinearEquiv.symm_apply_apply])

omit [LieGroup IGtilde ∞ Gtilde] in
/-- **Proposition 10.4 (flat connection specialization)**: When `A = trivialBundleFlatConnection`
is the flat connection on `Bundle.Trivial B G`, the base-section term vanishes and the twisted
spinor connection at `(m, 1)` reduces purely to `(ρ_{*e})⁻¹((L_{ζ(m)⁻¹})_*(dζ_m v)) + X`. -/
theorem twistedTrivial_flatConnection_apply
    (ρ : Gtilde →* G) (hρ : ContMDiff IGtilde IG ∞ ρ)
    (lieEquiv : GroupLieAlgebra IGtilde Gtilde ≃L[ℝ] GroupLieAlgebra IG G)
    (hlie : ∀ ξ, lieEquiv ξ = ρ.groupLieAlgebraMap IGtilde IG ξ)
    (ζ : B → G) {m : B} (hζ : MDifferentiableAt IB IG ζ m)
    (v : TangentSpace IB m) (X : GroupLieAlgebra IGtilde Gtilde) :
    let A := trivialBundleFlatConnection IB IG (B := B) (G := G)
    let eP := ManifoldTotalSpace.diffeomorphProd (∞ : ℕ∞ω) B G IB IG
    let uζ : B × Gtilde → ManifoldTotalSpace G (Bundle.Trivial B G) :=
      fun p ↦ eP.symm (p.fst, ζ p.fst * ρ p.snd)
    lieEquiv.symm
        (A.toFun (uζ (m, 1)) (mfderiv (IB.prod IGtilde) (IB.prod IG) uζ (m, 1) (v, X))) =
      lieEquiv.symm (leftMaurerCartan IG (ζ m) (mfderiv IB IG ζ m v)) + X := by
  intro A eP uζ
  have h104 := twistedTrivial_connectionForm_apply A ρ hρ lieEquiv hlie ζ hζ v X
  have hzero := trivialBundleFlatConnection_apply_section_one IB IG (B := B) (G := G) m v
  rw [h104, hzero, map_zero, map_zero, zero_add]

/-- The inverse of the diagonal matrix `sl2RotZ θ`. -/
private lemma sl2RotZ_val_inv (θ : ℝ) :
    ((sl2RotZ θ).val)⁻¹ =
      !![Complex.exp (-(Complex.I * ((θ : ℂ) / 2))), (0 : ℂ);
        0, Complex.exp (Complex.I * ((θ : ℂ) / 2))] := by
  refine Matrix.inv_eq_right_inv ?_
  rw [sl2RotZ_val]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, ← Complex.exp_add]

/-- The coordinate `y ↦ (y 3 : ℂ)` on `ℝ⁴` as a real-linear map. -/
private def coordThree : (Fin 4 → ℝ) →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) (3 : Fin 4))

/-- The derivative of `y ↦ exp (f y)` when `f y = c * y 3` is a complex multiple of the last
coordinate. -/
private lemma hasFDerivAt_cexp_coordThree {f : (Fin 4 → ℝ) → ℂ} {c : ℂ} (x : Fin 4 → ℝ)
    (hf : ∀ y, f y = c * (y 3 : ℂ)) :
    HasFDerivAt (fun y ↦ Complex.exp (f y)) ((c * Complex.exp (f x)) • coordThree) x := by
  have hcoord : HasFDerivAt (fun y : Fin 4 → ℝ ↦ (y 3 : ℂ)) coordThree x :=
    Complex.ofRealCLM.hasFDerivAt.comp x
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) (3 : Fin 4)).hasFDerivAt
  have hlin : HasFDerivAt f (c • coordThree) x :=
    (hcoord.const_smul c).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ by
      simp only [Pi.smul_apply, smul_eq_mul]; exact hf y)
  have hexp := ((Complex.hasDerivAt_exp (f x)).hasFDerivAt.restrictScalars ℝ).comp x hlin
  have heq : ((ContinuousLinearMap.toSpanSingleton ℂ (Complex.exp (f x))).restrictScalars ℝ).comp
      (c • coordThree) = (c * Complex.exp (f x)) • coordThree := by
    ext v
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
      ContinuousLinearMap.toSpanSingleton_apply, smul_apply, smul_eq_mul]
    ring
  rw [heq] at hexp
  exact hexp

/-- **Example of Subsection 14.1**, derived from Proposition 10.4: On `ℝ³ × S¹` (covered by
`x : Fin 4 → ℝ` with `x 3 = θ`), the `SL(2, ℂ)`-lift `x ↦ sl2RotZ (x 3)` of the `2π`-periodic
`SO₀(1, 3)` twist `ζ(x) = rhoLorentz (sl2RotZ (x 3))` has left Maurer-Cartan matrix derivative
`(sl2RotZ (x 3))⁻¹ · ∂_μ (sl2RotZ (x 3))` equal entry-by-entry to `s1ExampleL μ` (the local
connection difference term `L_μ{}^B{}_C` entering `twistedTrivial_flatConnection_apply`). -/
theorem s1ExampleL_eq_sl2RotZ_maurerCartan (x : Fin 4 → ℝ) (μ : Fin 4) (B C : Fin 2) :
    (((sl2RotZ (x 3)).val)⁻¹ *
      fderiv ℝ (fun y : Fin 4 → ℝ ↦ (sl2RotZ (y 3)).val) x (Pi.single μ 1)) B C =
      s1ExampleL μ B C := by
  let g : (Fin 4 → ℝ) → Matrix (Fin 2) (Fin 2) ℂ := fun y ↦ (sl2RotZ (y 3)).val
  -- The four entries of `y ↦ sl2RotZ (y 3)` and their derivatives.
  have hder00 : HasFDerivAt (fun y : Fin 4 → ℝ ↦ g y 0 0)
      (((Complex.I / 2) * Complex.exp (Complex.I * ((x 3 : ℂ) / 2))) • coordThree) x :=
    (hasFDerivAt_cexp_coordThree (f := fun y ↦ Complex.I * ((y 3 : ℂ) / 2)) (c := Complex.I / 2)
      x fun y ↦ by ring).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ by simp [g, sl2RotZ_val])
  have hder11 : HasFDerivAt (fun y : Fin 4 → ℝ ↦ g y 1 1)
      (((-(Complex.I / 2)) * Complex.exp (-(Complex.I * ((x 3 : ℂ) / 2)))) • coordThree) x :=
    (hasFDerivAt_cexp_coordThree (f := fun y ↦ -(Complex.I * ((y 3 : ℂ) / 2)))
      (c := -(Complex.I / 2)) x fun y ↦ by ring).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ by simp [g, sl2RotZ_val])
  have hder01 : HasFDerivAt (fun y : Fin 4 → ℝ ↦ g y 0 1) 0 x :=
    (hasFDerivAt_const (𝕜 := ℝ) (0 : ℂ) x).congr_of_eventuallyEq (Filter.Eventually.of_forall
      fun y ↦ by simp [g, sl2RotZ_val])
  have hder10 : HasFDerivAt (fun y : Fin 4 → ℝ ↦ g y 1 0) 0 x :=
    (hasFDerivAt_const (𝕜 := ℝ) (0 : ℂ) x).congr_of_eventuallyEq (Filter.Eventually.of_forall
      fun y ↦ by simp [g, sl2RotZ_val])
  have hdiff : DifferentiableAt ℝ (fun y : Fin 4 → ℝ ↦ (sl2RotZ (y 3)).val) x :=
    differentiableAt_pi.mpr fun i ↦ differentiableAt_pi.mpr fun j ↦ by
      fin_cases i <;> fin_cases j
      · exact hder00.differentiableAt
      · exact hder01.differentiableAt
      · exact hder10.differentiableAt
      · exact hder11.differentiableAt
  have hentry : ∀ (μ' : Fin 4) (i j : Fin 2),
      fderiv ℝ (fun y : Fin 4 → ℝ ↦ (sl2RotZ (y 3)).val) x (Pi.single μ' 1) i j =
      fderiv ℝ (fun y ↦ g y i j) x (Pi.single μ' 1) := fun μ' i j ↦ by
    have h1 := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℂ) j).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ Fin 2 → ℂ) i)).hasFDerivAt.comp
      x hdiff.hasFDerivAt
    exact (congrArg (fun f ↦ f (Pi.single μ' 1)) h1.fderiv).symm
  -- Multiply by the inverse matrix and compare entries.
  rw [sl2RotZ_val_inv, Matrix.mul_apply, Fin.sum_univ_two, s1ExampleL_apply]
  fin_cases B <;> fin_cases C <;> fin_cases μ <;>
    simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, hentry, hder00.fderiv, hder01.fderiv, hder10.fderiv, hder11.fderiv,
      zero_apply, smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
      Complex.ofRealCLM_apply, coordThree, Pi.single_apply, Fin.reduceEq, ite_true, ite_false,
      and_self, and_false, false_and, Complex.ofReal_zero, Complex.ofReal_one, smul_eq_mul,
      mul_zero, zero_mul, add_zero, zero_add, mul_one]
  · calc Complex.exp (-(Complex.I * ((x 3 : ℂ) / 2))) *
        ((Complex.I / 2) * Complex.exp (Complex.I * ((x 3 : ℂ) / 2)))
      _ = (Complex.I / 2) * (Complex.exp (-(Complex.I * ((x 3 : ℂ) / 2))) *
          Complex.exp (Complex.I * ((x 3 : ℂ) / 2))) := by ring
      _ = Complex.I / 2 := by rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
  · calc Complex.exp (Complex.I * ((x 3 : ℂ) / 2)) *
        (-(Complex.I / 2) * Complex.exp (-(Complex.I * ((x 3 : ℂ) / 2))))
      _ = -(Complex.I / 2) * (Complex.exp (Complex.I * ((x 3 : ℂ) / 2)) *
          Complex.exp (-(Complex.I * ((x 3 : ℂ) / 2)))) := by ring
      _ = -Complex.I / 2 := by
        rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one, neg_div]

end Prop10_4

end Papers.arxiv_math_ph_0106007
