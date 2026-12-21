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

public import Mathlib.Geometry.Manifold.Algebra.LieGroup
public import Papers.arxiv_math_ph_0106007.Notation
public import TauCeti.AlgebraicTopology.UniversalCover.Classification.Existence
public import TauCeti.AlgebraicTopology.UniversalCover.Classification.RecoveredSubgroup
public import TauCeti.AlgebraicTopology.UniversalCover.Classification.Unpointed
public import TauCeti.Geometry.Lie.UniversalCover
public import TauCeti.Geometry.Manifold.Instances.UniversalCover

import Mathlib.Analysis.Convex.Contractible
import TauCeti.Topology.Covering.Clopen

/-!
# Covering spaces and universal covering groups

This module formalizes Section 6 of `arXiv:math-ph/0106007v2`, the preamble on covering spaces.
A continuous covering map (Definition 6.1) is Mathlib's `IsCoveringMap`; smooth covering maps
(Definition 6.2) are covering maps that are local diffeomorphisms, and by Proposition 6.3 this
is no extra data.

* **Definition 6.4** (`CoveringEquiv`): equivalence of covering maps over a base `X`.
* **Proposition 6.3** (`coveringManifold_isManifold`, `coveringManifold_isLocalDiffeomorph`,
  `coveringManifold_unique`): a covering space of a `C^n` manifold carries a unique manifold
  structure making the covering map a `C^n` local diffeomorphism.
* **Classification of Covering Spaces Theorem** (Subsection 6.4;
  `classificationOfCoveringSpaces_exists`, `classificationOfCoveringSpaces_equiv`): every
  subgroup of `π₁(X, x₀)` is the image of `π₁` of a connected covering space, and two connected
  covering spaces are equivalent exactly when their image subgroups are conjugate.
* **The Corollary to the Classification of Covering Spaces Theorem** (`universalCover_exists`,
  `universalCover_unique`): a simply connected covering space exists and is unique up to
  equivalence.
* **Proposition 6.7** (Subsection 6.5; `universalCover_lieGroup_isCoveringMap`,
  `universalCover_mul_unique`, `universalCoverLieAlgebraEquiv`): the universal cover `G̃` of a
  Lie group `G` has a unique group structure for which the covering map is a homomorphism, and
  the covering homomorphism induces an isomorphism of Lie algebras.

Propositions 6.5 and 6.6 (smooth versus continuous paths and homotopies) are not needed in
this module: fundamental groups are the continuous ones throughout.

Two general facts used by later modules are also recorded here: covering maps onto connected
spaces are surjective (`isCoveringMap_surjective`), and any two paths in the unit square with
the same endpoints are homotopic (`path_homotopic_unitSquare`).
-/

public section

noncomputable section

open TauCeti
open scoped ContDiff Manifold unitInterval

namespace Papers.arxiv_math_ph_0106007

/-! ### Subsection 6.1: covering maps -/

/-- **Definition 6.4**: an equivalence of covering maps `p : Y → X` and `p' : Y' → X` is a
homeomorphism `h : Y ≃ₜ Y'` with `p' ∘ h = p`. -/
structure CoveringEquiv {X Y Y' : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Y'] (p : Y → X) (p' : Y' → X) where
  /-- Underlying homeomorphism `Y ≃ₜ Y'`. -/
  toHomeomorph : Y ≃ₜ Y'
  /-- Compatibility `p' ∘ h = p`. -/
  comp_eq : p' ∘ toHomeomorph = p

/-- A covering equivalence is the same thing as a homeomorphism commuting with the covering
maps. -/
private lemma nonempty_coveringEquiv_iff {X Y Y' : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [TopologicalSpace Y'] {p : Y → X} {p' : Y' → X} :
    Nonempty (CoveringEquiv p p') ↔ ∃ h : Y ≃ₜ Y', p' ∘ h = p :=
  ⟨fun ⟨e⟩ ↦ ⟨e.toHomeomorph, e.comp_eq⟩, fun ⟨h, hcomp⟩ ↦ ⟨⟨h, hcomp⟩⟩⟩

/-- A covering map from a nonempty space onto a preconnected space is surjective. -/
theorem isCoveringMap_surjective {E X : Type*} [TopologicalSpace E] [TopologicalSpace X]
    [PreconnectedSpace X] [Nonempty E] {p : E → X} (hp : IsCoveringMap p) :
    Function.Surjective p :=
  hp.surjective

/-- Any two paths in the unit square `I × I` with the same endpoints are homotopic, because the
square is contractible. -/
theorem path_homotopic_unitSquare {a b : I × I} (p₁ p₂ : Path a b) :
    Path.Homotopic p₁ p₂ :=
  have : ContractibleSpace I := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, unitInterval.zero_mem⟩
  SimplyConnectedSpace.paths_homotopic p₁ p₂

/-- **Proposition 6.3**, existence of the manifold structure: pulling back the charts of a
`C^n` manifold `X` along a covering map `p : Y → X` makes `Y` a `C^n` manifold. -/
theorem coveringManifold_isManifold {𝕜 E H X Y : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [TopologicalSpace H]
    {IM : ModelWithCorners 𝕜 E H} {n : ℕ∞ω}
    [TopologicalSpace X] [ChartedSpace H X] [IsManifold IM n X]
    [TopologicalSpace Y] {p : Y → X} (hp : IsCoveringMap p) :
    letI : ChartedSpace H Y := hp.isLocalHomeomorph.chartedSpaceComap
    IsManifold IM n Y :=
  hp.isLocalHomeomorph.isManifold_chartedSpaceComap

/-- **Proposition 6.3**, smoothness of the covering map: for the pulled-back manifold
structure on `Y`, the covering map `p : Y → X` is a `C^n` local diffeomorphism, that is, a
smooth covering map in the sense of Definition 6.2. -/
theorem coveringManifold_isLocalDiffeomorph {𝕜 E H X Y : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [TopologicalSpace H]
    {IM : ModelWithCorners 𝕜 E H} {n : ℕ∞ω}
    [TopologicalSpace X] [ChartedSpace H X]
    [TopologicalSpace Y] {p : Y → X} (hp : IsCoveringMap p) :
    letI : ChartedSpace H Y := hp.isLocalHomeomorph.chartedSpaceComap
    IsLocalDiffeomorph IM IM n p :=
  hp.isLocalHomeomorph.isLocalDiffeomorph_chartedSpaceComap

/-- **Proposition 6.3**, uniqueness: any `C^n` manifold structure on `Y` for which
`p : Y → X` is a `C^n` local diffeomorphism is compatible with the pulled-back atlas, so the
two structures define the same maximal atlas. -/
theorem coveringManifold_unique {𝕜 E H X Y : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [TopologicalSpace H]
    {IM : ModelWithCorners 𝕜 E H} {n : ℕ∞ω}
    [TopologicalSpace X] [ChartedSpace H X] [IsManifold IM n X]
    [TopologicalSpace Y] [c : ChartedSpace H Y] [IsManifold IM n Y]
    {p : Y → X} (hp : IsCoveringMap p) (hpc : IsLocalDiffeomorph IM IM n p) :
    ∀ e ∈ c.atlas, ∀ e' ∈ (hp.isLocalHomeomorph.chartedSpaceComap (H := H)).atlas,
      e.symm.trans e' ∈ contDiffGroupoid n IM :=
  hp.isLocalHomeomorph.compatible_chartedSpaceComap hpc

/-! ### Subsection 6.4: classification of covering spaces -/

/-- **Classification of Covering Spaces Theorem**, existence: every subgroup `H ≤ π₁(X, x₀)`
is the image `p_*(π₁(Y, y₀))` for a covering map `p : Y → X`, namely the quotient
`UniversalCover.SubgroupQuotient x₀ H` of the universal cover. -/
theorem classificationOfCoveringSpaces_exists {X : Type*} [TopologicalSpace X]
    [LocallyPathConnectedSpace X] [SemilocallySimplyConnectedSpace X] (x₀ : X)
    (H : Subgroup π₁(X, x₀)) :
    IsCoveringMap (UniversalCover.subgroupQuotientProj x₀ H) ∧
      (FundamentalGroup.mapOfEq
        ⟨UniversalCover.subgroupQuotientProj x₀ H,
          UniversalCover.continuous_subgroupQuotientProj x₀ H⟩
        (UniversalCover.subgroupQuotientProj_basepoint x₀ H)).range = H :=
  ⟨UniversalCover.isCoveringMap_subgroupQuotientProj x₀ H,
    UniversalCover.range_mapOfEq_subgroupQuotientProj x₀ H⟩

/-- **Classification of Covering Spaces Theorem**, uniqueness: two path-connected, locally
path-connected covering spaces `p : E → X` and `q : F → X` are equivalent (Definition 6.4) if
and only if the subgroups `p_*(π₁(E, e₀))` and `q_*(π₁(F, f₀))` of `π₁(X, x)` are conjugate,
for any choice of base points `e₀`, `f₀` over `x`. -/
theorem classificationOfCoveringSpaces_equiv {E F X : Type*} [TopologicalSpace E]
    [TopologicalSpace F] [TopologicalSpace X]
    [PathConnectedSpace E] [LocallyPathConnectedSpace E]
    [PathConnectedSpace F] [LocallyPathConnectedSpace F]
    {p : E → X} {q : F → X} (hp : IsCoveringMap p) (hq : IsCoveringMap q)
    {x : X} {e₀ : E} {f₀ : F} (hpe : p e₀ = x) (hqf : q f₀ = x) :
    Nonempty (CoveringEquiv p q) ↔
      ∃ γ : π₁(X, x),
        (FundamentalGroup.mapOfEq ⟨q, hq.continuous⟩ hqf).range =
          (FundamentalGroup.mapOfEq ⟨p, hp.continuous⟩ hpe).range.map
            (MulAut.conj γ).toMonoidHom :=
  nonempty_coveringEquiv_iff.trans
    (IsCoveringMap.exists_homeomorph_comp_eq_iff_exists_range_eq_map_conj hp hq hpe hqf)

/-- **The Corollary to the Classification of Covering Spaces Theorem**, existence: a locally
path-connected, semilocally simply connected space `X` has a simply connected covering space,
the universal cover `UniversalCover x₀`. -/
theorem universalCover_exists {X : Type*} [TopologicalSpace X]
    [LocallyPathConnectedSpace X] [SemilocallySimplyConnectedSpace X]
    (x₀ : X) :
    IsCoveringMap (UniversalCover.proj : UniversalCover x₀ → X) ∧
      SimplyConnectedSpace (UniversalCover x₀) :=
  ⟨UniversalCover.isCoveringMap x₀, inferInstance⟩

/-- A homomorphism out of a trivial group has trivial range. -/
private lemma range_eq_bot_of_subsingleton {A B : Type*} [Group A] [Group B] [Subsingleton A]
    (f : A →* B) : f.range = ⊥ :=
  MonoidHom.range_eq_bot_iff.mpr (MonoidHom.ext fun a ↦ by rw [Subsingleton.elim a 1, map_one]; rfl)

/-- **The Corollary to the Classification of Covering Spaces Theorem**, uniqueness: any two
simply connected, locally path-connected covering spaces of a connected space `X` are
equivalent. Both image subgroups are trivial, hence conjugate. -/
theorem universalCover_unique {E F X : Type*} [TopologicalSpace E] [TopologicalSpace F]
    [TopologicalSpace X] [PreconnectedSpace X]
    [SimplyConnectedSpace E] [LocallyPathConnectedSpace E]
    [SimplyConnectedSpace F] [LocallyPathConnectedSpace F]
    {p : E → X} {q : F → X} (hp : IsCoveringMap p) (hq : IsCoveringMap q) :
    Nonempty (CoveringEquiv p q) := by
  obtain ⟨e₀⟩ := (inferInstance : Nonempty E)
  obtain ⟨f₀, hqf⟩ := isCoveringMap_surjective hq (p e₀)
  refine (classificationOfCoveringSpaces_equiv hp hq rfl hqf).mpr ⟨1, ?_⟩
  rw [range_eq_bot_of_subsingleton, range_eq_bot_of_subsingleton, Subgroup.map_bot]

/-! ### Subsection 6.5: covering spaces of Lie groups -/

/-- **Proposition 6.7**, existence: the universal cover `G̃ = UniversalCover (1 : G)` of a Lie
group `G` is a Lie group, and the covering map `projHom : G̃ → G` is a group homomorphism. -/
theorem universalCover_lieGroup_isCoveringMap {𝕜 E H G : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [TopologicalSpace H]
    {IG : ModelWithCorners 𝕜 E H} {n : ℕ∞ω}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [ChartedSpace H G]
    [LocallyPathConnectedSpace G] [SemilocallySimplyConnectedSpace G] [LieGroup IG n G] :
    LieGroup IG n (UniversalCover (1 : G)) ∧
      IsCoveringMap (UniversalCover.projHom : UniversalCover (1 : G) →ₜ* G) :=
  ⟨inferInstance, by
    simpa [UniversalCover.coe_projHom] using UniversalCover.isCoveringMap (1 : G)⟩

/-- **Proposition 6.7**, uniqueness of the group structure: a continuous binary operation `μ`
on `G̃ = UniversalCover (1 : G)` with `μ 1 1 = 1` that covers the multiplication of `G` is the
group multiplication of `G̃`. Both are lifts of the same map `G̃ × G̃ → G` agreeing at `(1, 1)`,
and `G̃ × G̃` is connected. -/
theorem universalCover_mul_unique {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyPathConnectedSpace G] [SemilocallySimplyConnectedSpace G]
    (μ : UniversalCover (1 : G) → UniversalCover (1 : G) →
      UniversalCover (1 : G))
    (hμ_cont : Continuous fun p : UniversalCover (1 : G) × UniversalCover (1 : G) ↦
      μ p.fst p.snd)
    (hμ_one : μ 1 1 = 1)
    (hμ_proj : ∀ x y, UniversalCover.proj (μ x y) =
      UniversalCover.proj x * UniversalCover.proj y) :
    ∀ x y, μ x y = x * y := by
  have hcomp : (UniversalCover.proj ∘ fun p : UniversalCover (1 : G) × UniversalCover (1 : G) ↦
      μ p.fst p.snd) = UniversalCover.proj ∘ fun p ↦ p.fst * p.snd := by
    funext ⟨x, y⟩
    simp only [Function.comp_apply, hμ_proj, UniversalCover.proj_mul]
  intro x y
  exact congrFun ((UniversalCover.isCoveringMap (1 : G)).eq_of_comp_eq hμ_cont continuous_mul
    hcomp (1, 1) (hμ_one.trans (mul_one 1).symm)) (x, y)

/-- **Proposition 6.7**, Lie algebras: the covering homomorphism `G̃ → G` of a
finite-dimensional real Lie group induces an isomorphism of Lie algebras, here realized as
left-invariant derivations. -/
def universalCoverLieAlgebraEquiv {E H G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] (IG : ModelWithCorners ℝ E H)
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [ChartedSpace H G]
    [LocallyPathConnectedSpace G] [SemilocallySimplyConnectedSpace G] [LieGroup IG ∞ G] :
    LeftInvariantDerivation IG (UniversalCover (1 : G)) ≃ₗ⁅ℝ⁆
      LeftInvariantDerivation IG G :=
  UniversalCover.lieEquivProjHom IG G

end Papers.arxiv_math_ph_0106007
