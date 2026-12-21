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

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
public import Mathlib.Geometry.Manifold.Algebra.LieGroup
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import Mathlib.Topology.Covering.Basic
public import Mathlib.Topology.FiberBundle.Basic
public import Papers.arxiv_math_ph_0106007.CoveringSpaces
public import Papers.arxiv_math_ph_0106007.Notation
public import Papers.arxiv_math_ph_0106007.PrincipalBundleFoundations
public import Papers.arxiv_math_ph_0106007.SplittingSubgroups
public import TauCeti.AlgebraicTopology.Cohomology.UniversalCoefficient
public import TauCeti.AlgebraicTopology.FundamentalGroup.TopologicalMonoid
public import TauCeti.AlgebraicTopology.Homotopy.Hurewicz.One.Basic
public import TauCeti.AlgebraicTopology.UniversalCover.Classification.Existence
public import TauCeti.AlgebraicTopology.UniversalCover.Classification.RecoveredSubgroup
public import TauCeti.AlgebraicTopology.UniversalCover.Classification.Unpointed
public import TauCeti.Geometry.Lie.UniversalCover
public import TauCeti.Geometry.Manifold.Instances.UniversalCover
public import TauCeti.Topology.FiberBundle.Principal.Basic
public import TauCeti.Topology.Homotopy.Covering
public import TauCeti.Topology.Homotopy.SerreFibration.Exact
public import TauCeti.Topology.Homotopy.SerreFibration.FiberBundle

import Mathlib.GroupTheory.NoncommCoprod
import Mathlib.Topology.Homotopy.Lifting
import TauCeti.AlgebraicTopology.Singular.Reduced
import TauCeti.Topology.Covering.Homeomorph
import TauCeti.Topology.Covering.Prod
/-!
# Spinor structures and the necessary conditions for their existence

This module formalizes the first half of Section 7 of `arXiv:math-ph/0106007v2`: the definition
of a spinor structure, and the conditions on `π₁(P)` that the existence of a spinor structure
forces (Subsection 7.1). Throughout, `P → M` is a principal `G`-bundle and `ρ : G̃ → G` is a
covering homomorphism from a simply connected group.

## The fundamental group of a principal bundle

* `fibreInclusion p₀ : G → P` is the inclusion `g ↦ p₀ · g` of the fibre through `p₀`, and
  `projMap G P : P → M` is the bundle projection. They induce `fibreInclusionStar p₀`, written
  `i_*` in the thesis, and `projStar G P`, written `π_*`.
* `principalBundle_proj_surjective_pi1` and `principalBundle_mem_range_fibreInclusion_iff`:
  the sequence `π₁(G, 1) → π₁(P, p₀) → π₁(M, π(p₀)) → 1` is exact.
* **Lemma 7.6** (proved in Appendix C.3 of the thesis):
  `fundamentalGroup_fibreInclusion_mem_center` and `fibreInclusionStar_range_le_center` show
  that `i_*(π₁(G, 1))` is central in `π₁(P, p₀)`.

## Spinor structures

* **Definition (Section 7)**: `SpinorStructure ρ P` is a principal `G̃`-bundle `Q → M` with a
  spinor map `u : Q → P` satisfying `u(q · g̃) = u(q) · ρ(g̃)`. The map of total spaces is
  `SpinorStructure.uTotal`, and it induces `SpinorStructure.uStar`, written `u_*`.
* **Definition 7.3**: `SpinorStructure.Equiv` is equivalence of spinor structures.
* **Lemma 7.1** (`SpinorStructure.isCoveringMap_uTotal`): the spinor map is a covering map.
* **Proposition 7.2** (`SpinorStructure.not_nonempty_spinorStructure_of_simplyConnected`): a
  simply connected `P` has no connected spinor structure, unless `ρ` is injective.

## Necessary conditions (Subsection 7.1)

Write `K = u_*(π₁(Q, q₀))` and `I = i_*(π₁(G, 1))`, both subgroups of `π₁(P, u(q₀))`.

* **Proposition 7.4** (`SpinorStructure.piQMulEquivPiM`): `π_{Q*} : π₁(Q) → π₁(M)` is an
  isomorphism.
* **Proposition 7.5** (`SpinorStructure.piPRestrictMulEquiv`): `π_{P*}` restricts to an
  isomorphism `K → π₁(M)`.
* **Proposition 7.7** (`SpinorStructure.fibreInclusion_injective`): `i_*` is injective.
* **Proposition 7.8** (`SpinorStructure.disjoint_and_sup_eq_top`,
  `SpinorStructure.piPMulEquivProd`): `K ∩ I` is trivial and `K I = π₁(P)`, so that
  `π₁(P) ≃ π₁(M) × π₁(G)`.

## Equivalence of spinor structures (Subsections 7.2 and 7.3)

* **Proposition 7.11** (`SpinorStructure.equiv_iff_coveringEquiv`): two spinor structures are
  equivalent exactly when their spinor maps are equivalent as covering maps of `P`.
* **Proposition 7.12** (`SpinorStructure.equiv_iff_range_eq`,
  `SpinorStructure.not_equiv_of_ne_subgroup`): two connected spinor structures are equivalent
  exactly when they determine the same subgroup `K` of `π₁(P, p₀)`.

The converse construction of a spinor structure from a subgroup `K` (Proposition 7.9 and
Lemma 7.10) is in `SubgroupQuotientAction` and `SpinorConstruction`, and the Existence and
Classification Theorems are in `SpinorClassification`.
-/

public section

noncomputable section

open Bundle CategoryTheory MulOpposite Set Topology
open TauCeti TauCeti.PrincipalBundle
open scoped ContDiff Manifold unitInterval Topology.Homotopy

namespace Papers.arxiv_math_ph_0106007

universe u uQ uM uG uGt uP

/-! ### The fundamental group of a principal bundle -/

section PrincipalBundlePi1

/-- The bundle projection `π_P : P → M`, as a continuous map on the total space. -/
@[expose] def projMap (G : Type*) {M : Type*} [TopologicalSpace M] [TopologicalSpace G]
    (P : M → Type*) [TopologicalSpace (TotalSpace G P)] [∀ m, TopologicalSpace (P m)]
    [FiberBundle G P] : C(TotalSpace G P, M) :=
  ⟨TotalSpace.proj, FiberBundle.continuous_proj G P⟩

/-- The homomorphism `π_* : π₁(P, x) → π₁(M, y)` induced by the bundle projection `π : P → M`,
for any `y` with `π x = y`. -/
abbrev projStar (G : Type*) {M : Type*} [TopologicalSpace M] [TopologicalSpace G]
    (P : M → Type*) [TopologicalSpace (TotalSpace G P)] [∀ m, TopologicalSpace (P m)]
    [FiberBundle G P] {x : TotalSpace G P} {y : M} (h : projMap G P x = y) :
    π₁(TotalSpace G P, x) →* π₁(M, y) :=
  FundamentalGroup.mapOfEq (projMap G P) h

/-- In a principal bundle, `p · a = p · b` forces `a = b`, for `p` in the total space. -/
private theorem totalSpace_smul_left_cancel {M G : Type*} [TopologicalSpace M] [Group G]
    [TopologicalSpace G] {P : M → Type*} [TopologicalSpace (TotalSpace G P)]
    [∀ m, TopologicalSpace (P m)] [FiberBundle G P] [∀ m, MulAction Gᵐᵒᵖ (P m)]
    [PrincipalBundle G P] {p : TotalSpace G P} {a b : G} (h : op a • p = op b • p) : a = b :=
  (PrincipalBundle.smul_eq_smul_iff (G := G)).mp
    (eq_of_heq ((TotalSpace.mk.injEq _ _ _ _).mp h).right)

section

variable {M G : Type*} [TopologicalSpace M] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {P : M → Type*} [TopologicalSpace (TotalSpace G P)]
  [∀ m, TopologicalSpace (P m)] [FiberBundle G P] [∀ m, MulAction Gᵐᵒᵖ (P m)]
  [PrincipalBundle G P]

/-- The fibre inclusion `i : G → P`, `g ↦ p₀ · g`, through a point `p₀` of the total space. -/
@[expose] def fibreInclusion (p₀ : TotalSpace G P) : C(G, TotalSpace G P) where
  toFun g := op g • p₀
  continuous_toFun := by
    -- The action on the total space is `(m, p) · g = (m, p · g)`.
    change Continuous fun g : G ↦ TotalSpace.mk' G p₀.proj (op g • p₀.snd)
    exact Continuous.totalSpaceMk_smul (f := fun _ : G ↦ p₀.proj)
      continuous_const continuous_id

@[simp]
theorem fibreInclusion_one (p₀ : TotalSpace G P) : fibreInclusion p₀ 1 = p₀ := by
  -- Unfold `fibreInclusion` at `1`.
  change op (1 : G) • p₀ = p₀
  simp

/-- The homomorphism `i_* : π₁(G, 1) → π₁(P, p₀)` induced by the fibre inclusion
`i : G → P`, `g ↦ p₀ · g`. -/
abbrev fibreInclusionStar (p₀ : TotalSpace G P) : π₁(G, 1) →* π₁(TotalSpace G P, p₀) :=
  FundamentalGroup.mapOfEq (fibreInclusion p₀) (fibreInclusion_one p₀)

/-- Surjectivity of `π_* : π₁(P, p₀) → π₁(M, π(p₀))` for a principal bundle with
path-connected group: lift a loop in `M` to a path in `P` from `p₀`, then return to `p₀`
inside the fibre. -/
theorem principalBundle_proj_surjective_pi1 [PathConnectedSpace G] (p₀ : TotalSpace G P) :
    Function.Surjective (projStar G P (rfl : projMap G P p₀ = p₀.proj)) := by
  intro α
  obtain ⟨γ, hγ⟩ := Quotient.exists_rep α.asHom
  have hα : α = FundamentalGroup.fromPath ⟦γ⟧ := CategoryTheory.End.ext hγ.symm
  -- Lift `γ` to a path `Γ` in `P` starting at `p₀`; it ends in the fibre over `π(p₀)`.
  obtain ⟨Γ, hΓ0, hΓproj⟩ :=
    (FiberBundle.hasHomotopyLiftingProperty_proj_cube G P (Fin 0)).exists_path_lift (e := p₀) γ
  have hp1 : (Γ 1).proj = p₀.proj := (congrFun hΓproj 1).trans γ.target
  -- Join the endpoint `Γ 1 = p₀ · g⁻¹` back to `p₀` by a path `δ` in that fibre.
  let q1 : P p₀.proj := cast (congrArg P hp1) (Γ 1).snd
  let g : G := division G q1 p₀.snd
  let τ : Path (1 : G) g := PathConnectedSpace.somePath 1 g
  let δ : Path (Γ 1) p₀ :=
    { toFun := fun t ↦ TotalSpace.mk' G p₀.proj (op (τ t) • q1)
      continuous_toFun := Continuous.totalSpaceMk_smul (f := fun _ : I ↦ p₀.proj)
        continuous_const τ.continuous
      source' := by
        rw [τ.source, op_one, one_smul]
        exact TotalSpace.ext hp1.symm (cast_heq _ _)
      target' := by
        rw [τ.target]
        exact TotalSpace.ext rfl (heq_of_eq (smul_division q1 p₀.snd)) }
  -- The loop `Γ ⋆ δ` projects to `γ ⋆ const`, which is homotopic to `γ`.
  let loopP : Path p₀ p₀ := (Path.mk Γ hΓ0 rfl).trans δ
  refine ⟨FundamentalGroup.fromPath ⟦loopP⟧, ?_⟩
  rw [FundamentalGroup.mapOfEq_apply, hα]
  apply CategoryTheory.End.ext
  have hmap : loopP.map (projMap G P).continuous = γ.trans (Path.refl _) := by
    refine Path.ext (funext fun t ↦ ?_)
    -- Evaluate the projected path at `t`.
    change (loopP t).proj = (γ.trans (Path.refl _)) t
    rw [Path.trans_apply, Path.trans_apply]
    split_ifs
    · exact congrFun hΓproj _
    · rfl
  -- Unfold `Path.Homotopic.Quotient.map` on a represented path.
  change Path.Homotopic.Quotient.mk (loopP.map (projMap G P).continuous) = ⟦γ⟧
  rw [hmap]
  exact Path.Homotopic.Quotient.trans_refl (Path.Homotopic.Quotient.mk γ)

/-- **Lemma 7.6** (proved in Appendix C.3): for a loop `g` in `G` and a loop `α` in `P`, both
`i(g) ⋆ α` and `α ⋆ i(g)` are homotopic to the loop `t ↦ α(t) · g(t)`. Hence `i_*` takes
values in the centre of `π₁(P, p₀)`.

The proof maps the unit square to `P` by `(s, t) ↦ α(s) · g(t)`. The two ways around the
boundary of the square are homotopic, and they map to `α ⋆ i(g)` and `i(g) ⋆ α`. -/
theorem fundamentalGroup_fibreInclusion_mem_center (p₀ : TotalSpace G P) (g : π₁(G, 1)) :
    fibreInclusionStar p₀ g ∈ Subgroup.center π₁(TotalSpace G P, p₀) := by
  rw [Subgroup.mem_center_iff]
  intro α
  obtain ⟨γP, hγP⟩ := Quotient.exists_rep α.asHom
  obtain ⟨γG, hγG⟩ := Quotient.exists_rep g.asHom
  have hα : α = FundamentalGroup.fromPath ⟦γP⟧ := CategoryTheory.End.ext hγP.symm
  have hg : g = FundamentalGroup.fromPath ⟦γG⟧ := CategoryTheory.End.ext hγG.symm
  rw [hα, hg]
  -- The map `F(s, t) = α(s) · g(t)` of the unit square.
  let F : C(I × I, TotalSpace G P) :=
    { toFun := fun st ↦ op (γG st.snd) • γP st.fst
      continuous_toFun := by
        -- The action on the total space is `(m, p) · g = (m, p · g)`.
        change Continuous fun st : I × I ↦
          TotalSpace.mk' G (γP st.fst).proj (op (γG st.snd) • (γP st.fst).snd)
        exact Continuous.totalSpaceMk_smul (f := fun st : I × I ↦ (γP st.fst).proj)
          (γP.continuous.comp continuous_fst) (γG.continuous.comp continuous_snd) }
  have hF0 : F (0, 0) = p₀ := by simp [F]
  have hF1 : F (1, 1) = p₀ := by simp [F]
  -- The two paths around the boundary of the square from `(0, 0)` to `(1, 1)`.
  let pBottomRight : Path ((0 : I), (0 : I)) ((1 : I), (1 : I)) :=
    (Path.mk ⟨fun t ↦ (t, 0), continuous_id.prodMk continuous_const⟩ rfl rfl).trans
      (Path.mk ⟨fun t ↦ (1, t), continuous_const.prodMk continuous_id⟩ rfl rfl)
  let pLeftTop : Path ((0 : I), (0 : I)) ((1 : I), (1 : I)) :=
    (Path.mk ⟨fun t ↦ (0, t), continuous_const.prodMk continuous_id⟩ rfl rfl).trans
      (Path.mk ⟨fun t ↦ (t, 1), continuous_id.prodMk continuous_const⟩ rfl rfl)
  let iG : Path p₀ p₀ := (γG.map (fibreInclusion p₀).continuous).cast
    (fibreInclusion_one p₀).symm (fibreInclusion_one p₀).symm
  -- Bottom then right maps to `α ⋆ i(g)`.
  have hBR : (pBottomRight.map F.continuous).cast hF0.symm hF1.symm = γP.trans iG := by
    refine Path.ext (funext fun t ↦ ?_)
    -- Evaluate both paths at `t`.
    change F (pBottomRight t) = (γP.trans iG) t
    simp only [pBottomRight, Path.trans_apply]
    split_ifs
    · -- On the bottom edge `(s, 0)`, `F` is `α(s) · g(0) = α(s)`.
      change op (γG 0) • γP _ = γP _
      simp [γG.source]
    · -- On the right edge `(1, t)`, `F` is `α(1) · g(t) = p₀ · g(t)`.
      change op (γG _) • γP 1 = op (γG _) • p₀
      simp [γP.target]
  -- Left then top maps to `i(g) ⋆ α`.
  have hLT : (pLeftTop.map F.continuous).cast hF0.symm hF1.symm = iG.trans γP := by
    refine Path.ext (funext fun t ↦ ?_)
    -- Evaluate both paths at `t`.
    change F (pLeftTop t) = (iG.trans γP) t
    simp only [pLeftTop, Path.trans_apply]
    split_ifs
    · -- On the left edge `(0, t)`, `F` is `α(0) · g(t) = p₀ · g(t)`.
      change op (γG _) • γP 0 = op (γG _) • p₀
      simp [γP.source]
    · -- On the top edge `(s, 1)`, `F` is `α(s) · g(1) = α(s)`.
      change op (γG 1) • γP _ = γP _
      simp [γG.target]
  -- The two boundary paths are homotopic in the square, hence so are their images.
  have hq : Path.Homotopic.Quotient.mk pBottomRight = Path.Homotopic.Quotient.mk pLeftTop :=
    Quotient.sound (path_homotopic_unitSquare pBottomRight pLeftTop)
  have hsquare : Path.Homotopic.Quotient.mk
      ((pBottomRight.map F.continuous).cast hF0.symm hF1.symm) =
      Path.Homotopic.Quotient.mk ((pLeftTop.map F.continuous).cast hF0.symm hF1.symm) :=
    congrArg (fun q : Path.Homotopic.Quotient ((0 : I), (0 : I)) ((1 : I), (1 : I)) ↦
      (q.map F).cast hF0.symm hF1.symm) hq
  rw [hBR, hLT] at hsquare
  rw [FundamentalGroup.mapOfEq_apply]
  exact CategoryTheory.End.ext hsquare.symm

/-- **Lemma 7.6**, in subgroup form: `i_*(π₁(G, 1))` is a central subgroup of `π₁(P, p₀)`. -/
theorem fibreInclusionStar_range_le_center (p₀ : TotalSpace G P) :
    (fibreInclusionStar p₀).range ≤ Subgroup.center π₁(TotalSpace G P, p₀) := by
  rintro _ ⟨g, rfl⟩
  exact fundamentalGroup_fibreInclusion_mem_center p₀ g

end

section

variable {M G : Type u} [TopologicalSpace M] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {P : M → Type u} [TopologicalSpace (TotalSpace G P)]
  [∀ m, TopologicalSpace (P m)] [FiberBundle G P] [∀ m, MulAction Gᵐᵒᵖ (P m)]
  [PrincipalBundle G P]

/-- The fibre of `π_P` through `p₀` is homeomorphic to `G`, by `p₀ · g ↦ g`. -/
def fibreHomeomorphGroup (p₀ : TotalSpace G P) :
    (TopCat.ofHom (projMap G P) :
      TopCat.of (TotalSpace G P) ⟶ TopCat.of M).fiber p₀.proj ≃ₜ G where
  toFun x :=
    division G p₀.snd (cast (congrArg P (Set.mem_singleton_iff.mp x.property)) x.val.snd)
  invFun g := ⟨fibreInclusion p₀ g, Set.mem_singleton_iff.mpr rfl⟩
  left_inv x := by
    apply Subtype.ext
    rcases x with ⟨⟨m, p⟩, hm⟩
    have hm' : m = p₀.proj := Set.mem_singleton_iff.mp hm
    subst hm'
    exact TotalSpace.ext rfl (heq_of_eq (smul_division p₀.snd p))
  right_inv g := by
    -- Unfold the division on `p₀ · g`.
    change division G p₀.snd (cast rfl (op g • p₀.snd)) = g
    simp
  continuous_toFun := by
    have hfun : (fun x : (TopCat.ofHom (projMap G P) :
          TopCat.of (TotalSpace G P) ⟶ TopCat.of M).fiber p₀.proj ↦
          TotalSpace.mk' G p₀.proj
            (cast (congrArg P (Set.mem_singleton_iff.mp x.property)) x.val.snd)) =
        Subtype.val := by
      funext x
      exact TotalSpace.ext (Set.mem_singleton_iff.mp x.property).symm (cast_heq _ _)
    exact Continuous.division (f := fun _ ↦ p₀.proj) continuous_const
      (by rw [hfun]; exact continuous_subtype_val)
  continuous_invFun := Continuous.subtype_mk (fibreInclusion p₀).continuous _

/-- `fibreHomeomorphGroup p₀` sends `x` to the group element `g` with `p₀ · g = x`. -/
theorem fibreHomeomorphGroup_apply (p₀ : TotalSpace G P)
    (x : (TopCat.ofHom (projMap G P) :
      TopCat.of (TotalSpace G P) ⟶ TopCat.of M).fiber p₀.proj) :
    fibreHomeomorphGroup p₀ x =
      division G p₀.snd (cast (congrArg P (Set.mem_singleton_iff.mp x.property)) x.val.snd) := by
  rfl

/-- `fibreHomeomorphGroup p₀` sends the basepoint `p₀` to `1 : G`. -/
theorem fibreHomeomorphGroup_self (p₀ : TotalSpace G P) :
    fibreHomeomorphGroup p₀ ⟨p₀, Set.mem_singleton_iff.mpr rfl⟩ = 1 := by
  -- Unfold `fibreHomeomorphGroup` at the basepoint `p₀`.
  change division G p₀.snd (cast rfl p₀.snd) = 1
  simp

/-- The inverse of `fibreHomeomorphGroup p₀` is the fibre inclusion `g ↦ p₀ · g`. -/
theorem fibreHomeomorphGroup_symm_val (p₀ : TotalSpace G P) (g : G) :
    ((fibreHomeomorphGroup p₀).symm g).val = fibreInclusion p₀ g := by
  rfl

/-- Exactness of `π₁(G, 1) → π₁(P, p₀) → π₁(M, π(p₀))` at the middle term: a class in
`π₁(P, p₀)` is in the image of `i_*` if and only if `π_*` sends it to `1`. This is the long
exact sequence of the Serre fibration `π : P → M`, whose fibre through `p₀` is `G`. -/
theorem principalBundle_mem_range_fibreInclusion_iff
    (p₀ : TotalSpace G P) (α : π₁(TotalSpace G P, p₀)) :
    α ∈ (fibreInclusionStar p₀).range ↔
      projStar G P (rfl : projMap G P p₀ = p₀.proj) α = 1 := by
  let pHom : TopCat.of (TotalSpace G P) ⟶ TopCat.of M := TopCat.ofHom (projMap G P)
  have hserre : TauCeti.TopCat.serreFibrations pHom :=
    TauCeti.TopCat.mem_serreFibrations_proj G P
  -- Exactness for homotopy groups `π_ 1`, from TauCeti.
  let d : π_ 1 (TotalSpace G P) p₀ := HomotopyGroup.pi1MulEquivFundamentalGroup.symm α
  have hex := TauCeti.TopCat.mem_range_homotopyGroupMap_of_homeomorph_iff
    (N := Fin 1) hserre (fibreHomeomorphGroup_self p₀) (fun _ ↦ rfl) (fibreInclusion_one p₀)
    (d := d)
  -- Translate between `π_ 1` and the fundamental group `π₁`.
  have hpi1_symm : ∀ {X : Type u} [TopologicalSpace X] {x : X} (z : π₁(X, x)),
      HomotopyGroup.pi1EquivFundamentalGroup
        (HomotopyGroup.pi1MulEquivFundamentalGroup.symm z) = z := fun z ↦
    MulEquiv.apply_symm_apply HomotopyGroup.pi1MulEquivFundamentalGroup z
  have hpi1_one : ∀ {X : Type u} [TopologicalSpace X] {x : X},
      HomotopyGroup.pi1EquivFundamentalGroup (⟦GenLoop.const⟧ : π_ 1 X x) = 1 :=
    map_one HomotopyGroup.pi1MulEquivFundamentalGroup
  constructor
  · rintro ⟨g, hg⟩
    let c : π_ 1 G 1 := HomotopyGroup.pi1MulEquivFundamentalGroup.symm g
    have hd : HomotopyGroup.map (fibreInclusion p₀) (fibreInclusion_one p₀) c = d := by
      apply HomotopyGroup.pi1EquivFundamentalGroup.injective
      rw [HomotopyGroup.pi1EquivFundamentalGroup_map, hpi1_symm, hpi1_symm]
      exact hg
    have htriv : HomotopyGroup.map (projMap G P) rfl d = ⟦GenLoop.const⟧ := hex.mp ⟨c, hd⟩
    have := congrArg HomotopyGroup.pi1EquivFundamentalGroup htriv
    rwa [HomotopyGroup.pi1EquivFundamentalGroup_map, hpi1_symm, hpi1_one] at this
  · intro htriv
    have hd_triv : HomotopyGroup.map (projMap G P) rfl d = ⟦GenLoop.const⟧ := by
      apply HomotopyGroup.pi1EquivFundamentalGroup.injective
      rw [HomotopyGroup.pi1EquivFundamentalGroup_map, hpi1_symm, hpi1_one]
      exact htriv
    obtain ⟨c, hc⟩ := hex.mpr hd_triv
    refine ⟨HomotopyGroup.pi1EquivFundamentalGroup c, ?_⟩
    have := congrArg HomotopyGroup.pi1EquivFundamentalGroup hc
    rwa [HomotopyGroup.pi1EquivFundamentalGroup_map, hpi1_symm] at this

end

end PrincipalBundlePi1

/-! ### Section 7: Spinor structures -/

/-- **Definition (Section 7)**: given a principal `G`-bundle `P → M` and a homomorphism
`ρ : G̃ → G`, a *spinor structure* for `P` is a principal `G̃`-bundle `Q → M` together with a
*spinor map* `u : Q → P`: a continuous map over `M` with `u(q · g̃) = u(q) · ρ(g̃)`.

In the thesis `ρ` is the covering homomorphism from the simply connected covering group of
`G`. Those hypotheses on `ρ` are not part of the structure; the results below assume them as
needed. -/
structure SpinorStructure {M : Type uM} {G : Type uG} {Gtilde : Type uGt}
    [TopologicalSpace M]
    [Group G] [TopologicalSpace G] [Group Gtilde] [TopologicalSpace Gtilde]
    (ρ : Gtilde →ₜ* G) (P : M → Type uP)
    [TopologicalSpace (TotalSpace G P)] [∀ m, TopologicalSpace (P m)] [FiberBundle G P]
    [∀ m, MulAction Gᵐᵒᵖ (P m)] [PrincipalBundle G P] where
  /-- The fibres of the spinor bundle `Q → M`. -/
  Q : M → Type uQ
  /-- The topology on the total space of `Q`. -/
  topTotal : TopologicalSpace (TotalSpace Gtilde Q)
  /-- The topologies on the fibres of `Q`. -/
  topFiber : ∀ m, TopologicalSpace (Q m)
  /-- `Q → M` is a fibre bundle with fibre `G̃`. -/
  fiberBundle : @FiberBundle M Gtilde _ _ Q topTotal topFiber
  /-- The right action of `G̃` on the fibres of `Q`. -/
  mulAction : ∀ m, MulAction Gtildeᵐᵒᵖ (Q m)
  /-- `Q → M` is a principal `G̃`-bundle. -/
  principalBundle : @PrincipalBundle Gtilde M _ _ _ Q topTotal topFiber fiberBundle mulAction
  /-- The spinor map on each fibre, `u_m : Q m → P m`. -/
  u : ∀ m, Q m → P m
  /-- The spinor map `u : Q → P` is continuous on total spaces. -/
  continuous_u : @Continuous (TotalSpace Gtilde Q) (TotalSpace G P) topTotal _
    (fun q ↦ TotalSpace.mk' G q.proj (u q.proj q.snd))
  /-- The spinor map is a morphism relative to `ρ`: `u(q · g̃) = u(q) · ρ(g̃)`. -/
  equivariant : ∀ m (q : Q m) (g : Gtilde),
    u m (@SMul.smul Gtildeᵐᵒᵖ (Q m) (mulAction m).toSMul (op g) q) = op (ρ g) • u m q

attribute [instance] SpinorStructure.topTotal SpinorStructure.topFiber
  SpinorStructure.fiberBundle SpinorStructure.mulAction SpinorStructure.principalBundle

namespace SpinorStructure

section Basic

variable {M G Gtilde : Type*} [TopologicalSpace M]
  [Group G] [TopologicalSpace G] [Group Gtilde] [TopologicalSpace Gtilde]
  {ρ : Gtilde →ₜ* G} {P : M → Type*}
  [TopologicalSpace (TotalSpace G P)] [∀ m, TopologicalSpace (P m)] [FiberBundle G P]
  [∀ m, MulAction Gᵐᵒᵖ (P m)] [PrincipalBundle G P]

/-- The spinor map `u : Q → P` of a spinor structure, as a map of total spaces. -/
@[expose] def uTotal (S : SpinorStructure ρ P) : TotalSpace Gtilde S.Q → TotalSpace G P :=
  fun q ↦ TotalSpace.mk' G q.proj (S.u q.proj q.snd)

theorem continuous_uTotal (S : SpinorStructure ρ P) : Continuous S.uTotal :=
  S.continuous_u

/-- The spinor map covers the identity of `M`: `π_P ∘ u = π_Q`. -/
@[simp]
theorem proj_uTotal (S : SpinorStructure ρ P) (q : TotalSpace Gtilde S.Q) :
    (S.uTotal q).proj = q.proj := by
  rfl

/-- The homomorphism `u_* : π₁(Q, x) → π₁(P, y)` induced by the spinor map `u : Q → P`, for
any `y` with `u x = y`. -/
abbrev uStar (S : SpinorStructure ρ P) {x : TotalSpace Gtilde S.Q} {y : TotalSpace G P}
    (h : S.uTotal x = y) : π₁(TotalSpace Gtilde S.Q, x) →* π₁(TotalSpace G P, y) :=
  FundamentalGroup.mapOfEq ⟨S.uTotal, S.continuous_uTotal⟩ h

/-- The spinor map is a morphism relative to `ρ`: `u(q · g̃) = u(q) · ρ(g̃)`. -/
theorem uTotal_smul (S : SpinorStructure ρ P) (q : TotalSpace Gtilde S.Q) (g : Gtilde) :
    S.uTotal (op g • q) = op (ρ g) • S.uTotal q := by
  cases q with
  | mk m x =>
    exact TotalSpace.ext rfl (heq_of_eq (S.equivariant m x g))

/-- **Definition 7.3**: two spinor structures `u₁ : Q₁ → P` and `u₂ : Q₂ → P` are *equivalent*
if there is an isomorphism of principal `G̃`-bundles `a : Q₁ → Q₂` over `M` with
`u₁ = u₂ ∘ a`. -/
structure Equiv (S₁ S₂ : SpinorStructure ρ P) where
  /-- The map `a : Q₁ → Q₂`, a homeomorphism of total spaces. -/
  toHomeomorph : TotalSpace Gtilde S₁.Q ≃ₜ TotalSpace Gtilde S₂.Q
  /-- `a` covers the identity of `M`. -/
  proj_eq : ∀ q, (toHomeomorph q).proj = q.proj
  /-- `a` commutes with the right action of `G̃`. -/
  equivariant : ∀ q (g : Gtilde), toHomeomorph (op g • q) = op g • toHomeomorph q
  /-- `a` is compatible with the spinor maps: `u₂ ∘ a = u₁`. -/
  comp_u : S₂.uTotal ∘ toHomeomorph = S₁.uTotal

/-- Every spinor structure is equivalent to itself. -/
def Equiv.refl (S : SpinorStructure ρ P) : Equiv S S where
  toHomeomorph := Homeomorph.refl _
  proj_eq _ := rfl
  equivariant _ _ := rfl
  comp_u := rfl

/-- Equivalence of spinor structures is symmetric. -/
def Equiv.symm {S₁ S₂ : SpinorStructure ρ P} (e : Equiv S₁ S₂) : Equiv S₂ S₁ where
  toHomeomorph := e.toHomeomorph.symm
  proj_eq q := by
    have h := e.proj_eq (e.toHomeomorph.symm q)
    simpa using h.symm
  equivariant q g := by
    apply e.toHomeomorph.injective
    rw [e.equivariant, Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply]
  comp_u := by
    funext q
    have h := congrFun e.comp_u (e.toHomeomorph.symm q)
    simpa using h.symm

/-- Equivalence of spinor structures is transitive. -/
def Equiv.trans {S₁ S₂ S₃ : SpinorStructure ρ P} (e₁ : Equiv S₁ S₂) (e₂ : Equiv S₂ S₃) :
    Equiv S₁ S₃ where
  toHomeomorph := e₁.toHomeomorph.trans e₂.toHomeomorph
  proj_eq q := (e₂.proj_eq _).trans (e₁.proj_eq q)
  equivariant q g := by simp [e₁.equivariant, e₂.equivariant]
  comp_u := by
    funext q
    calc
      S₃.uTotal (e₂.toHomeomorph (e₁.toHomeomorph q)) = S₂.uTotal (e₁.toHomeomorph q) :=
        congrFun e₂.comp_u (e₁.toHomeomorph q)
      _ = S₁.uTotal q := congrFun e₁.comp_u q

/-- Over an open set `U ⊆ M` on which `Q` has a section `σ`, the spinor map is a covering map:
in the trivializations of `Q` and `P` given by `σ` and `u ∘ σ` it is `id × ρ : U × G̃ → U × G`. -/
private theorem isCoveringMap_uTotal_restrict [IsTopologicalGroup G] [IsTopologicalGroup Gtilde]
    (hρ : IsCoveringMap ρ) (S : SpinorStructure ρ P) {U : Set M} (hU : IsOpen U)
    (σQ : LocalSection Gtilde S.Q U) :
    IsCoveringMap (fun q : {q : TotalSpace Gtilde S.Q // q.proj ∈ U} ↦
      (⟨S.uTotal q.val, q.property⟩ : {p : TotalSpace G P // p.proj ∈ U})) := by
  let σP : LocalSection G P U :=
    { toFun := fun m ↦ S.u m.val (σQ.toFun m)
      continuous_toFun := S.continuous_uTotal.comp σQ.continuous_toFun }
  let φQ := localSectionEquivTrivialization S.Q hU σQ
  let φP := localSectionEquivTrivialization P hU σP
  have hcomp : (fun q : {q : TotalSpace Gtilde S.Q // q.proj ∈ U} ↦
      (⟨S.uTotal q.val, q.property⟩ : {p : TotalSpace G P // p.proj ∈ U})) =
      φP.toHomeomorph ∘ Prod.map id ρ ∘ φQ.toHomeomorph.symm := by
    funext q
    apply Subtype.ext
    rcases hq : φQ.toHomeomorph.symm q with ⟨m, g⟩
    have hq' : q = φQ.toHomeomorph (m, g) := (Homeomorph.symm_apply_eq _).mp hq
    subst hq'
    simp only [Function.comp_apply, Homeomorph.symm_apply_apply, Prod.map_apply, id_eq,
      localSectionEquivTrivialization_apply, φQ, φP]
    exact S.uTotal_smul (TotalSpace.mk' Gtilde m.val (σQ.toFun m)) g
  have hprod : IsCoveringMap (Prod.map (id : U → U) (ρ : Gtilde → G)) :=
    IsCoveringMap.id.prodMap hρ
  rw [hcomp]
  exact (hprod.homeomorph_comp φP.toHomeomorph).comp_homeomorph φQ.toHomeomorph.symm

/-- **Lemma 7.1**: if `ρ : G̃ → G` is a covering map, then the spinor map `u : Q → P` of a
spinor structure is a covering map. -/
theorem isCoveringMap_uTotal [IsTopologicalGroup G] [IsTopologicalGroup Gtilde]
    (hρ : IsCoveringMap ρ) (S : SpinorStructure ρ P) :
    IsCoveringMap S.uTotal := by
  have : ∀ m : M, Nonempty (S.Q m) := fun m ↦ by
    let e := FiberBundle.trivializationAt Gtilde S.Q m
    have hmem : (m, (1 : Gtilde)) ∈ e.target :=
      e.mem_target.mpr (FiberBundle.mem_baseSet_trivializationAt Gtilde S.Q m)
    exact ⟨cast (congrArg S.Q (e.proj_symm_apply hmem))
      (e.toOpenPartialHomeomorph.symm (m, (1 : Gtilde))).snd⟩
  intro p₀
  -- Take `U` to be a trivializing neighbourhood for `Q` of the point `π(p₀)`, with the section
  -- `σQ` of `Q` over `U` that the trivialization provides.
  let eQ := FiberBundle.trivializationAt Gtilde S.Q p₀.proj
  let U : Set M := eQ.baseSet
  have hU : IsOpen U := eQ.open_baseSet
  let σQ : LocalSection Gtilde S.Q U :=
    { toFun := fun m ↦ eQ.symm m.val 1
      continuous_toFun :=
        eQ.continuousOn_symm.comp_continuous
          (continuous_subtype_val.prodMk continuous_const)
          (fun m : U ↦ ⟨m.property, Set.mem_univ _⟩) }
  -- Being a covering map is local on the target, and `u` is a covering map over `π_P⁻¹(U)`.
  let sP : Set (TotalSpace G P) := {p : TotalSpace G P | p.proj ∈ U}
  have hcovOn : IsCoveringMapOn S.uTotal sP :=
    IsCoveringMapOn.of_isCoveringMap_restrictPreimage (s := sP)
      (hU.preimage (FiberBundle.continuous_proj G P))
      (hU.preimage (FiberBundle.continuous_proj Gtilde S.Q))
      (S.isCoveringMap_uTotal_restrict hρ hU σQ)
  exact hcovOn p₀ (FiberBundle.mem_baseSet_trivializationAt Gtilde S.Q p₀.proj)

/-- **Proposition 7.2**: if `P` is simply connected then there is no spinor structure.

Precisely: if the total space of `P` is simply connected and `ρ` is a covering map that is not
injective (as when `G` is not simply connected), then `P` has no spinor structure with
path-connected total space `Q`. Indeed `u : Q → P` would be a covering of a simply connected
space by a connected one, hence injective, while it identifies `q` and `q · g̃` for
`g̃ ∈ ker ρ`. -/
theorem not_nonempty_spinorStructure_of_simplyConnected
    [IsTopologicalGroup G] [IsTopologicalGroup Gtilde]
    (hρ : IsCoveringMap ρ) (hρ_not_inj : ¬ Function.Injective ρ)
    [SimplyConnectedSpace (TotalSpace G P)] [Nonempty M]
    (S : SpinorStructure ρ P) [PathConnectedSpace (TotalSpace Gtilde S.Q)] : False := by
  have hinj : Function.Injective S.uTotal := (S.isCoveringMap_uTotal hρ).injective
  obtain ⟨m⟩ := ‹Nonempty M›
  let q₀ : TotalSpace Gtilde S.Q :=
    (FiberBundle.trivializationAt Gtilde S.Q m).toOpenPartialHomeomorph.symm (m, (1 : Gtilde))
  refine hρ_not_inj fun g₁ g₂ h ↦ totalSpace_smul_left_cancel (p := q₀) (hinj ?_)
  rw [S.uTotal_smul, S.uTotal_smul, h]

end Basic

/-! ### Subsection 7.1: Necessary conditions -/

section NecessaryConditions

variable {M G Gtilde : Type u} [TopologicalSpace M]
  [Group G] [TopologicalSpace G] [Group Gtilde] [TopologicalSpace Gtilde]
  [IsTopologicalGroup Gtilde] [SimplyConnectedSpace Gtilde]
  {ρ : Gtilde →ₜ* G} {P : M → Type u}
  [TopologicalSpace (TotalSpace G P)] [∀ m, TopologicalSpace (P m)] [FiberBundle G P]
  [∀ m, MulAction Gᵐᵒᵖ (P m)] [PrincipalBundle G P]

/-- **Proposition 7.4**: for a spinor structure `Q` with simply connected group `G̃`, the map
`π_{Q*} : π₁(Q, q₀) → π₁(M, π(q₀))` is an isomorphism. It is surjective because `G̃` is
connected, and its kernel is the image of `π₁(G̃) = 1`. -/
def piQMulEquivPiM (S : SpinorStructure.{u, u, u, u, u} ρ P) (q₀ : TotalSpace Gtilde S.Q) :
    π₁(TotalSpace Gtilde S.Q, q₀) ≃* π₁(M, q₀.proj) := by
  refine MulEquiv.ofBijective (projStar Gtilde S.Q (rfl : q₀.proj = q₀.proj)) ⟨?_, ?_⟩
  · rw [injective_iff_map_eq_one]
    intro α hα
    obtain ⟨g, rfl⟩ := (principalBundle_mem_range_fibreInclusion_iff q₀ α).mpr hα
    rw [Subsingleton.elim g 1, map_one]
  · exact principalBundle_proj_surjective_pi1 q₀

omit [IsTopologicalGroup Gtilde] [SimplyConnectedSpace Gtilde] in
/-- On fundamental groups `π_{P*} ∘ u_* = π_{Q*}`, since `π_P ∘ u = π_Q`. -/
private theorem projStar_uStar (S : SpinorStructure.{u, u, u, u, u} ρ P)
    (q₀ : TotalSpace Gtilde S.Q) (α : π₁(TotalSpace Gtilde S.Q, q₀)) :
    projStar G P (rfl : projMap G P (S.uTotal q₀) = q₀.proj) (S.uStar rfl α) =
      projStar Gtilde S.Q (rfl : projMap Gtilde S.Q q₀ = q₀.proj) α := by
  obtain ⟨γ, hγ⟩ := Quotient.exists_rep α.asHom
  have hα : α = FundamentalGroup.fromPath ⟦γ⟧ := CategoryTheory.End.ext hγ.symm
  rw [hα, FundamentalGroup.mapOfEq_apply, FundamentalGroup.mapOfEq_apply,
    FundamentalGroup.mapOfEq_apply]
  apply CategoryTheory.End.ext
  exact congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun _ ↦ rfl))

/-- **Proposition 7.5**: let `K = u_*(π₁(Q, q₀)) ≤ π₁(P, u(q₀))`. Then the restriction of
`π_{P*}` to `K` is an isomorphism `K → π₁(M, π(q₀))`. This follows from Proposition 7.4 and
`π_{P*} ∘ u_* = π_{Q*}`. -/
def piPRestrictMulEquiv (S : SpinorStructure.{u, u, u, u, u} ρ P) (q₀ : TotalSpace Gtilde S.Q) :
    (S.uStar (rfl : S.uTotal q₀ = S.uTotal q₀)).range ≃* π₁(M, q₀.proj) := by
  let K := (S.uStar (rfl : S.uTotal q₀ = S.uTotal q₀)).range
  refine MulEquiv.ofBijective
    ((projStar G P (rfl : projMap G P (S.uTotal q₀) = q₀.proj)).comp K.subtype) ⟨?_, ?_⟩
  · rintro ⟨_, ⟨a, rfl⟩⟩ ⟨_, ⟨b, rfl⟩⟩ hab
    apply Subtype.ext
    have ha : projStar Gtilde S.Q (rfl : projMap Gtilde S.Q q₀ = q₀.proj) a =
        projStar Gtilde S.Q (rfl : projMap Gtilde S.Q q₀ = q₀.proj) b := by
      rw [← S.projStar_uStar q₀ a, ← S.projStar_uStar q₀ b]
      exact hab
    rw [(S.piQMulEquivPiM q₀).injective ha]
  · intro m
    obtain ⟨a, ha⟩ := (S.piQMulEquivPiM q₀).surjective m
    exact ⟨⟨S.uStar rfl a, ⟨a, rfl⟩⟩, (S.projStar_uStar q₀ a).trans ha⟩

@[simp]
theorem piPRestrictMulEquiv_apply (S : SpinorStructure.{u, u, u, u, u} ρ P)
    (q₀ : TotalSpace Gtilde S.Q) (x : (S.uStar (rfl : S.uTotal q₀ = S.uTotal q₀)).range) :
    S.piPRestrictMulEquiv q₀ x =
      projStar G P (rfl : projMap G P (S.uTotal q₀) = q₀.proj) x.val := by
  rfl

end NecessaryConditions

section FibreInclusionInjective

variable {M G Gtilde : Type*} [TopologicalSpace M]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group Gtilde] [TopologicalSpace Gtilde] [IsTopologicalGroup Gtilde]
  {ρ : Gtilde →ₜ* G} {P : M → Type*}
  [TopologicalSpace (TotalSpace G P)] [∀ m, TopologicalSpace (P m)] [FiberBundle G P]
  [∀ m, MulAction Gᵐᵒᵖ (P m)] [PrincipalBundle G P]

/-- The lifting step of Proposition 7.7. Let `γ` be a loop at `1` in `G` whose image
`i ∘ γ` in `P` is null-homotopic. Then the lift of `γ` through `ρ` starting at `1 ∈ G̃` is a
loop: the path `t ↦ q₀ · γ̃(t)` in `Q` lifts `i ∘ γ` through the covering map `u`, so it is
closed, and `G̃` acts freely. -/
private theorem exists_loop_lift_of_fibreInclusionStar_eq_one (hρ : IsCoveringMap ρ)
    (S : SpinorStructure ρ P) (q₀ : TotalSpace Gtilde S.Q) (γ : Path (1 : G) 1)
    (hγ : fibreInclusionStar (S.uTotal q₀) (FundamentalGroup.fromPath ⟦γ⟧) = 1) :
    ∃ γt : Path (1 : Gtilde) 1, ∀ t, ρ (γt t) = γ t := by
  -- Lift `γ` through `ρ` to a path `γt` starting at `1`.
  have hγ0 : γ.toContinuousMap 0 = ρ 1 := by rw [Path.coe_toContinuousMap, γ.source, map_one]
  let γt : C(I, Gtilde) := hρ.liftPath γ.toContinuousMap 1 hγ0
  have hγt_proj : ∀ t, ρ (γt t) = γ t := fun t ↦ congrFun (hρ.liftPath_lifts _ _ hγ0) t
  have hγt_zero : γt 0 = 1 := hρ.liftPath_zero _ _ hγ0
  -- The path `t ↦ q₀ · γt(t)` in `Q` lies over `i ∘ γ`.
  let liftQ : Path q₀ (op (γt 1) • q₀) :=
    { toFun := fun t ↦ op (γt t) • q₀
      continuous_toFun := by
        -- The action on the total space is `(m, q) · g = (m, q · g)`.
        change Continuous fun t : I ↦ TotalSpace.mk' Gtilde q₀.proj (op (γt t) • q₀.snd)
        exact Continuous.totalSpaceMk_smul (f := fun _ : I ↦ q₀.proj) continuous_const γt.continuous
      source' := by rw [hγt_zero, op_one, one_smul]
      target' := rfl }
  have hliftQ_proj : ∀ t, S.uTotal (liftQ t) = fibreInclusion (S.uTotal q₀) (γ t) := by
    intro t
    -- Unfold `liftQ` and `fibreInclusion`.
    change S.uTotal (op (γt t) • q₀) = op (γ t) • S.uTotal q₀
    rw [S.uTotal_smul, hγt_proj t]
  have hend_proj : S.uTotal (op (γt 1) • q₀) = S.uTotal q₀ := by
    rw [S.uTotal_smul, hγt_proj 1, γ.target, op_one, one_smul]
  -- Since `i_*[γ] = 1`, the image `u ∘ liftQ` is homotopic to the constant path.
  have h1 : ((Path.Homotopic.Quotient.mk γ).map (fibreInclusion (S.uTotal q₀))).cast
      (fibreInclusion_one (S.uTotal q₀)).symm (fibreInclusion_one (S.uTotal q₀)).symm =
      Path.Homotopic.Quotient.refl (S.uTotal q₀) := by
    rw [FundamentalGroup.mapOfEq_apply] at hγ
    exact congrArg CategoryTheory.End.asHom hγ
  have hqLift : (Path.Homotopic.Quotient.mk liftQ).map ⟨S.uTotal, S.continuous_uTotal⟩ =
      (Path.Homotopic.Quotient.refl (S.uTotal q₀)).cast rfl hend_proj := by
    rw [← h1]
    exact congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun t ↦ hliftQ_proj t))
  -- By monodromy for the covering map `u`, the lift `liftQ` is closed: `q₀ · γt(1) = q₀`.
  have hcov : IsCoveringMap S.uTotal := S.isCoveringMap_uTotal hρ
  have hmono : hcov.monodromy (Path.Homotopic.Quotient.refl (S.uTotal q₀)) ⟨q₀, rfl⟩ =
      ⟨op (γt 1) • q₀, hend_proj⟩ :=
    hcov.monodromy_eq_of_map_eq (ex := ⟨q₀, rfl⟩) (ey := ⟨op (γt 1) • q₀, hend_proj⟩)
      (Path.Homotopic.Quotient.mk liftQ) hqLift
  have hend : op (γt 1) • q₀ = op (1 : Gtilde) • q₀ := by
    rw [op_one, one_smul]
    exact congrArg Subtype.val (hmono.symm.trans (congrFun hcov.monodromy_refl ⟨q₀, rfl⟩))
  -- The action of `G̃` on `Q` is free, so `γt(1) = 1`.
  exact ⟨⟨γt, hγt_zero, totalSpace_smul_left_cancel hend⟩, hγt_proj⟩

/-- **Proposition 7.7**: if `P` has a spinor structure `u : Q → P`, then
`i_* : π₁(G, 1) → π₁(P, u(q₀))` is injective, so `i_*` is an isomorphism onto its image `I`.

If `i_*[γ] = 1` then `γ` lifts to a loop in `G̃`, which is null-homotopic because `G̃` is
simply connected; applying `ρ` shows that `γ` is null-homotopic. -/
theorem fibreInclusion_injective [SimplyConnectedSpace Gtilde] (hρ : IsCoveringMap ρ)
    (S : SpinorStructure ρ P) (q₀ : TotalSpace Gtilde S.Q) :
    Function.Injective (fibreInclusionStar (S.uTotal q₀)) := by
  rw [injective_iff_map_eq_one]
  intro g hg
  obtain ⟨γ, hγ⟩ := Quotient.exists_rep g.asHom
  have hg_eq : g = FundamentalGroup.fromPath ⟦γ⟧ := CategoryTheory.End.ext hγ.symm
  subst hg_eq
  obtain ⟨γt, hγt⟩ := exists_loop_lift_of_fibreInclusionStar_eq_one hρ S q₀ γ hg
  have hγ_eq : γ = (γt.map ρ.continuous).cast (map_one ρ).symm (map_one ρ).symm :=
    Path.ext (funext fun t ↦ (hγt t).symm)
  have hnull : Path.Homotopic.Quotient.mk γt = Path.Homotopic.Quotient.refl 1 :=
    Quotient.sound (SimplyConnectedSpace.paths_homotopic γt (Path.refl 1))
  have hmapped : ((Path.Homotopic.Quotient.mk γt).map ρ.toContinuousMap).cast
      (map_one ρ).symm (map_one ρ).symm = Path.Homotopic.Quotient.refl (1 : G) := by
    rw [hnull]
    exact congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun _ ↦ map_one ρ))
  apply CategoryTheory.End.ext
  -- Unfold `FundamentalGroup.fromPath` and the identity of the fundamental group.
  change Path.Homotopic.Quotient.mk γ = Path.Homotopic.Quotient.refl 1
  rw [hγ_eq]
  exact hmapped

end FibreInclusionInjective

section Splitting

variable {M G Gtilde : Type u} [TopologicalSpace M]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group Gtilde] [TopologicalSpace Gtilde] [IsTopologicalGroup Gtilde]
  [SimplyConnectedSpace Gtilde] {ρ : Gtilde →ₜ* G} {P : M → Type u}
  [TopologicalSpace (TotalSpace G P)] [∀ m, TopologicalSpace (P m)] [FiberBundle G P]
  [∀ m, MulAction Gᵐᵒᵖ (P m)] [PrincipalBundle G P]

/-- **Proposition 7.8**: the subgroups `K = u_*(π₁(Q, q₀))` and `I = i_*(π₁(G, 1))` of
`π₁(P, u(q₀))` have trivial intersection, and together they generate `π₁(P, u(q₀))`. That is,
`K` is a complement of the central subgroup `I`. Both parts follow from Proposition 7.5 and
exactness: `I` is the kernel of `π_{P*}`, and `π_{P*}` maps `K` isomorphically to `π₁(M)`. -/
theorem disjoint_and_sup_eq_top (S : SpinorStructure.{u, u, u, u, u} ρ P)
    (q₀ : TotalSpace Gtilde S.Q) :
    IsSplittingSubgroup (fibreInclusionStar (S.uTotal q₀)).range
      (S.uStar (rfl : S.uTotal q₀ = S.uTotal q₀)).range := by
  constructor
  · -- An element of `K ∩ I` is an element of `K` in the kernel of `π_{P*}`.
    rw [Subgroup.disjoint_def]
    intro x hxK hxJ
    have htriv : projStar G P (rfl : projMap G P (S.uTotal q₀) = q₀.proj) x = 1 :=
      (principalBundle_mem_range_fibreInclusion_iff (S.uTotal q₀) x).mp hxJ
    have h1 : (⟨x, hxK⟩ : (S.uStar (rfl : S.uTotal q₀ = S.uTotal q₀)).range) = 1 :=
      (S.piPRestrictMulEquiv q₀).injective (by
        rw [piPRestrictMulEquiv_apply, map_one]
        exact htriv)
    exact congrArg Subtype.val h1
  · -- Given `α`, choose `k ∈ K` with the same image in `π₁(M)`; then `k⁻¹ α ∈ I`.
    rw [eq_top_iff]
    intro α _
    obtain ⟨⟨k, hkK⟩, hk_eq⟩ := (S.piPRestrictMulEquiv q₀).surjective
      (projStar G P (rfl : projMap G P (S.uTotal q₀) = q₀.proj) α)
    rw [piPRestrictMulEquiv_apply] at hk_eq
    have hrem : k⁻¹ * α ∈ (fibreInclusionStar (S.uTotal q₀)).range := by
      rw [principalBundle_mem_range_fibreInclusion_iff, map_mul, map_inv, hk_eq, inv_mul_cancel]
    have hmul : α = k * (k⁻¹ * α) := by group
    rw [hmul]
    exact Subgroup.mul_mem _ (Subgroup.mem_sup_left hkK) (Subgroup.mem_sup_right hrem)

/-- **Proposition 7.8**, as an isomorphism: `π₁(P, u(q₀))` is the internal direct product
`K × I`, and so, by Propositions 7.5 and 7.7, `π₁(P, u(q₀)) ≃ π₁(M, π(q₀)) × π₁(G, 1)`. -/
def piPMulEquivProd (hρ : IsCoveringMap ρ)
    (S : SpinorStructure.{u, u, u, u, u} ρ P) (q₀ : TotalSpace Gtilde S.Q) :
    π₁(TotalSpace G P, S.uTotal q₀) ≃* π₁(M, q₀.proj) × π₁(G, 1) := by
  let K := (S.uStar (rfl : S.uTotal q₀ = S.uTotal q₀)).range
  let fI := fibreInclusionStar (S.uTotal q₀)
  let J := fI.range
  have hsplit : IsSplittingSubgroup J K := S.disjoint_and_sup_eq_top q₀
  have hcomm : ∀ (k : K) (i : J), Commute (K.subtype k) (J.subtype i) := fun k i ↦
    (commute_iff_eq _ _).mpr
      (Subgroup.mem_center_iff.mp (fibreInclusionStar_range_le_center _ i.property) k.val)
  -- The multiplication map `K × I → π₁(P)` is an isomorphism.
  let eProd : K × J ≃* π₁(TotalSpace G P, S.uTotal q₀) :=
    MulEquiv.ofBijective (MonoidHom.noncommCoprod K.subtype J.subtype hcomm)
      ⟨(MonoidHom.noncommCoprod_injective _ _ hcomm).mpr
          ⟨K.subtype_injective, J.subtype_injective, by
            rw [K.range_subtype, J.range_subtype]
            exact hsplit.left⟩,
        MonoidHom.range_eq_top.mp (by
          rw [MonoidHom.noncommCoprod_range, K.range_subtype, J.range_subtype]
          exact hsplit.right)⟩
  let eI : π₁(G, 1) ≃* J :=
    MulEquiv.ofBijective fI.rangeRestrict
      ⟨fun a b h ↦ S.fibreInclusion_injective hρ q₀ (congrArg Subtype.val h),
        fI.rangeRestrict_surjective⟩
  exact eProd.symm.trans (MulEquiv.prodCongr (S.piPRestrictMulEquiv q₀) eI.symm)

end Splitting

/-! ### Subsections 7.2 and 7.3: Equivalence of spinor structures -/

/-- The fibre component of `f x`, transported to the fibre over `b x`, for a map `f` into a
total space with `π(f x) = b x`. -/
private def fibreMap {M F X : Type*} {E : M → Type*} (f : X → TotalSpace F E) {b : X → M}
    (h : ∀ x, (f x).proj = b x) (x : X) : E (b x) :=
  cast (congrArg E (h x)) (f x).snd

private theorem mk_fibreMap {M F X : Type*} {E : M → Type*} (f : X → TotalSpace F E)
    {b : X → M}
    (h : ∀ x, (f x).proj = b x) (x : X) : TotalSpace.mk' F (b x) (fibreMap f h x) = f x :=
  TotalSpace.ext (h x).symm (cast_heq _ _)

section CoveringEquivalence

variable {M G Gtilde : Type*} [TopologicalSpace M]
  [Group G] [TopologicalSpace G] [Group Gtilde] [TopologicalSpace Gtilde]
  [IsTopologicalGroup Gtilde] [PreconnectedSpace Gtilde]
  {ρ : Gtilde →ₜ* G} {P : M → Type*}
  [TopologicalSpace (TotalSpace G P)] [∀ m, TopologicalSpace (P m)] [FiberBundle G P]
  [∀ m, MulAction Gᵐᵒᵖ (P m)] [PrincipalBundle G P]

/-- The main step of Proposition 7.11: a continuous map `f : Q₁ → Q₂` with `u₂ ∘ f = u₁`
commutes with the action of `G̃`.

Fix `q` and define `d : G̃ → G̃` by `f(q · g) = f(q) · d(g)`. Then `d` is continuous with
`ρ ∘ d = ρ` and `d(1) = 1`, so `d` and the identity are lifts of `ρ` through the covering map
`ρ` that agree at a point of the connected space `G̃`; hence `d = id`. -/
private theorem smul_of_uTotal_comp (hρ : IsCoveringMap ρ) (S₁ S₂ : SpinorStructure ρ P)
    {f : TotalSpace Gtilde S₁.Q → TotalSpace Gtilde S₂.Q} (hf : Continuous f)
    (hcomp : S₂.uTotal ∘ f = S₁.uTotal) (q : TotalSpace Gtilde S₁.Q) (g : Gtilde) :
    f (op g • q) = op g • f q := by
  have hproj : ∀ q, (f q).proj = q.proj := fun q ↦
    congrArg TotalSpace.proj (congrFun hcomp q)
  -- The points `f(q)` and `f(q · g)`, as elements of the fibre of `Q₂` over `π(q)`.
  let fq : S₂.Q q.proj := fibreMap f hproj q
  let y : Gtilde → S₂.Q q.proj :=
    fibreMap (fun g : Gtilde ↦ f (op g • q)) (b := fun _ ↦ q.proj) fun g ↦ hproj (op g • q)
  have hy : ∀ g, TotalSpace.mk' Gtilde q.proj (y g) = f (op g • q) :=
    mk_fibreMap (fun g : Gtilde ↦ f (op g • q)) (b := fun _ ↦ q.proj) fun g ↦ hproj (op g • q)
  let d : Gtilde → Gtilde := fun g ↦ division Gtilde fq (y g)
  have hd : ∀ g, op (d g) • f q = f (op g • q) := fun g ↦
    calc op (d g) • f q
        = op (d g) • TotalSpace.mk' Gtilde q.proj fq :=
          congrArg (op (d g) • ·) (mk_fibreMap f hproj q).symm
      _ = TotalSpace.mk' Gtilde q.proj (y g) :=
          congrArg (TotalSpace.mk' Gtilde q.proj) (smul_division fq (y g))
      _ = f (op g • q) := hy g
  have hcont : Continuous d :=
    Continuous.division (f := fun _ : Gtilde ↦ q.proj) continuous_const (by
      rw [funext hy]
      exact hf.comp (Continuous.totalSpaceMk_smul (f := fun _ : Gtilde ↦ q.proj)
        continuous_const continuous_id))
  have hcomp_ρ : ρ ∘ d = ρ := by
    funext g
    have h := congrArg S₂.uTotal (hd g)
    have h₁ : S₂.uTotal (f q) = S₁.uTotal q := congrFun hcomp q
    have h₂ : S₂.uTotal (f (op g • q)) = S₁.uTotal (op g • q) := congrFun hcomp (op g • q)
    rw [S₂.uTotal_smul, h₁, h₂, S₁.uTotal_smul] at h
    exact totalSpace_smul_left_cancel h
  have hd_one : d 1 = 1 := by
    refine totalSpace_smul_left_cancel (p := f q) ?_
    rw [hd 1, op_one, one_smul, one_smul]
  have hid : d = id := hρ.eq_of_comp_eq hcont continuous_id hcomp_ρ 1 hd_one
  rw [← hd g, hid, id_eq]

/-- **Proposition 7.11**: two spinor structures on `P` are equivalent if and only if their
spinor maps `u₁ : Q₁ → P` and `u₂ : Q₂ → P` are equivalent as covering spaces of `P`. -/
theorem equiv_iff_coveringEquiv (hρ : IsCoveringMap ρ) (S₁ S₂ : SpinorStructure ρ P) :
    Nonempty (Equiv S₁ S₂) ↔ Nonempty (CoveringEquiv S₁.uTotal S₂.uTotal) := by
  constructor
  · rintro ⟨e⟩
    exact ⟨⟨e.toHomeomorph, e.comp_u⟩⟩
  · rintro ⟨⟨f, hcomp⟩⟩
    exact ⟨⟨f, fun q ↦ congrArg TotalSpace.proj (congrFun hcomp q),
      smul_of_uTotal_comp hρ S₁ S₂ f.continuous hcomp, hcomp⟩⟩

end CoveringEquivalence

/-- A subgroup `K` that together with a central subgroup `J` generates the whole group is
normal. -/
private theorem normal_of_sup_eq_top_of_le_center {H : Type*} [Group H] {K J : Subgroup H}
    (hsup : K ⊔ J = ⊤) (hJ : J ≤ Subgroup.center H) : K.Normal := by
  have : J.Normal := Subgroup.normal_of_le_center hJ
  refine ⟨fun n hn g ↦ ?_⟩
  have hg : g ∈ K ⊔ J := hsup.symm ▸ Subgroup.mem_top g
  obtain ⟨k, hk, i, hi, rfl⟩ := Subgroup.mem_sup_of_normal_right.mp hg
  have hni : n * i = i * n := Subgroup.mem_center_iff.mp (hJ hi) n
  have hconj : k * i * n * (k * i)⁻¹ = k * n * k⁻¹ := by
    calc
      k * i * n * (k * i)⁻¹ = k * (i * n) * i⁻¹ * k⁻¹ := by group
      _ = k * (n * i) * i⁻¹ * k⁻¹ := by rw [hni]
      _ = k * n * k⁻¹ := by group
  rw [hconj]
  exact K.mul_mem (K.mul_mem hk hn) (K.inv_mem hk)

section SubgroupEquivalence

variable {M G Gtilde : Type u} [TopologicalSpace M]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group Gtilde] [TopologicalSpace Gtilde] [IsTopologicalGroup Gtilde]
  [SimplyConnectedSpace Gtilde] {ρ : Gtilde →ₜ* G} {P : M → Type u}
  [TopologicalSpace (TotalSpace G P)] [∀ m, TopologicalSpace (P m)] [FiberBundle G P]
  [∀ m, MulAction Gᵐᵒᵖ (P m)] [PrincipalBundle G P]

/-- **Proposition 7.12**: two spinor structures `u₁ : Q₁ → P` and `u₂ : Q₂ → P` with connected
total spaces are equivalent if and only if they determine the same subgroup of `π₁(P, p₀)`:
`u₁_*(π₁(Q₁, q₁)) = u₂_*(π₁(Q₂, q₂))`.

By Proposition 7.11 and the classification of covering spaces, the two are equivalent iff the
subgroups are conjugate. Each is normal, being a complement of the central subgroup `I`
(Proposition 7.8 and Lemma 7.6), so conjugate subgroups are equal. -/
theorem equiv_iff_range_eq (hρ : IsCoveringMap ρ)
    (S₁ S₂ : SpinorStructure.{u, u, u, u, u} ρ P)
    [PathConnectedSpace (TotalSpace Gtilde S₁.Q)]
    [LocallyPathConnectedSpace (TotalSpace Gtilde S₁.Q)]
    [PathConnectedSpace (TotalSpace Gtilde S₂.Q)]
    [LocallyPathConnectedSpace (TotalSpace Gtilde S₂.Q)]
    {p₀ : TotalSpace G P} {q₁ : TotalSpace Gtilde S₁.Q} {q₂ : TotalSpace Gtilde S₂.Q}
    (hq₁ : S₁.uTotal q₁ = p₀) (hq₂ : S₂.uTotal q₂ = p₀) :
    Nonempty (Equiv S₁ S₂) ↔ (S₁.uStar hq₁).range = (S₂.uStar hq₂).range := by
  rw [equiv_iff_coveringEquiv hρ,
    classificationOfCoveringSpaces_equiv (S₁.isCoveringMap_uTotal hρ) (S₂.isCoveringMap_uTotal hρ)
      hq₁ hq₂]
  have hnormal : (S₁.uStar hq₁).range.Normal := by
    subst hq₁
    exact normal_of_sup_eq_top_of_le_center (S₁.disjoint_and_sup_eq_top q₁).right
      (fibreInclusionStar_range_le_center _)
  have hconj : ∀ γ : π₁(TotalSpace G P, p₀),
      (S₁.uStar hq₁).range.map (MulAut.conj γ).toMonoidHom = (S₁.uStar hq₁).range :=
    Subgroup.normal_iff_map_conj_eq.mp hnormal
  constructor
  · rintro ⟨γ, hγ⟩
    rw [hconj γ] at hγ
    exact hγ.symm
  · intro h
    exact ⟨1, by rw [hconj 1, h]⟩

/-- A consequence of Proposition 7.12: spinor structures determining different subgroups of
`π₁(P, p₀)` are inequivalent. -/
theorem not_equiv_of_ne_subgroup (hρ : IsCoveringMap ρ)
    (S₁ S₂ : SpinorStructure.{u, u, u, u, u} ρ P)
    [PathConnectedSpace (TotalSpace Gtilde S₁.Q)]
    [LocallyPathConnectedSpace (TotalSpace Gtilde S₁.Q)]
    [PathConnectedSpace (TotalSpace Gtilde S₂.Q)]
    [LocallyPathConnectedSpace (TotalSpace Gtilde S₂.Q)]
    {p₀ : TotalSpace G P} {q₁ : TotalSpace Gtilde S₁.Q} {q₂ : TotalSpace Gtilde S₂.Q}
    (hq₁ : S₁.uTotal q₁ = p₀) (hq₂ : S₂.uTotal q₂ = p₀)
    (hne : (S₁.uStar hq₁).range ≠ (S₂.uStar hq₂).range) :
    ¬ Nonempty (Equiv S₁ S₂) :=
  fun heq ↦ hne ((equiv_iff_range_eq hρ S₁ S₂ hq₁ hq₂).mp heq)

end SubgroupEquivalence

end SpinorStructure

end Papers.arxiv_math_ph_0106007
