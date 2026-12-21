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

public import Papers.arxiv_math_ph_0106007.SpinorClassification

import Mathlib.Topology.Homotopy.Lifting
import TauCeti.AlgebraicTopology.FundamentalGroup.Basic
import TauCeti.Topology.Homotopy.HomotopyGroup.Homeomorph

/-!
# Spinor structures and reductions of the structure group

Section 8 of the thesis shows that spinor structures do not depend on the metric. The
argument is about principal bundles in general. Let `P → M` be a principal `G` bundle and
`R → M` a principal `H` bundle which is a reduction of `P` via `κ : R → P`, along a
homomorphism `ι : H → G` that induces an isomorphism `ι_* : π₁(H) → π₁(G)`. Then `R` has a
spinor structure if and only if `P` does, and the spinor structures of the two bundles
correspond one to one.

## Main results

* **Lemma 8.1** (`principalBundle_exact_seq_pi2_to_pi1`): for any principal bundle `P → M`
  with path-connected group `G` there is an exact sequence
  `π₂(M) → π₁(G) → π₁(P) → π₁(M) → 0`, with first map `principalBundleBoundaryHom` and second
  map `i_*`.
* **Lemma 8.2** (`reduction_commutes_boundary`, `reduction_commutes_fibreInclusion`,
  `reduction_commutes_proj`, `reductionPi1MulEquiv`): the exact sequences of `R` and of `P`
  form a commuting diagram, with vertical maps the identity of `π₂(M)`, `ι_*`, `κ_*` and the
  identity of `π₁(M)`. Hence `κ_* : π₁(R) → π₁(P)` is an isomorphism.
* **Proposition 8.3** (`reduction_isSplittingSubgroup_iff`,
  `reduction_fibreInclusion_injective_iff`, `reduction_exists_spinorStructure_iff`): a
  subgroup `K ≤ π₁(R)` satisfies the hypotheses of the Existence Theorem for `R` if and only if
  `κ_*(K) ≤ π₁(P)` satisfies them for `P`. Thus `R` has a spinor structure if and only if `P`
  has one.
* **Proposition 8.4** (`reductionSpinorStructuresEquiv`, `reductionSpinorStructureLift`):
  there is a one to one correspondence between spinor structures for `R` and for `P`, and if
  `S` corresponds to `Q` then `S` is a reduction of `Q`, via a map `κ̃ : S → Q` along the lift
  `ι̃ : H̃ → G̃` of `ι` to the covering groups (`liftCoveringHom`).

## Notation

`homStar ι` is `ι_* : π₁(H, 1) →* π₁(G, 1)`. The map `κ_* : π₁(R, r₀) →* π₁(P, κ(r₀))` is
written `FundamentalGroup.mapOfEq κ.toTotalMap rfl`, and as an isomorphism it is
`reductionPi1MulEquiv`.
-/

public section

noncomputable section

open Bundle CategoryTheory MulOpposite Set Topology
open TauCeti TauCeti.PrincipalBundle
open scoped unitInterval Topology.Homotopy

namespace Papers.arxiv_math_ph_0106007

/-! ### Lemma 8.1: the exact sequence `π₂(M) → π₁(G) → π₁(P) → π₁(M) → 0` -/

section ExactSequence

universe u

variable {M G : Type u} [TopologicalSpace M] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {P : M → Type u} [TopologicalSpace (TotalSpace G P)] [∀ m, TopologicalSpace (P m)]
  [FiberBundle G P] [∀ m, MulAction Gᵐᵒᵖ (P m)] [PrincipalBundle G P]

variable (G P) in
/-- The bundle projection `π : P → M` as a morphism of `TopCat`, the form in which the exact
homotopy sequence of a Serre fibration is stated. -/
private abbrev projHom : TopCat.of (TotalSpace G P) ⟶ TopCat.of M :=
  TopCat.ofHom (projMap G P)

omit [Group G] [IsTopologicalGroup G] [∀ m, MulAction Gᵐᵒᵖ (P m)] [PrincipalBundle G P] in
variable (G P) in
/-- The projection of a principal bundle is a Serre fibration. -/
private theorem projHom_mem_serreFibrations : TauCeti.TopCat.serreFibrations (projHom G P) :=
  TauCeti.TopCat.mem_serreFibrations_proj G P

/-- The point `p₀`, as a point of the fibre of `π` over `π(p₀)`. -/
private abbrev fibrePoint (p₀ : TotalSpace G P) : (projHom G P).fiber p₀.proj :=
  ⟨p₀, Set.mem_singleton_iff.mpr rfl⟩

/-- The connecting homomorphism `π₂(M, π(p₀)) →* π₁(G, 1)` of a principal `G` bundle `P → M`
(written `h_*` in Lemma 8.1). It is the boundary map of the Serre fibration `π : P → M`, read
in `G` through the identification `fibreHomeomorphGroup p₀` of the fibre through `p₀` with
`G`. -/
def principalBundleBoundaryHom (p₀ : TotalSpace G P) :
    HomotopyGroup (Option (Fin 1)) M p₀.proj →* π₁(G, 1) :=
  HomotopyGroup.pi1MulEquivFundamentalGroup.toMonoidHom.comp
    (TauCeti.TopCat.fibrationBoundaryOfHomeomorphHom (Fin 1)
      (projHom_mem_serreFibrations G P) (e := fibrePoint p₀)
      (fibreHomeomorphGroup p₀) (fibreHomeomorphGroup_self p₀))

/-- The connecting homomorphism, as the boundary map of the fibration `π` read in `G` and then
transported from `π_1` to the fundamental group. -/
private theorem principalBundleBoundaryHom_apply (p₀ : TotalSpace G P)
    (a : HomotopyGroup (Option (Fin 1)) M p₀.proj) :
    principalBundleBoundaryHom p₀ a =
      HomotopyGroup.pi1EquivFundamentalGroup
        (TauCeti.TopCat.fibrationBoundaryOfHomeomorph (Fin 1)
          (projHom_mem_serreFibrations G P) (e := fibrePoint p₀)
          (fibreHomeomorphGroup p₀) (fibreHomeomorphGroup_self p₀) a) :=
  congrArg HomotopyGroup.pi1EquivFundamentalGroup
    (congrFun (TauCeti.TopCat.coe_fibrationBoundaryOfHomeomorphHom (N := Fin 1)
      (projHom_mem_serreFibrations G P)
      (fibreHomeomorphGroup p₀) (fibreHomeomorphGroup_self p₀)) a)

/-- Exactness of the sequence of Lemma 8.1 at `π₁(G, 1)`: the image of the connecting
homomorphism is the kernel of `i_*`. -/
private theorem range_principalBundleBoundaryHom (p₀ : TotalSpace G P) :
    (principalBundleBoundaryHom p₀).range = (fibreInclusionStar p₀).ker := by
  have hserre := projHom_mem_serreFibrations G P
  let φ := fibreHomeomorphGroup p₀
  have hφ : φ (fibrePoint p₀) = 1 := fibreHomeomorphGroup_self p₀
  have hi : ∀ g : G, fibreInclusion p₀ g = (φ.symm g).val := fun g ↦
    (fibreHomeomorphGroup_symm_val p₀ g).symm
  -- A class of `π₁(G, 1)` is a boundary exactly when `i` sends it to the constant class.
  have hex : ∀ c : π_ 1 G 1,
      c ∈ Set.range (TauCeti.TopCat.fibrationBoundaryOfHomeomorph (Fin 1) hserre φ hφ) ↔
        HomotopyGroup.map (fibreInclusion p₀) (fibreInclusion_one p₀) c = ⟦GenLoop.const⟧ :=
    fun c ↦ TauCeti.TopCat.mem_range_fibrationBoundaryOfHomeomorph_iff
      (N := Fin 1) hserre hφ hi (fibreInclusion_one p₀)
  have h1 : HomotopyGroup.pi1EquivFundamentalGroup
      (⟦GenLoop.const⟧ : π_ 1 (TotalSpace G P) p₀) = 1 :=
    map_one HomotopyGroup.pi1MulEquivFundamentalGroup
  ext g
  rw [MonoidHom.mem_range, MonoidHom.mem_ker]
  constructor
  · rintro ⟨a, rfl⟩
    have hmap := congrArg HomotopyGroup.pi1EquivFundamentalGroup ((hex _).mp ⟨a, rfl⟩)
    rw [HomotopyGroup.pi1EquivFundamentalGroup_map, h1] at hmap
    rw [principalBundleBoundaryHom_apply]
    exact hmap
  · intro hg
    let c : π_ 1 G 1 := HomotopyGroup.pi1MulEquivFundamentalGroup.symm g
    have hc : HomotopyGroup.pi1EquivFundamentalGroup c = g :=
      MulEquiv.apply_symm_apply HomotopyGroup.pi1MulEquivFundamentalGroup g
    obtain ⟨a, ha⟩ := (hex c).mpr <| HomotopyGroup.pi1EquivFundamentalGroup.injective <| by
      rw [HomotopyGroup.pi1EquivFundamentalGroup_map, hc, h1]
      exact hg
    refine ⟨a, ?_⟩
    rw [principalBundleBoundaryHom_apply]
    exact (congrArg HomotopyGroup.pi1EquivFundamentalGroup ha).trans hc

/-- **Lemma 8.1**: for any principal fibre bundle `π : P → M` with path-connected group `G`,
there is an exact sequence `π₂(M) → π₁(G) → π₁(P) → π₁(M) → 0`, where
`i_* : π₁(G) → π₁(P)` is induced by the action of `G` on a fibre. The three conjuncts are
exactness at `π₁(G)`, exactness at `π₁(P)`, and surjectivity of `π_*`. -/
theorem principalBundle_exact_seq_pi2_to_pi1 [PathConnectedSpace G] (p₀ : TotalSpace G P) :
    (principalBundleBoundaryHom p₀).range = (fibreInclusionStar p₀).ker ∧
      (fibreInclusionStar p₀).range = (projStar G P (rfl : projMap G P p₀ = p₀.proj)).ker ∧
      Function.Surjective (projStar G P (rfl : projMap G P p₀ = p₀.proj)) :=
  ⟨range_principalBundleBoundaryHom p₀,
    Subgroup.ext fun α ↦
      (principalBundle_mem_range_fibreInclusion_iff p₀ α).trans MonoidHom.mem_ker.symm,
    principalBundle_proj_surjective_pi1 p₀⟩

end ExactSequence

/-- Let `f` be a map between the total spaces of two bundles over the same base which
preserves the projections. Then `f x` is the point over `π(x)` whose fibre coordinate is that
of `f x`, transported along `π(f x) = π(x)`. -/
private theorem totalSpace_mk_cast_snd_apply {B F F' : Type*} {E : B → Type*} {E' : B → Type*}
    (f : TotalSpace F E → TotalSpace F' E') (hproj : ∀ x, (f x).proj = x.proj)
    (x : TotalSpace F E) :
    TotalSpace.mk' F' x.proj (cast (congrArg E' (hproj x)) (f x).snd) = f x :=
  TotalSpace.ext (hproj x).symm (cast_heq _ _)

/-- An isomorphism of groups preserves complements: `e(K)` is a complement of `e(J)` if and
only if `K` is a complement of `J`. -/
private theorem isSplittingSubgroup_map_iff {A B : Type*} [Group A] [Group B] (e : A ≃* B)
    (J K : Subgroup A) :
    IsSplittingSubgroup (J.map e.toMonoidHom) (K.map e.toMonoidHom) ↔
      IsSplittingSubgroup J K := by
  -- Unfold `IsSplittingSubgroup`, with images taken by the order isomorphism `e.mapSubgroup`.
  change Disjoint (e.mapSubgroup K) (e.mapSubgroup J) ∧ e.mapSubgroup K ⊔ e.mapSubgroup J = ⊤ ↔
    Disjoint K J ∧ K ⊔ J = ⊤
  rw [disjoint_map_orderIso_iff, ← map_sup, map_eq_top_iff]

/-! ### Lemma 8.2: the commuting diagram of a reduction -/

section ReductionInvariance

universe u

variable {M H G : Type u} [TopologicalSpace M]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {ι : H →ₜ* G}
  {R : M → Type u} [TopologicalSpace (TotalSpace H R)] [∀ m, TopologicalSpace (R m)]
  [FiberBundle H R] [∀ m, MulAction Hᵐᵒᵖ (R m)] [PrincipalBundle H R]
  {P : M → Type u} [TopologicalSpace (TotalSpace G P)] [∀ m, TopologicalSpace (P m)]
  [FiberBundle G P] [∀ m, MulAction Gᵐᵒᵖ (P m)] [PrincipalBundle G P]

/-- The homomorphism `ι_* : π₁(H, 1) →* π₁(G, 1)` induced by a continuous homomorphism
`ι : H → G` of topological groups. -/
abbrev homStar (ι : H →ₜ* G) : π₁(H, 1) →* π₁(G, 1) :=
  FundamentalGroup.mapOfEq ι.toContinuousMap (map_one ι)

/-- The reduction map `κ : R → P` as a continuous map of total spaces. -/
@[expose] def PrincipalReduction.toTotalMap (κ : PrincipalReduction ι R P) :
    C(TotalSpace H R, TotalSpace G P) :=
  ⟨fun r ↦ TotalSpace.mk' G r.proj (κ.toFun r.proj r.snd), κ.continuous_total⟩

omit [IsTopologicalGroup H] [IsTopologicalGroup G] [∀ m, TopologicalSpace (R m)]
  [FiberBundle H R] [PrincipalBundle H R] [∀ m, TopologicalSpace (P m)] [FiberBundle G P]
  [PrincipalBundle G P] in
/-- The reduction map is equivariant along `ι`: `κ(r · h) = κ(r) · ι(h)`. -/
theorem PrincipalReduction.toTotalMap_smul (κ : PrincipalReduction ι R P)
    (r : TotalSpace H R) (h : H) :
    κ.toTotalMap (op h • r) = op (ι h) • κ.toTotalMap r := by
  cases r with
  | mk m x =>
    exact TotalSpace.ext rfl (heq_of_eq (κ.equivariant m x h))

/-- A continuous map `F : R → P` of total spaces which covers the identity of `M` and
satisfies `F(r · h) = F(r) · ι(h)` is a reduction of `P` to `R`. -/
private def PrincipalReduction.ofTotalMap (F : C(TotalSpace H R, TotalSpace G P))
    (hproj : ∀ r, (F r).proj = r.proj) (hsmul : ∀ r (h : H), F (op h • r) = op (ι h) • F r) :
    PrincipalReduction ι R P where
  toFun m r := cast (congrArg P (hproj ⟨m, r⟩)) (F ⟨m, r⟩).snd
  continuous_total :=
    (congrArg Continuous (funext (totalSpace_mk_cast_snd_apply F hproj))).mpr F.continuous
  equivariant m r h := TotalSpace.mk_inj.mp <|
    (totalSpace_mk_cast_snd_apply F hproj ⟨m, op h • r⟩).trans <| (hsmul ⟨m, r⟩ h).trans <|
      congrArg (op (ι h) • ·) (totalSpace_mk_cast_snd_apply F hproj ⟨m, r⟩).symm

omit [IsTopologicalGroup H] [IsTopologicalGroup G] [∀ m, TopologicalSpace (R m)]
  [FiberBundle H R] [PrincipalBundle H R] [∀ m, TopologicalSpace (P m)] [FiberBundle G P]
  [PrincipalBundle G P] in
/-- The total-space map of `PrincipalReduction.ofTotalMap F` is `F`. -/
private theorem PrincipalReduction.toTotalMap_ofTotalMap
    (F : C(TotalSpace H R, TotalSpace G P)) (hproj : ∀ r, (F r).proj = r.proj)
    (hsmul : ∀ r (h : H), F (op h • r) = op (ι h) • F r) (r : TotalSpace H R) :
    (PrincipalReduction.ofTotalMap F hproj hsmul).toTotalMap r = F r :=
  totalSpace_mk_cast_snd_apply F hproj r

omit [IsTopologicalGroup H] [IsTopologicalGroup G] [PrincipalBundle H R]
  [PrincipalBundle G P] in
/-- A reduction `κ : R → P` is a map of fibrations over the identity of `M`. -/
private theorem reduction_commSq (κ : PrincipalReduction ι R P) :
    CommSq (TopCat.ofHom κ.toTotalMap) (projHom H R) (projHom G P) (𝟙 (TopCat.of M)) :=
  ⟨rfl⟩

/-- Under the identifications of the fibres of `R` and of `P` through `r₀` and `κ(r₀)` with
`H` and `G`, the map of fibres induced by `κ` is `ι`. -/
private theorem fibreHomeomorphGroup_fiberMap (κ : PrincipalReduction ι R P)
    (r₀ : TotalSpace H R) (x : (projHom H R).fiber r₀.proj) :
    fibreHomeomorphGroup (κ.toTotalMap r₀) (((reduction_commSq κ).fiberMap r₀.proj).hom x) =
      ι (fibreHomeomorphGroup r₀ x) := by
  obtain ⟨⟨m, r⟩, hm⟩ := x
  obtain rfl : m = r₀.proj := Set.mem_singleton_iff.mp hm
  have hx : ((reduction_commSq κ).fiberMap r₀.proj).hom ⟨⟨r₀.proj, r⟩, hm⟩ =
      ⟨⟨r₀.proj, κ.toFun r₀.proj r⟩, Set.mem_singleton_iff.mpr rfl⟩ :=
    Subtype.ext (CommSq.fiberMap_apply_coe (reduction_commSq κ) r₀.proj ⟨⟨r₀.proj, r⟩, hm⟩)
  rw [hx]
  refine (fibreHomeomorphGroup_apply (κ.toTotalMap r₀) _).trans
    (Eq.trans ?_ (congrArg ι (fibreHomeomorphGroup_apply r₀ _)).symm)
  -- All points lie over `r₀.proj`, so the casts between fibres are trivial.
  change division G (κ.toFun r₀.proj r₀.snd) (κ.toFun r₀.proj r) = ι (division H r₀.snd r)
  rw [division_eq_iff, ← κ.equivariant, smul_division]

omit [IsTopologicalGroup H] [IsTopologicalGroup G] [PrincipalBundle H R]
  [PrincipalBundle G P] in
/-- Naturality of the boundary map of a Serre fibration, for the map of fibrations `κ`: the
boundary of `a : π₂(M)` in the fibre of `P` is the image of its boundary in the fibre of
`R`. -/
private theorem fibrationBoundary_reduction (κ : PrincipalReduction ι R P)
    (r₀ : TotalSpace H R) (a : HomotopyGroup (Option (Fin 1)) M r₀.proj)
    (hpt : ((reduction_commSq κ).fiberMap r₀.proj).hom (fibrePoint r₀) =
      fibrePoint (κ.toTotalMap r₀)) :
    TauCeti.TopCat.fibrationBoundary (projHom_mem_serreFibrations G P)
        (fibrePoint (κ.toTotalMap r₀)) a =
      HomotopyGroup.map ((reduction_commSq κ).fiberMap r₀.proj).hom hpt
        (TauCeti.TopCat.fibrationBoundary (projHom_mem_serreFibrations H R)
          (fibrePoint r₀) a) := by
  have ha : HomotopyGroup.map (TopCat.Hom.hom (𝟙 (TopCat.of M)))
      (rfl : (TopCat.Hom.hom (𝟙 (TopCat.of M))) r₀.proj = r₀.proj) a = a :=
    HomotopyGroup.map_id_apply a
  have hnat := TauCeti.TopCat.fibrationBoundary_map (N := Fin 1) (e := fibrePoint r₀)
    (reduction_commSq κ) (projHom_mem_serreFibrations H R)
    (projHom_mem_serreFibrations G P) a
  -- Naturality is stated at the basepoint `κ(r₀)` presented as the image of `r₀`.
  have key : ∀ (y : (projHom G P).fiber r₀.proj)
      (hy : ((reduction_commSq κ).fiberMap r₀.proj).hom (fibrePoint r₀) = y),
      TauCeti.TopCat.fibrationBoundary (projHom_mem_serreFibrations G P) y a =
        HomotopyGroup.map ((reduction_commSq κ).fiberMap r₀.proj).hom hy
          (TauCeti.TopCat.fibrationBoundary (projHom_mem_serreFibrations H R)
            (fibrePoint r₀) a) := by
    rintro _ rfl
    exact (congrArg (TauCeti.TopCat.fibrationBoundary
      (projHom_mem_serreFibrations G P) _) ha.symm).trans hnat
  exact key _ hpt

/-- The first square of Lemma 8.2 before passing to fundamental groups: the boundary maps of
`R` and of `P`, read in `H` and in `G`, are intertwined by `ι`. -/
private theorem map_fibrationBoundaryOfHomeomorph (κ : PrincipalReduction ι R P)
    (r₀ : TotalSpace H R) (a : HomotopyGroup (Option (Fin 1)) M r₀.proj) :
    HomotopyGroup.map ι.toContinuousMap (map_one ι)
        (TauCeti.TopCat.fibrationBoundaryOfHomeomorph (Fin 1)
          (projHom_mem_serreFibrations H R) (e := fibrePoint r₀)
          (fibreHomeomorphGroup r₀) (fibreHomeomorphGroup_self r₀) a) =
      TauCeti.TopCat.fibrationBoundaryOfHomeomorph (Fin 1)
        (projHom_mem_serreFibrations G P) (e := fibrePoint (κ.toTotalMap r₀))
        (fibreHomeomorphGroup (κ.toTotalMap r₀)) (fibreHomeomorphGroup_self (κ.toTotalMap r₀))
        a := by
  let φR : (projHom H R).fiber r₀.proj ≃ₜ H := fibreHomeomorphGroup r₀
  let φP : (projHom G P).fiber r₀.proj ≃ₜ G := fibreHomeomorphGroup (κ.toTotalMap r₀)
  have hφR : φR (fibrePoint r₀) = 1 := fibreHomeomorphGroup_self r₀
  have hφP : φP (fibrePoint (κ.toTotalMap r₀)) = 1 :=
    fibreHomeomorphGroup_self (κ.toTotalMap r₀)
  have hpt : ((reduction_commSq κ).fiberMap r₀.proj).hom (fibrePoint r₀) =
      fibrePoint (κ.toTotalMap r₀) :=
    Subtype.ext (CommSq.fiberMap_apply_coe (reduction_commSq κ) r₀.proj (fibrePoint r₀))
  have h1 : ((⟨φP, φP.continuous⟩ : C((projHom G P).fiber r₀.proj, G)).comp
      ((reduction_commSq κ).fiberMap r₀.proj).hom) (fibrePoint r₀) = 1 :=
    (congrArg φP hpt).trans hφP
  -- The boundary maps read in `H` and in `G` are the boundary maps followed by `φ_R`, `φ_P`.
  have hR : TauCeti.TopCat.fibrationBoundaryOfHomeomorph (Fin 1)
      (projHom_mem_serreFibrations H R) (e := fibrePoint r₀) φR hφR a =
      HomotopyGroup.map ⟨φR, φR.continuous⟩ hφR (TauCeti.TopCat.fibrationBoundary
        (projHom_mem_serreFibrations H R) (fibrePoint r₀) a) :=
    (TauCeti.TopCat.fibrationBoundaryOfHomeomorph_apply _ _ _ _).trans
      (HomotopyGroup.homeomorphEquivOfEq_apply _ _ _)
  have hP : TauCeti.TopCat.fibrationBoundaryOfHomeomorph (Fin 1)
      (projHom_mem_serreFibrations G P) (e := fibrePoint (κ.toTotalMap r₀)) φP hφP a =
      HomotopyGroup.map ⟨φP, φP.continuous⟩ hφP (TauCeti.TopCat.fibrationBoundary
        (projHom_mem_serreFibrations G P) (fibrePoint (κ.toTotalMap r₀)) a) :=
    (TauCeti.TopCat.fibrationBoundaryOfHomeomorph_apply _ _ _ _).trans
      (HomotopyGroup.homeomorphEquivOfEq_apply _ _ _)
  -- By naturality, both sides are induced by the same map `φ_P ∘ κ = ι ∘ φ_R` of fibres.
  exact (congrArg (HomotopyGroup.map ι.toContinuousMap (map_one ι)) hR).trans <|
    (HomotopyGroup.map_comp_apply _ _ _ _ _).trans <|
    (HomotopyGroup.map_congr
      (ContinuousMap.ext fun x ↦ (fibreHomeomorphGroup_fiberMap κ r₀ x).symm) _ h1 _).trans <|
    (HomotopyGroup.map_comp_apply ⟨φP, φP.continuous⟩ hφP
      ((reduction_commSq κ).fiberMap r₀.proj).hom hpt _).symm.trans <|
    (congrArg (HomotopyGroup.map ⟨φP, φP.continuous⟩ hφP)
      (fibrationBoundary_reduction κ r₀ a hpt).symm).trans hP.symm

/-- **Lemma 8.2**, first square: `ι_* ∘ ∂_R = ∂_P` on `π₂(M)`, where `∂_R` and `∂_P` are the
connecting homomorphisms of `R` and of `P`. -/
theorem reduction_commutes_boundary (κ : PrincipalReduction ι R P) (r₀ : TotalSpace H R)
    (a : HomotopyGroup (Option (Fin 1)) M r₀.proj) :
    homStar ι (principalBundleBoundaryHom r₀ a) =
      principalBundleBoundaryHom (κ.toTotalMap r₀) a :=
  (congrArg (homStar ι) (principalBundleBoundaryHom_apply r₀ a)).trans <|
    (HomotopyGroup.pi1EquivFundamentalGroup_map _ _ _).symm.trans <|
      (congrArg HomotopyGroup.pi1EquivFundamentalGroup
        (map_fibrationBoundaryOfHomeomorph κ r₀ a)).trans
        (principalBundleBoundaryHom_apply (κ.toTotalMap r₀) a).symm

/-- **Lemma 8.2**, second square: `κ_* ∘ i_{R*} = i_{P*} ∘ ι_*` on `π₁(H)`. -/
theorem reduction_commutes_fibreInclusion (κ : PrincipalReduction ι R P) (r₀ : TotalSpace H R)
    (h : π₁(H, 1)) :
    FundamentalGroup.mapOfEq κ.toTotalMap rfl (fibreInclusionStar r₀ h) =
      fibreInclusionStar (κ.toTotalMap r₀) (homStar ι h) :=
  FundamentalGroup.mapOfEq_mapOfEq_eq_mapOfEq_mapOfEq
    (f₁ := fibreInclusion r₀) (g₁ := κ.toTotalMap) (f₂ := ι.toContinuousMap)
    (g₂ := fibreInclusion (κ.toTotalMap r₀))
    (ContinuousMap.ext fun g ↦ κ.toTotalMap_smul r₀ g) _ _ _ _ h

omit [IsTopologicalGroup H] [IsTopologicalGroup G] [PrincipalBundle H R]
  [PrincipalBundle G P] in
/-- **Lemma 8.2**, third square: `π_{P*} ∘ κ_* = π_{R*}` on `π₁(R)`. -/
theorem reduction_commutes_proj (κ : PrincipalReduction ι R P) (r₀ : TotalSpace H R)
    (α : π₁(TotalSpace H R, r₀)) :
    projStar G P (rfl : projMap G P (κ.toTotalMap r₀) = (κ.toTotalMap r₀).proj)
        (FundamentalGroup.mapOfEq κ.toTotalMap rfl α) =
      projStar H R (rfl : projMap H R r₀ = r₀.proj) α :=
  FundamentalGroup.mapOfEq_mapOfEq_eq_mapOfEq (ContinuousMap.ext fun _ ↦ rfl) _ _ _ α

section Transfer

variable [PathConnectedSpace H] [PathConnectedSpace G]

/-- `κ_*` is injective: the first half of the diagram chase proving Lemma 8.2. -/
private theorem reduction_mapOfEq_injective (κ : PrincipalReduction ι R P)
    (hι : Function.Bijective (homStar ι)) (r₀ : TotalSpace H R) :
    Function.Injective (FundamentalGroup.mapOfEq κ.toTotalMap
      (rfl : κ.toTotalMap r₀ = κ.toTotalMap r₀)) := by
  obtain ⟨hGR, hRR, -⟩ := principalBundle_exact_seq_pi2_to_pi1 r₀
  obtain ⟨hGP, -, -⟩ := principalBundle_exact_seq_pi2_to_pi1 (κ.toTotalMap r₀)
  refine (injective_iff_map_eq_one _).mpr fun x hx ↦ ?_
  -- `x` dies in `π₁(M)`, so by exactness `x = i_{R*}(h)` for some `h : π₁(H)`.
  obtain ⟨h, rfl⟩ : x ∈ (fibreInclusionStar r₀).range := by
    rw [hRR, MonoidHom.mem_ker, ← reduction_commutes_proj κ r₀ x, hx]
    exact map_one _
  -- Then `i_{P*}(ι_* h) = 1`, so by exactness `ι_* h = ∂_P a = ι_* (∂_R a)` for some `a`.
  obtain ⟨a, ha⟩ : homStar ι h ∈ (principalBundleBoundaryHom (κ.toTotalMap r₀)).range := by
    rw [hGP, MonoidHom.mem_ker, ← reduction_commutes_fibreInclusion κ r₀ h, hx]
  -- As `ι_*` is injective, `h = ∂_R a`, which `i_{R*}` sends to `1`.
  have hh : principalBundleBoundaryHom r₀ a = h :=
    hι.injective ((reduction_commutes_boundary κ r₀ a).trans ha)
  exact MonoidHom.mem_ker.mp (by rw [← hGR]; exact ⟨a, hh⟩)

/-- `κ_*` is surjective: the second half of the diagram chase proving Lemma 8.2. -/
private theorem reduction_mapOfEq_surjective (κ : PrincipalReduction ι R P)
    (hι : Function.Bijective (homStar ι)) (r₀ : TotalSpace H R) :
    Function.Surjective (FundamentalGroup.mapOfEq κ.toTotalMap
      (rfl : κ.toTotalMap r₀ = κ.toTotalMap r₀)) := by
  obtain ⟨-, -, hπR⟩ := principalBundle_exact_seq_pi2_to_pi1 r₀
  obtain ⟨-, hPP, -⟩ := principalBundle_exact_seq_pi2_to_pi1 (κ.toTotalMap r₀)
  intro y
  -- Lift the image of `y` in `π₁(M)` to some `x : π₁(R)`.
  obtain ⟨x, hx⟩ := hπR (projStar G P (rfl : projMap G P (κ.toTotalMap r₀) = _) y)
  -- Then `(κ_* x)⁻¹ * y` dies in `π₁(M)`, so it is `i_{P*}(g)` with `g = ι_* h`.
  obtain ⟨g, hg⟩ : (FundamentalGroup.mapOfEq κ.toTotalMap rfl x)⁻¹ * y ∈
      (fibreInclusionStar (κ.toTotalMap r₀)).range := by
    rw [hPP, MonoidHom.mem_ker, map_mul, map_inv, reduction_commutes_proj κ r₀ x, hx,
      inv_mul_cancel]
  obtain ⟨h, rfl⟩ := hι.surjective g
  -- Hence `y = κ_* x * i_{P*}(ι_* h) = κ_* (x * i_{R*} h)`.
  refine ⟨x * fibreInclusionStar r₀ h, ?_⟩
  rw [map_mul, reduction_commutes_fibreInclusion κ r₀ h, hg, mul_inv_cancel_left]

/-- **Lemma 8.2**: let `κ : R → P` be a reduction of the principal `G` bundle `P` to the
principal `H` bundle `R`, with `H` and `G` path-connected. If `ι_* : π₁(H) → π₁(G)` is an
isomorphism, then `κ_* : π₁(R) → π₁(P)` is an isomorphism. -/
def reductionPi1MulEquiv (κ : PrincipalReduction ι R P) (hι : Function.Bijective (homStar ι))
    (r₀ : TotalSpace H R) :
    π₁(TotalSpace H R, r₀) ≃* π₁(TotalSpace G P, κ.toTotalMap r₀) :=
  MulEquiv.ofBijective (FundamentalGroup.mapOfEq κ.toTotalMap rfl)
    ⟨reduction_mapOfEq_injective κ hι r₀, reduction_mapOfEq_surjective κ hι r₀⟩

/-- The underlying homomorphism of `reductionPi1MulEquiv` is `κ_*`. -/
theorem reductionPi1MulEquiv_toMonoidHom (κ : PrincipalReduction ι R P)
    (hι : Function.Bijective (homStar ι)) (r₀ : TotalSpace H R) :
    (reductionPi1MulEquiv κ hι r₀).toMonoidHom =
      FundamentalGroup.mapOfEq κ.toTotalMap (rfl : κ.toTotalMap r₀ = κ.toTotalMap r₀) := by
  rfl

/-! ### Proposition 8.3: splitting subgroups and existence -/

/-- `κ_*` carries `i_{R*}(π₁(H))` onto `i_{P*}(π₁(G))`. -/
private theorem map_range_fibreInclusionStar (κ : PrincipalReduction ι R P)
    (hι : Function.Bijective (homStar ι)) (r₀ : TotalSpace H R) :
    (fibreInclusionStar r₀).range.map (reductionPi1MulEquiv κ hι r₀).toMonoidHom =
      (fibreInclusionStar (κ.toTotalMap r₀)).range := by
  have hcomp : (reductionPi1MulEquiv κ hι r₀).toMonoidHom.comp (fibreInclusionStar r₀) =
      (fibreInclusionStar (κ.toTotalMap r₀)).comp (homStar ι) :=
    MonoidHom.ext (reduction_commutes_fibreInclusion κ r₀)
  rw [← MonoidHom.range_comp, hcomp, MonoidHom.range_comp,
    MonoidHom.range_eq_top.mpr hι.surjective, ← MonoidHom.range_eq_map]

/-- **Proposition 8.3**, for subgroups: under the hypotheses of Lemma 8.2, a subgroup
`K ≤ π₁(R)` is a complement of `i_{R*}(π₁(H))` if and only if `κ_*(K) ≤ π₁(P)` is a
complement of `i_{P*}(π₁(G))`. -/
theorem reduction_isSplittingSubgroup_iff (κ : PrincipalReduction ι R P)
    (hι : Function.Bijective (homStar ι)) (r₀ : TotalSpace H R)
    (K : Subgroup π₁(TotalSpace H R, r₀)) :
    IsSplittingSubgroup (fibreInclusionStar r₀).range K ↔
      IsSplittingSubgroup (fibreInclusionStar (κ.toTotalMap r₀)).range
        (K.map (reductionPi1MulEquiv κ hι r₀).toMonoidHom) := by
  rw [← map_range_fibreInclusionStar κ hι r₀, isSplittingSubgroup_map_iff]

/-- **Proposition 8.3**, for the fibre inclusions: under the hypotheses of Lemma 8.2,
`i_{R*} : π₁(H) → π₁(R)` is injective if and only if `i_{P*} : π₁(G) → π₁(P)` is. -/
theorem reduction_fibreInclusion_injective_iff (κ : PrincipalReduction ι R P)
    (hι : Function.Bijective (homStar ι)) (r₀ : TotalSpace H R) :
    Function.Injective (fibreInclusionStar r₀) ↔
      Function.Injective (fibreInclusionStar (κ.toTotalMap r₀)) := by
  have hcomp : ⇑(reductionPi1MulEquiv κ hι r₀) ∘ ⇑(fibreInclusionStar r₀) =
      ⇑(fibreInclusionStar (κ.toTotalMap r₀)) ∘ ⇑(homStar ι) :=
    funext (reduction_commutes_fibreInclusion κ r₀)
  rw [← (reductionPi1MulEquiv κ hι r₀).injective.of_comp_iff, hcomp]
  exact Function.Injective.of_comp_iff' _ hι

/-- Proposition 8.3 as a bijection: `K ↦ κ_*(K)`, from the complements of `i_{R*}(π₁(H))` in
`π₁(R)` to the complements of `i_{P*}(π₁(G))` in `π₁(P)`. -/
private def reductionSplittingSubgroupsEquiv (κ : PrincipalReduction ι R P)
    (hι : Function.Bijective (homStar ι)) (r₀ : TotalSpace H R) :
    {K : Subgroup π₁(TotalSpace H R, r₀) //
        IsSplittingSubgroup (fibreInclusionStar r₀).range K} ≃
      {L : Subgroup π₁(TotalSpace G P, κ.toTotalMap r₀) //
        IsSplittingSubgroup (fibreInclusionStar (κ.toTotalMap r₀)).range L} :=
  (reductionPi1MulEquiv κ hι r₀).mapSubgroup.toEquiv.subtypeEquiv
    (reduction_isSplittingSubgroup_iff κ hι r₀)

variable {Htilde Gtilde : Type u}
  [Group Htilde] [TopologicalSpace Htilde] [IsTopologicalGroup Htilde]
  [SimplyConnectedSpace Htilde] [LocallyPathConnectedSpace Htilde]
  [Group Gtilde] [TopologicalSpace Gtilde] [IsTopologicalGroup Gtilde]
  [SimplyConnectedSpace Gtilde] [LocallyPathConnectedSpace Gtilde]
  {ρH : Htilde →ₜ* H} {ρG : Gtilde →ₜ* G}
  [PathConnectedSpace (TotalSpace H R)] [LocallyPathConnectedSpace (TotalSpace H R)]
  [SemilocallySimplyConnectedSpace (TotalSpace H R)]
  [PathConnectedSpace (TotalSpace G P)] [LocallyPathConnectedSpace (TotalSpace G P)]
  [SemilocallySimplyConnectedSpace (TotalSpace G P)]

/-- **Proposition 8.3**: let `κ : R → P` be a reduction of the principal `G` bundle `P` to
the principal `H` bundle `R`, such that `ι_* : π₁(H) → π₁(G)` is an isomorphism, and let
`ρ_H : H̃ → H` and `ρ_G : G̃ → G` be simply connected covering groups. Then `R` has a spinor
structure if and only if `P` has a spinor structure. -/
theorem reduction_exists_spinorStructure_iff (hρH : IsCoveringMap ρH) (hρG : IsCoveringMap ρG)
    (κ : PrincipalReduction ι R P) (hι : Function.Bijective (homStar ι))
    (r₀ : TotalSpace H R) :
    Nonempty (ConnectedSpinorStructure ρH R) ↔ Nonempty (ConnectedSpinorStructure ρG P) := by
  rw [exists_spinorStructure_iff hρH r₀, exists_spinorStructure_iff hρG (κ.toTotalMap r₀),
    reduction_fibreInclusion_injective_iff κ hι r₀]
  exact and_congr_right fun _ ↦ nonempty_subtype.symm.trans <|
    (reductionSplittingSubgroupsEquiv κ hι r₀).nonempty_congr.trans nonempty_subtype

/-! ### Proposition 8.4: the correspondence of spinor structures -/

/-- **Proposition 8.4**, first part: under the hypotheses of Proposition 8.3, there is a one
to one correspondence between the spinor structures for `R` and for `P`, up to equivalence.
By the Classification Theorem both sides correspond to complements of the image of `i_*`, and
these are matched by `K ↦ κ_*(K)`. The injectivity of `i_{R*}` holds whenever a spinor
structure exists (Proposition 7.7). -/
def reductionSpinorStructuresEquiv (hρH : IsCoveringMap ρH) (hρG : IsCoveringMap ρG)
    (κ : PrincipalReduction ι R P) (hι : Function.Bijective (homStar ι))
    (r₀ : TotalSpace H R) (hiR : Function.Injective (fibreInclusionStar r₀)) :
    SpinorStructureClasses ρH R ≃ SpinorStructureClasses ρG P :=
  ((spinorStructuresEquivSplittingSubgroups hρH r₀ hiR).trans
    (reductionSplittingSubgroupsEquiv κ hι r₀)).trans
    (spinorStructuresEquivSplittingSubgroups hρG (κ.toTotalMap r₀)
      ((reduction_fibreInclusion_injective_iff κ hι r₀).mp hiR)).symm

end Transfer

section Lift

variable {Htilde Gtilde : Type u}
  [Group Htilde] [TopologicalSpace Htilde] [IsTopologicalGroup Htilde]
  [SimplyConnectedSpace Htilde] [LocallyPathConnectedSpace Htilde]
  [Group Gtilde] [TopologicalSpace Gtilde] [IsTopologicalGroup Gtilde]
  {ρH : Htilde →ₜ* H} {ρG : Gtilde →ₜ* G}

/-- The lift `ι̃ : H̃ → G̃` of a homomorphism `ι : H → G` to the covering groups, with
`ρ_G ∘ ι̃ = ι ∘ ρ_H`. It exists because `H̃` is simply connected, and it is a homomorphism
because `h ↦ ι̃(a h)` and `h ↦ ι̃(a) ι̃(h)` are lifts of the same map which agree at `1`. -/
def liftCoveringHom (hρG : IsCoveringMap ρG) (ι : H →ₜ* G) :
    {ιt : Htilde →ₜ* Gtilde // ∀ h, ρG (ιt h) = ι (ρH h)} := by
  have hex := hρG.existsUnique_continuousMap_lifts
    (ι.toContinuousMap.comp ρH.toContinuousMap) 1 1 (by simp)
  let f : C(Htilde, Gtilde) := hex.choose
  have hf1 : f 1 = 1 := hex.choose_spec.left.left
  have hf_proj : ∀ h, ρG (f h) = ι (ρH h) := fun h ↦ congrFun hex.choose_spec.left.right h
  have hmul : ∀ a b : Htilde, f (a * b) = f a * f b := by
    intro a
    have hcomp : (ρG ∘ fun b ↦ f (a * b)) = (ρG ∘ fun b ↦ f a * f b) := by
      funext b
      simp only [Function.comp_apply, hf_proj, map_mul]
    exact congrFun (hρG.eq_of_comp_eq (f.continuous.comp (continuous_const.mul continuous_id))
      (continuous_const.mul f.continuous) hcomp 1 (by simp [hf1]))
  exact ⟨{ toFun := f, map_one' := hf1, map_mul' := hmul, continuous_toFun := f.continuous },
    hf_proj⟩

omit [IsTopologicalGroup H] [IsTopologicalGroup Htilde] [SimplyConnectedSpace Htilde]
  [LocallyPathConnectedSpace Htilde] in
/-- The map `κ ∘ u_S : S → P` lifts through the covering `u_Q : Q → P`, as soon as `κ_*`
sends the subgroup `u_{S*}(π₁(S))` of `π₁(R)` into `u_{Q*}(π₁(Q))`. -/
private theorem exists_lift_toTotalMap_comp_uTotal (hρG : IsCoveringMap ρG)
    (κ : PrincipalReduction ι R P) (S : ConnectedSpinorStructure ρH R)
    (Q : ConnectedSpinorStructure ρG P) {r₀ : TotalSpace H R}
    {s₀ : TotalSpace Htilde S.Q} {q₀ : TotalSpace Gtilde Q.Q}
    (hs₀ : S.uTotal s₀ = r₀) (hq₀ : Q.uTotal q₀ = κ.toTotalMap r₀)
    (hmatch : (S.uStar hs₀).range.map (FundamentalGroup.mapOfEq κ.toTotalMap rfl) ≤
      (Q.uStar hq₀).range) :
    ∃ F : C(TotalSpace Htilde S.Q, TotalSpace Gtilde Q.Q),
      ∀ s, Q.uTotal (F s) = κ.toTotalMap (S.uTotal s) := by
  subst hs₀
  let f : C(TotalSpace Htilde S.Q, TotalSpace G P) :=
    κ.toTotalMap.comp ⟨S.uTotal, S.continuous_uTotal⟩
  have hq₀' : Q.uTotal q₀ = f s₀ := hq₀
  have hle : (FundamentalGroup.map f s₀).range ≤ (Q.uStar hq₀').range := by
    rintro _ ⟨α, rfl⟩
    obtain ⟨β, hβ⟩ := hmatch ⟨_, ⟨α, rfl⟩, rfl⟩
    exact ⟨β, hβ.trans <| (FundamentalGroup.mapOfEq_comp _ _ _ _ α).trans
      (DFunLike.congr_fun (FundamentalGroup.mapOfEq_rfl f) α)⟩
  obtain ⟨F, ⟨-, hF⟩, -⟩ :=
    (Q.isCoveringMap_uTotal hρG).existsUnique_continuousMap_lifts_of_range_le hq₀' hle
  exact ⟨F, fun s ↦ congrFun hF s⟩

omit [IsTopologicalGroup H] [LocallyPathConnectedSpace Htilde] in
/-- A lift `F : S → Q` of `κ ∘ u_S` through `u_Q` satisfies `F(s · h) = F(s) · ι̃(h)` for any
`ι̃ : H̃ → G̃` covering `ι`: as functions of `h`, both sides are lifts through `u_Q` of the same
map `H̃ → P`, and they agree at `h = 1`. -/
private theorem lift_smul (hρG : IsCoveringMap ρG) (κ : PrincipalReduction ι R P)
    (S : ConnectedSpinorStructure ρH R) (Q : ConnectedSpinorStructure ρG P)
    {ιt : Htilde →ₜ* Gtilde} (hιt : ∀ h, ρG (ιt h) = ι (ρH h))
    {F : C(TotalSpace Htilde S.Q, TotalSpace Gtilde Q.Q)}
    (hF : ∀ s, Q.uTotal (F s) = κ.toTotalMap (S.uTotal s))
    (s : TotalSpace Htilde S.Q) (h : Htilde) : F (op h • s) = op (ιt h) • F s := by
  have hcomp : (Q.uTotal ∘ fun h : Htilde ↦ F (op h • s)) =
      (Q.uTotal ∘ fun h : Htilde ↦ op (ιt h) • F s) := by
    funext h
    simp only [Function.comp_apply, hF, Q.uTotal_smul, S.uTotal_smul, κ.toTotalMap_smul, hιt]
  have hcontL : Continuous fun h : Htilde ↦ F (op h • s) :=
    F.continuous.comp (Continuous.totalSpaceMk_smul (f := fun _ : Htilde ↦ s.proj)
      continuous_const continuous_id)
  have hcontR : Continuous fun h : Htilde ↦ op (ιt h) • F s :=
    Continuous.totalSpaceMk_smul (f := fun _ : Htilde ↦ (F s).proj)
      continuous_const ιt.continuous
  exact congrFun
    ((Q.isCoveringMap_uTotal hρG).eq_of_comp_eq hcontL hcontR hcomp 1 (by simp)) h

/-- **Proposition 8.4**, second part: if `S` is a spinor structure for `R` and `Q` is the
corresponding spinor structure for `P`, then `S` is a reduction of `Q`. Here `Q` corresponds
to `S` when `κ_*` sends the subgroup `u_{S*}(π₁(S))` of `π₁(R)` into the subgroup
`u_{Q*}(π₁(Q))` of `π₁(P)`. The reduction `κ̃ : S → Q` is along the lift `ι̃ : H̃ → G̃` of `ι`,
and satisfies `u_Q ∘ κ̃ = κ ∘ u_S`. -/
def reductionSpinorStructureLift (hρG : IsCoveringMap ρG) (κ : PrincipalReduction ι R P)
    (S : ConnectedSpinorStructure ρH R) (Q : ConnectedSpinorStructure ρG P)
    {r₀ : TotalSpace H R} {s₀ : TotalSpace Htilde S.Q}
    {q₀ : TotalSpace Gtilde Q.Q} (hs₀ : S.uTotal s₀ = r₀) (hq₀ : Q.uTotal q₀ = κ.toTotalMap r₀)
    (hmatch : (S.uStar hs₀).range.map (FundamentalGroup.mapOfEq κ.toTotalMap rfl) ≤
      (Q.uStar hq₀).range) :
    {κt : PrincipalReduction (liftCoveringHom hρG ι (ρH := ρH)).val S.Q Q.Q //
      ∀ s, Q.uTotal (κt.toTotalMap s) = κ.toTotalMap (S.uTotal s)} :=
  have hex := exists_lift_toTotalMap_comp_uTotal hρG κ S Q hs₀ hq₀ hmatch
  have hproj : ∀ s, (hex.choose s).proj = s.proj := fun s ↦
    congrArg TotalSpace.proj (hex.choose_spec s)
  ⟨.ofTotalMap hex.choose hproj
      (lift_smul hρG κ S Q (liftCoveringHom hρG ι).property hex.choose_spec),
    fun s ↦ (congrArg Q.uTotal (PrincipalReduction.toTotalMap_ofTotalMap _ _ _ s)).trans
      (hex.choose_spec s)⟩

end Lift

end ReductionInvariance

end Papers.arxiv_math_ph_0106007
