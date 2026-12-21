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

public import Papers.arxiv_math_ph_0106007.SpinorStructures
public import Papers.arxiv_math_ph_0106007.SubgroupQuotientAction

import Mathlib.Topology.Homotopy.Lifting
import TauCeti.Topology.Covering.Homeomorph
import TauCeti.Topology.Covering.Prod

/-!
# Sufficient conditions for a spinor structure (Proposition 7.9 and Lemma 7.10)

This module formalizes the construction of Subsection 7.2 ("Sufficient conditions") of
`arXiv:math-ph/0106007v2`. Let `ρ : G̃ → G` be the universal covering group of `G`, let `P → M`
be a principal `G`-bundle with basepoint `p₀`, and let `i_* = fibreInclusionStar p₀` be the map
`π₁(G, 1) → π₁(P, p₀)` induced by the inclusion of the fibre. Suppose that `i_*` is injective and
that `K ≤ π₁(P, p₀)` satisfies `IsSplittingSubgroup (i_* π₁(G)) K`.

* **Proposition 7.9**: the covering space `u : Q = P̃ / K → P` (`SubgroupQuotient p₀ K`) is a
  principal `G̃`-bundle over `M` with projection `π_P ∘ u`. The action of `G̃` is `coverAct`
  from `SubgroupQuotientAction`; here we build local trivializations (`SplittingChart`) from
  local sections of `P` lifted to `Q`.
* **Lemma 7.10** (`SpinorStructure.ofSplittingSubgroup`): the map `u` is `ρ`-equivariant, so
  `Q` is a spinor structure on `P`. Its total space is homeomorphic to `P̃ / K`
  (`ofSplittingSubgroupTotalSpaceHomeomorph`), so it is path connected and locally path
  connected, and `S.uStar` has image exactly `K` (`ofSplittingSubgroup_range`).
-/

public section

noncomputable section

open Bundle MulOpposite Set Topology
open TauCeti TauCeti.PrincipalBundle TauCeti.UniversalCover
open scoped unitInterval

namespace Papers.arxiv_math_ph_0106007

/-! ### The fibres of `Q = P̃ / K` over `M` -/

section Fibres

variable {M G : Type*} {P : M → Type*} [TopologicalSpace (TotalSpace G P)]

/-- The fibre over `m` of `π_P ∘ u : Q → M`, where `u : Q = P̃ / K → P` is the covering of `P`
with `u_*(π₁(Q)) = K`. -/
private abbrev SplittingFiber (p₀ : TotalSpace G P)
    (K : Subgroup π₁(TotalSpace G P, p₀)) (m : M) : Type _ :=
  {q : SubgroupQuotient p₀ K // (subgroupQuotientProj p₀ K q).proj = m}

/-- The bijection between the total space of the fibres `SplittingFiber p₀ K` and `Q = P̃ / K`. -/
private def splittingTotalSpaceEquiv (Gtilde : Type*) (p₀ : TotalSpace G P)
    (K : Subgroup π₁(TotalSpace G P, p₀)) :
    TotalSpace Gtilde (SplittingFiber p₀ K) ≃ SubgroupQuotient p₀ K where
  toFun x := x.snd.val
  invFun q := ⟨(subgroupQuotientProj p₀ K q).proj, ⟨q, rfl⟩⟩
  left_inv := fun ⟨m, ⟨q, hq⟩⟩ ↦ by subst hq; rfl
  right_inv _ := rfl

/-- The topology on the total space of `SplittingFiber p₀ K`, transported from `Q = P̃ / K`. -/
@[instance_reducible]
private def splittingTotalSpaceTop (Gtilde : Type*) (p₀ : TotalSpace G P)
    (K : Subgroup π₁(TotalSpace G P, p₀)) :
    TopologicalSpace (TotalSpace Gtilde (SplittingFiber p₀ K)) :=
  TopologicalSpace.induced (splittingTotalSpaceEquiv Gtilde p₀ K) inferInstance

attribute [local instance] splittingTotalSpaceTop

/-- `splittingTotalSpaceEquiv` as a homeomorphism. -/
private def splittingTotalSpaceHomeomorph (Gtilde : Type*) (p₀ : TotalSpace G P)
    (K : Subgroup π₁(TotalSpace G P, p₀)) :
    TotalSpace Gtilde (SplittingFiber p₀ K) ≃ₜ SubgroupQuotient p₀ K where
  toEquiv := splittingTotalSpaceEquiv Gtilde p₀ K
  continuous_toFun := continuous_induced_dom
  continuous_invFun := continuous_induced_rng.mpr continuous_id

private lemma proj_val_mem {Gtilde : Type*} {p₀ : TotalSpace G P}
    {K : Subgroup π₁(TotalSpace G P, p₀)} {U : Set M}
    (x : TotalSpace Gtilde (SplittingFiber p₀ K)) (hx : x.proj ∈ U) :
    (subgroupQuotientProj p₀ K x.snd.val).proj ∈ U := by
  rw [x.snd.property]
  exact hx

/-- The covering projection `u : P̃ / K → P` is surjective when `P` is path connected. -/
private lemma subgroupQuotientProj_surjective [PathConnectedSpace (TotalSpace G P)]
    (p₀ : TotalSpace G P) (K : Subgroup π₁(TotalSpace G P, p₀)) :
    Function.Surjective (subgroupQuotientProj p₀ K) := fun p ↦ by
  have hmem : p ∈ Set.range (subgroupQuotientProj p₀ K) := by
    rw [range_subgroupQuotientProj]
    exact PathConnectedSpace.joined p₀ p
  exact hmem

end Fibres

attribute [local instance] splittingTotalSpaceTop

section Projection

variable {M G : Type*} [TopologicalSpace M] [TopologicalSpace G] {P : M → Type*}
  [TopologicalSpace (TotalSpace G P)] [∀ m, TopologicalSpace (P m)] [FiberBundle G P]

/-- A point of the fibre of `Q → M` over `m`, given that `u : Q → P` is surjective. -/
private def splittingFallback [One G] (p₀ : TotalSpace G P) (K : Subgroup π₁(TotalSpace G P, p₀))
    (hsurj : Function.Surjective (subgroupQuotientProj p₀ K)) (m : M) :
    SplittingFiber p₀ K m :=
  let p' : TotalSpace G P :=
    (FiberBundle.trivializationAt G P m).toOpenPartialHomeomorph.symm (m, 1)
  have hp' : p'.proj = m :=
    (FiberBundle.trivializationAt G P m).proj_symm_apply
      ((FiberBundle.trivializationAt G P m).mem_target.mpr
        (FiberBundle.mem_baseSet_trivializationAt G P m))
  ⟨(hsurj p').choose, by rw [(hsurj p').choose_spec, hp']⟩

/-- The preimage in `Q` of an open subset of `M` is open. -/
private lemma isOpen_splittingProj_preimage [LocallyPathConnectedSpace (TotalSpace G P)]
    [SemilocallySimplyConnectedSpace (TotalSpace G P)] (Gtilde : Type*) (p₀ : TotalSpace G P)
    (K : Subgroup π₁(TotalSpace G P, p₀)) {U : Set M} (hU : IsOpen U) :
    IsOpen (π Gtilde (SplittingFiber p₀ K) ⁻¹' U) := by
  have hcont : Continuous fun x : TotalSpace Gtilde (SplittingFiber p₀ K) ↦
      (subgroupQuotientProj p₀ K (splittingTotalSpaceHomeomorph Gtilde p₀ K x)).proj :=
    (FiberBundle.continuous_proj G P).comp
      ((isCoveringMap_subgroupQuotientProj p₀ K).continuous.comp
        (splittingTotalSpaceHomeomorph Gtilde p₀ K).continuous)
  have hpre : π Gtilde (SplittingFiber p₀ K) ⁻¹' U =
      (fun x : TotalSpace Gtilde (SplittingFiber p₀ K) ↦
        (subgroupQuotientProj p₀ K (splittingTotalSpaceHomeomorph Gtilde p₀ K x)).proj) ⁻¹' U := by
    ext x
    -- Unfold both preimages: the base point of `x` is `x.proj = (u x.snd.val).proj`.
    change x.proj ∈ U ↔ (subgroupQuotientProj p₀ K x.snd.val).proj ∈ U
    rw [x.snd.property]
  rw [hpre]
  exact hU.preimage hcont

/-- Around any point of `M` there are an open set `U`, a local section `σP` of `P` over `U`
and a continuous lift `σQ : U → Q` of `σP` through the covering `u : Q → P`. -/
private lemma exists_localSection_lift [One G] [LocallyPathConnectedSpace (TotalSpace G P)]
    [SemilocallySimplyConnectedSpace (TotalSpace G P)] (p₀ : TotalSpace G P)
    (K : Subgroup π₁(TotalSpace G P, p₀))
    (hsurj : Function.Surjective (subgroupQuotientProj p₀ K)) (m₀ : M) :
    ∃ (U : Set M) (σP : LocalSection G P U) (σQ : U → SubgroupQuotient p₀ K),
      IsOpen U ∧ m₀ ∈ U ∧ Continuous σQ ∧
        ∀ m : U, subgroupQuotientProj p₀ K (σQ m) = TotalSpace.mk' G m.val (σP.toFun m) := by
  let eP := FiberBundle.trivializationAt G P m₀
  -- A local section `s` of `u` through a point over `eP⁻¹(m₀, 1)`.
  obtain ⟨q₁, hq₁⟩ := hsurj (eP.toOpenPartialHomeomorph.symm (m₀, 1))
  obtain ⟨W, s, hW_mem, hW_open, hs_cont, hs_proj, -, -⟩ :=
    exists_localSection_of_isLocalHomeomorph
      (isCoveringMap_subgroupQuotientProj p₀ K).isLocalHomeomorph q₁
  -- The local section `m ↦ eP⁻¹(m, 1)` of `P`, restricted to where it lands in `W`.
  let τ : M → TotalSpace G P := fun m ↦ eP.toOpenPartialHomeomorph.symm (m, 1)
  have hτ_cont : ContinuousOn τ eP.baseSet :=
    eP.toOpenPartialHomeomorph.continuousOn_symm.comp
      (continuousOn_id.prodMk continuousOn_const) (fun m hm ↦ eP.mem_target.mpr hm)
  let U : Set M := eP.baseSet ∩ τ ⁻¹' W
  have hτ_proj : ∀ m : U, (τ m.val).proj = m.val := fun m ↦
    eP.proj_symm_apply (x := (m.val, 1)) (eP.mem_target.mpr m.property.left)
  have hτU_cont : Continuous fun m : U ↦ τ m.val :=
    hτ_cont.comp_continuous continuous_subtype_val (fun m ↦ m.property.left)
  let σP : LocalSection G P U :=
    { toFun := fun m ↦ cast (congrArg P (hτ_proj m)) (τ m.val).snd
      continuous_toFun := by
        have heq : (fun m : U ↦ TotalSpace.mk' G m.val
            (cast (congrArg P (hτ_proj m)) (τ m.val).snd)) = fun m : U ↦ τ m.val :=
          funext fun m ↦ TotalSpace.ext (hτ_proj m).symm (cast_heq _ _)
        rw [heq]
        exact hτU_cont }
  refine ⟨U, σP, fun m ↦ s ⟨τ m.val, m.property.right⟩,
    hτ_cont.isOpen_inter_preimage eP.open_baseSet hW_open,
    ⟨FiberBundle.mem_baseSet_trivializationAt G P m₀,
      (hq₁ ▸ hW_mem : eP.toOpenPartialHomeomorph.symm (m₀, 1) ∈ W)⟩,
    hs_cont.comp (Continuous.subtype_mk hτU_cont fun m ↦ m.property.right), fun m ↦ ?_⟩
  rw [hs_proj]
  exact (TotalSpace.ext (hτ_proj m).symm (cast_heq _ _)).symm

end Projection

/-! ### Charts of `Q` over `M`

A chart is a homeomorphism `(m, g̃) ↦ σQ(m) · g̃` from `U × G̃` onto the part of `Q` over an open
set `U ⊆ M`. Each chart gives a `G̃`-equivariant local trivialization of `Q → M`. -/

section Chart

variable {M G Gtilde : Type*} [TopologicalSpace M]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group Gtilde] [TopologicalSpace Gtilde] [SimplyConnectedSpace Gtilde] {ρ : Gtilde →ₜ* G}
  {P : M → Type*} [TopologicalSpace (TotalSpace G P)] [∀ m, TopologicalSpace (P m)]
  [FiberBundle G P] [∀ m, MulAction Gᵐᵒᵖ (P m)] [PrincipalBundle G P]

/-- The action of `G̃` on `Q` preserves the fibres of `π_P ∘ u : Q → M`. -/
private lemma proj_coverAct (ρ : Gtilde →ₜ* G) {p₀ : TotalSpace G P}
    {K : Subgroup π₁(TotalSpace G P, p₀)} (g : Gtilde) (q : SubgroupQuotient p₀ K) :
    (subgroupQuotientProj p₀ K (coverAct ρ p₀ K g q)).proj =
      (subgroupQuotientProj p₀ K q).proj := by
  rw [subgroupQuotientProj_coverAct]
  rfl

/-- The right action of `G̃` on the fibres of `Q → M`, restricting `coverAct`. -/
@[instance_reducible]
private def splittingMulAction [IsTopologicalGroup Gtilde] (ρ : Gtilde →ₜ* G)
    (p₀ : TotalSpace G P)
    (K : Subgroup π₁(TotalSpace G P, p₀)) (m : M) :
    MulAction Gtildeᵐᵒᵖ (SplittingFiber p₀ K m) where
  smul g q := ⟨coverAct ρ p₀ K g.unop q.val, (proj_coverAct ρ g.unop q.val).trans q.property⟩
  one_smul q := Subtype.ext (coverAct_one ρ p₀ K q.val)
  mul_smul g₁ g₂ q := Subtype.ext (coverAct_mul ρ p₀ K g₂.unop g₁.unop q.val)

/-- A chart of `Q = P̃ / K` over an open set `base ⊆ M`: a map `σQ : base → Q` over `base`
together with a homeomorphism `e` from `base × G̃` onto the part of `Q` over `base`, given by
`(m, g̃) ↦ σQ(m) · g̃`. -/
private structure SplittingChart (ρ : Gtilde →ₜ* G) (p₀ : TotalSpace G P)
    (K : Subgroup π₁(TotalSpace G P, p₀)) where
  /-- The open subset of `M` over which the chart is defined. -/
  base : Set M
  isOpen_base : IsOpen base
  /-- The map `base → Q` whose `G̃`-translates sweep out the part of `Q` over `base`. -/
  σQ : base → SubgroupQuotient p₀ K
  proj_σQ : ∀ m : base, (subgroupQuotientProj p₀ K (σQ m)).proj = m
  /-- The homeomorphism `(m, g̃) ↦ σQ(m) · g̃`. -/
  e : base × Gtilde ≃ₜ {q : SubgroupQuotient p₀ K // (subgroupQuotientProj p₀ K q).proj ∈ base}
  e_apply : ∀ m g, (e (m, g)).val = coverAct ρ p₀ K g (σQ m)

namespace SplittingChart

variable {p₀ : TotalSpace G P} {K : Subgroup π₁(TotalSpace G P, p₀)}

/-- The chart coordinates `(m, g̃)` of a point `q = σQ(m) · g̃` of `Q` over `c.base`. -/
private def coord (c : SplittingChart ρ p₀ K) (q : SubgroupQuotient p₀ K)
    (hq : (subgroupQuotientProj p₀ K q).proj ∈ c.base) : c.base × Gtilde :=
  c.e.symm ⟨q, hq⟩

private lemma coverAct_coord (c : SplittingChart ρ p₀ K) (q : SubgroupQuotient p₀ K)
    (hq : (subgroupQuotientProj p₀ K q).proj ∈ c.base) :
    coverAct ρ p₀ K (c.coord q hq).snd (c.σQ (c.coord q hq).fst) = q :=
  (c.e_apply _ _).symm.trans (congrArg Subtype.val (c.e.apply_symm_apply ⟨q, hq⟩))

private lemma coord_fst (c : SplittingChart ρ p₀ K) (q : SubgroupQuotient p₀ K)
    (hq : (subgroupQuotientProj p₀ K q).proj ∈ c.base) :
    ((c.coord q hq).fst : M) = (subgroupQuotientProj p₀ K q).proj :=
  ((c.proj_σQ _).symm.trans (proj_coverAct ρ _ _).symm).trans
    (congrArg (fun q ↦ (subgroupQuotientProj p₀ K q).proj) (c.coverAct_coord q hq))

/-- The `G̃`-coordinate of a chart is equivariant. -/
private lemma coord_coverAct [IsTopologicalGroup Gtilde] (c : SplittingChart ρ p₀ K)
    (q : SubgroupQuotient p₀ K)
    (hq : (subgroupQuotientProj p₀ K q).proj ∈ c.base) (g : Gtilde)
    (hq' : (subgroupQuotientProj p₀ K (coverAct ρ p₀ K g q)).proj ∈ c.base) :
    c.coord (coverAct ρ p₀ K g q) hq' = ((c.coord q hq).fst, (c.coord q hq).snd * g) := by
  refine (Homeomorph.symm_apply_eq c.e).mpr (Subtype.ext ?_)
  rw [c.e_apply, coverAct_mul, c.coverAct_coord]

open Classical in
/-- The trivialization map of a chart: `x ↦ (m, g̃)` for `x = σQ(m) · g̃` over `c.base`. -/
private def toFun (c : SplittingChart ρ p₀ K)
    (x : TotalSpace Gtilde (SplittingFiber p₀ K)) : M × Gtilde :=
  if hx : x.proj ∈ c.base then
    ((c.coord x.snd.val (proj_val_mem x hx)).fst.val,
      (c.coord x.snd.val (proj_val_mem x hx)).snd)
  else (x.proj, 1)

open Classical in
/-- The inverse trivialization map of a chart: `(m, g̃) ↦ σQ(m) · g̃` for `m ∈ c.base`. -/
private def invFun (c : SplittingChart ρ p₀ K)
    (hsurj : Function.Surjective (subgroupQuotientProj p₀ K)) (mg : M × Gtilde) :
    TotalSpace Gtilde (SplittingFiber p₀ K) :=
  if hm : mg.fst ∈ c.base then
    (splittingTotalSpaceEquiv Gtilde p₀ K).symm (c.e (⟨mg.fst, hm⟩, mg.snd)).val
  else ⟨mg.fst, splittingFallback p₀ K hsurj mg.fst⟩

private lemma toFun_of_mem (c : SplittingChart ρ p₀ K)
    {x : TotalSpace Gtilde (SplittingFiber p₀ K)} (hx : x.proj ∈ c.base) :
    c.toFun x = ((c.coord x.snd.val (proj_val_mem x hx)).fst.val,
      (c.coord x.snd.val (proj_val_mem x hx)).snd) :=
  dite_eq_left hx

private lemma invFun_of_mem (c : SplittingChart ρ p₀ K)
    (hsurj : Function.Surjective (subgroupQuotientProj p₀ K)) {m : M}
    (hm : m ∈ c.base) (g : Gtilde) :
    c.invFun hsurj (m, g) =
      (splittingTotalSpaceEquiv Gtilde p₀ K).symm (c.e (⟨m, hm⟩, g)).val :=
  dite_eq_left hm

private lemma toFun_fst (c : SplittingChart ρ p₀ K)
    {x : TotalSpace Gtilde (SplittingFiber p₀ K)} (hx : x.proj ∈ c.base) :
    (c.toFun x).fst = x.proj := by
  rw [c.toFun_of_mem hx]
  exact (c.coord_fst _ _).trans x.snd.property

private lemma invFun_proj (c : SplittingChart ρ p₀ K)
    (hsurj : Function.Surjective (subgroupQuotientProj p₀ K)) {m : M}
    (hm : m ∈ c.base) (g : Gtilde) : (c.invFun hsurj (m, g)).proj = m := by
  rw [c.invFun_of_mem hsurj hm]
  -- The base point of `(splittingTotalSpaceEquiv Gtilde p₀ K).symm q` is `(u q).proj`.
  change (subgroupQuotientProj p₀ K (c.e (⟨m, hm⟩, g)).val).proj = m
  rw [c.e_apply, proj_coverAct, c.proj_σQ]

private lemma invFun_toFun (c : SplittingChart ρ p₀ K)
    (hsurj : Function.Surjective (subgroupQuotientProj p₀ K))
    {x : TotalSpace Gtilde (SplittingFiber p₀ K)} (hx : x.proj ∈ c.base) :
    c.invFun hsurj (c.toFun x) = x := by
  rw [c.toFun_of_mem hx]
  refine (c.invFun_of_mem hsurj (c.coord x.snd.val (proj_val_mem x hx)).fst.property _).trans ?_
  refine (congrArg (splittingTotalSpaceEquiv Gtilde p₀ K).symm (congrArg Subtype.val
    (c.e.apply_symm_apply ⟨x.snd.val, proj_val_mem x hx⟩))).trans ?_
  exact (splittingTotalSpaceEquiv Gtilde p₀ K).symm_apply_apply x

private lemma toFun_invFun (c : SplittingChart ρ p₀ K)
    (hsurj : Function.Surjective (subgroupQuotientProj p₀ K)) {m : M}
    (hm : m ∈ c.base) (g : Gtilde) : c.toFun (c.invFun hsurj (m, g)) = (m, g) := by
  have hmem : (c.invFun hsurj (m, g)).proj ∈ c.base := (c.invFun_proj hsurj hm g).symm ▸ hm
  have hval : (c.invFun hsurj (m, g)).snd.val = (c.e (⟨m, hm⟩, g)).val := by
    rw [c.invFun_of_mem hsurj hm]
    rfl
  have hcoord : c.coord (c.invFun hsurj (m, g)).snd.val (proj_val_mem _ hmem) = (⟨m, hm⟩, g) :=
    (Homeomorph.symm_apply_eq c.e).mpr (Subtype.ext hval)
  rw [c.toFun_of_mem hmem]
  exact congrArg (fun y : c.base × Gtilde ↦ ((y.fst : M), y.snd)) hcoord

private lemma continuousOn_toFun (c : SplittingChart ρ p₀ K) :
    ContinuousOn c.toFun (π Gtilde (SplittingFiber p₀ K) ⁻¹' c.base) := by
  rw [continuousOn_iff_continuous_domRestrict]
  let f : (π Gtilde (SplittingFiber p₀ K) ⁻¹' c.base) →
      {q : SubgroupQuotient p₀ K // (subgroupQuotientProj p₀ K q).proj ∈ c.base} :=
    fun x ↦ ⟨x.val.snd.val, proj_val_mem x.val x.property⟩
  have hf : Continuous f := Continuous.subtype_mk
    ((splittingTotalSpaceHomeomorph Gtilde p₀ K).continuous.comp continuous_subtype_val) _
  refine ((continuous_subtype_val.comp (continuous_fst.comp (c.e.symm.continuous.comp hf))).prodMk
    (continuous_snd.comp (c.e.symm.continuous.comp hf))).congr fun x ↦ ?_
  exact (c.toFun_of_mem x.property).symm

private lemma continuousOn_invFun (c : SplittingChart ρ p₀ K)
    (hsurj : Function.Surjective (subgroupQuotientProj p₀ K)) :
    ContinuousOn (c.invFun hsurj) (c.base ×ˢ Set.univ) := by
  rw [continuousOn_iff_continuous_domRestrict]
  let f : (c.base ×ˢ (Set.univ : Set Gtilde)) → c.base × Gtilde :=
    fun x ↦ (⟨x.val.fst, x.property.left⟩, x.val.snd)
  have hf : Continuous f :=
    (Continuous.subtype_mk (continuous_fst.comp continuous_subtype_val) _).prodMk
      (continuous_snd.comp continuous_subtype_val)
  refine ((splittingTotalSpaceHomeomorph Gtilde p₀ K).symm.continuous.comp
    (continuous_subtype_val.comp (c.e.continuous.comp hf))).congr fun x ↦ ?_
  exact (c.invFun_of_mem hsurj x.property.left x.val.snd).symm

variable [LocallyPathConnectedSpace (TotalSpace G P)]
  [SemilocallySimplyConnectedSpace (TotalSpace G P)]

/-- The local trivialization of `Q → M` over `c.base` defined by a chart. -/
private def trivialization (c : SplittingChart ρ p₀ K)
    (hsurj : Function.Surjective (subgroupQuotientProj p₀ K)) :
    Trivialization Gtilde (π Gtilde (SplittingFiber p₀ K)) where
  toFun := c.toFun
  invFun := c.invFun hsurj
  source := π Gtilde (SplittingFiber p₀ K) ⁻¹' c.base
  target := c.base ×ˢ Set.univ
  map_source' x hx := ⟨by rw [c.toFun_fst hx]; exact hx, Set.mem_univ _⟩
  map_target' := fun ⟨m, g⟩ hmg ↦ by
    rw [Set.mem_preimage, c.invFun_proj hsurj hmg.left g]
    exact hmg.left
  left_inv' _ hx := c.invFun_toFun hsurj hx
  right_inv' := fun ⟨m, g⟩ hmg ↦ c.toFun_invFun hsurj hmg.left g
  open_source := isOpen_splittingProj_preimage Gtilde p₀ K c.isOpen_base
  open_target := c.isOpen_base.prod isOpen_univ
  continuousOn_toFun := c.continuousOn_toFun
  continuousOn_invFun := c.continuousOn_invFun hsurj
  baseSet := c.base
  open_baseSet := c.isOpen_base
  source_eq := rfl
  target_eq := rfl
  proj_toFun _ hx := c.toFun_fst hx

/-- The local trivialization defined by a chart is `G̃`-equivariant. -/
private lemma isEquivariant_trivialization [IsTopologicalGroup Gtilde]
    (c : SplittingChart ρ p₀ K) (hsurj : Function.Surjective (subgroupQuotientProj p₀ K)) :
    letI := splittingMulAction ρ p₀ K
    (c.trivialization hsurj).IsEquivariant := by
  let _ := splittingMulAction ρ p₀ K
  refine ⟨fun b hb p g ↦ ?_⟩
  -- Unfold the second component of the trivialization.
  change (c.toFun ⟨b, op g • p⟩).snd = (c.toFun ⟨b, p⟩).snd * g
  rw [c.toFun_of_mem (x := ⟨b, op g • p⟩) hb, c.toFun_of_mem (x := ⟨b, p⟩) hb]
  exact congrArg Prod.snd (c.coord_coverAct p.val _ g _)

end SplittingChart

/-! ### Existence of charts -/

variable {p₀ : TotalSpace G P} {K : Subgroup π₁(TotalSpace G P, p₀)} {U : Set M}
  {σQ : U → SubgroupQuotient p₀ K}

/-- The map `(m, g̃) ↦ σQ(m) · g̃` from `U × G̃` to the part of `Q` over `U`, for a map
`σQ : U → Q` over `U`. -/
private def chartMap (ρ : Gtilde →ₜ* G) (σQ : U → SubgroupQuotient p₀ K)
    (hσQ : ∀ m : U, (subgroupQuotientProj p₀ K (σQ m)).proj = m) (mg : U × Gtilde) :
    {q : SubgroupQuotient p₀ K // (subgroupQuotientProj p₀ K q).proj ∈ U} :=
  ⟨coverAct ρ p₀ K mg.snd (σQ mg.fst), by
    rw [proj_coverAct, hσQ]
    exact mg.fst.property⟩

/-- `chartMap` is injective because the action of `G̃` on `Q` is free. -/
private lemma chartMap_injective [IsTopologicalGroup Gtilde] (hρ : IsCoveringMap ρ)
    (hi_inj : Function.Injective (fibreInclusionStar p₀))
    (hdisj : Disjoint K (fibreInclusionStar p₀).range)
    (hσQ : ∀ m : U, (subgroupQuotientProj p₀ K (σQ m)).proj = m) :
    Function.Injective (chartMap ρ σQ hσQ) := by
  rintro ⟨m₁, g₁⟩ ⟨m₂, g₂⟩ h
  have hq : coverAct ρ p₀ K g₁ (σQ m₁) = coverAct ρ p₀ K g₂ (σQ m₂) := congrArg Subtype.val h
  have hm : m₁ = m₂ := Subtype.ext <|
    ((hσQ m₁).symm.trans (proj_coverAct ρ g₁ (σQ m₁)).symm).trans <|
      (congrArg (fun q ↦ (subgroupQuotientProj p₀ K q).proj) hq).trans <|
        (proj_coverAct ρ g₂ (σQ m₂)).trans (hσQ m₂)
  subst hm
  have h1 : coverAct ρ p₀ K (g₁ * g₂⁻¹) (σQ m₁) = σQ m₁ := by
    rw [coverAct_mul, hq, ← coverAct_mul, mul_inv_cancel, coverAct_one]
  exact Prod.ext rfl (mul_inv_eq_one.mp (coverAct_free hρ p₀ hi_inj hdisj (σQ m₁) h1))

/-- `chartMap` is surjective because `G̃` acts transitively on the fibres of `Q → M`. -/
private lemma chartMap_surjective [IsTopologicalGroup Gtilde] [PathConnectedSpace G]
    (hρ : IsCoveringMap ρ) (hsup : K ⊔ (fibreInclusionStar p₀).range = ⊤)
    (hσQ : ∀ m : U, (subgroupQuotientProj p₀ K (σQ m)).proj = m) :
    Function.Surjective (chartMap ρ σQ hσQ) := by
  rintro ⟨q, hq⟩
  obtain ⟨g, hg⟩ := coverAct_transitive hρ p₀ hsup (σQ ⟨_, hq⟩) q (hσQ _)
  exact ⟨(⟨_, hq⟩, g), Subtype.ext hg⟩

variable [LocallyPathConnectedSpace Gtilde] [LocallyPathConnectedSpace (TotalSpace G P)]
  [SemilocallySimplyConnectedSpace (TotalSpace G P)]

private lemma continuous_chartMap (hσQ : ∀ m : U, (subgroupQuotientProj p₀ K (σQ m)).proj = m)
    (hσ_cont : Continuous σQ) : Continuous (chartMap ρ σQ hσQ) :=
  Continuous.subtype_mk
    ((continuous_coverAct ρ p₀ K).comp ((hσ_cont.comp continuous_fst).prodMk continuous_snd)) _

/-- `chartMap` is an open map when `σQ` lifts a local section `σP` of `P`: composing with the
covering `u` gives `(m, g̃) ↦ σP(m) · ρ(g̃)`, a covering map. -/
private lemma isOpenMap_chartMap (hρ : IsCoveringMap ρ) (hU : IsOpen U)
    (σP : LocalSection G P U)
    (hσP : ∀ m : U, subgroupQuotientProj p₀ K (σQ m) = TotalSpace.mk' G m.val (σP.toFun m))
    (hσQ : ∀ m : U, (subgroupQuotientProj p₀ K (σQ m)).proj = m) (hσ_cont : Continuous σQ) :
    IsOpenMap (chartMap ρ σQ hσQ) := by
  let sU : Set (TotalSpace G P) := {p | p.proj ∈ U}
  let uU : subgroupQuotientProj p₀ K ⁻¹' sU → sU :=
    Set.restrictPreimage sU (subgroupQuotientProj p₀ K)
  have huU : IsCoveringMap uU :=
    ((isCoveringMap_subgroupQuotientProj p₀ K).isCoveringMapOn.mono
      (Set.subset_univ _)).isCoveringMap_restrictPreimage
  let φP := localSectionEquivTrivialization P hU σP
  have heq : uU ∘ chartMap ρ σQ hσQ = φP.toHomeomorph ∘ Prod.map id ρ := by
    funext ⟨m, g⟩
    apply Subtype.ext
    simp only [Function.comp_apply, uU, chartMap, Prod.map_apply, id_eq,
      localSectionEquivTrivialization_apply, φP]
    -- Unfold the value of `Set.restrictPreimage`.
    change subgroupQuotientProj p₀ K (coverAct ρ p₀ K g (σQ m)) = ⟨m.val, op (ρ g) • σP.toFun m⟩
    rw [subgroupQuotientProj_coverAct, hσP]
    rfl
  have hcomp : IsCoveringMap (uU ∘ chartMap ρ σQ hσQ) := by
    rw [heq]
    exact (IsCoveringMap.id.prodMap hρ).homeomorph_comp φP.toHomeomorph
  exact (IsLocalHomeomorph.of_comp hcomp.isLocalHomeomorph huU.isLocalHomeomorph
    (continuous_chartMap hσQ hσ_cont)).isOpenMap

/-- **Proposition 7.9**, local triviality: every point of `M` lies in the base of a chart of
`Q`, when `K` is a splitting subgroup and `i_*` is injective. -/
private lemma exists_splittingChart [IsTopologicalGroup Gtilde] [PathConnectedSpace G]
    [PathConnectedSpace (TotalSpace G P)] (hρ : IsCoveringMap ρ) (p₀ : TotalSpace G P)
    (hi_inj : Function.Injective (fibreInclusionStar p₀)) (K : Subgroup π₁(TotalSpace G P, p₀))
    (hsplit : IsSplittingSubgroup (fibreInclusionStar p₀).range K) (m₀ : M) :
    ∃ c : SplittingChart ρ p₀ K, m₀ ∈ c.base := by
  obtain ⟨U, σP, σQ, hU, hm₀, hσ_cont, hσP⟩ :=
    exists_localSection_lift p₀ K (subgroupQuotientProj_surjective p₀ K) m₀
  have hσQ : ∀ m : U, (subgroupQuotientProj p₀ K (σQ m)).proj = m := fun m ↦ by rw [hσP]
  exact ⟨{
    base := U
    isOpen_base := hU
    σQ := σQ
    proj_σQ := hσQ
    e := (Equiv.ofBijective (chartMap ρ σQ hσQ) ⟨chartMap_injective hρ hi_inj hsplit.left hσQ,
      chartMap_surjective hρ hsplit.right hσQ⟩).toHomeomorphOfContinuousOpen
        (continuous_chartMap hσQ hσ_cont) (isOpenMap_chartMap hρ hU σP hσP hσQ hσ_cont)
    e_apply := fun _ _ ↦ rfl }, hm₀⟩

end Chart

/-! ### The principal `G̃`-bundle `Q → M` and the spinor structure -/

section Sufficiency

variable {M G Gtilde : Type*} [TopologicalSpace M]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [PathConnectedSpace G]
  [Group Gtilde] [TopologicalSpace Gtilde] [IsTopologicalGroup Gtilde]
  [SimplyConnectedSpace Gtilde] [LocallyPathConnectedSpace Gtilde]
  {ρ : Gtilde →ₜ* G}
  {P : M → Type*} [TopologicalSpace (TotalSpace G P)] [∀ m, TopologicalSpace (P m)]
  [FiberBundle G P] [∀ m, MulAction Gᵐᵒᵖ (P m)] [PrincipalBundle G P]
  [PathConnectedSpace (TotalSpace G P)] [LocallyPathConnectedSpace (TotalSpace G P)]
  [SemilocallySimplyConnectedSpace (TotalSpace G P)]

/-- A chosen chart of `Q` around `m₀ : M`. -/
private def splittingChartAt (hρ : IsCoveringMap ρ) (p₀ : TotalSpace G P)
    (hi_inj : Function.Injective (fibreInclusionStar p₀)) (K : Subgroup π₁(TotalSpace G P, p₀))
    (hsplit : IsSplittingSubgroup (fibreInclusionStar p₀).range K) (m₀ : M) :
    SplittingChart ρ p₀ K :=
  (exists_splittingChart hρ p₀ hi_inj K hsplit m₀).choose

/-- The chosen equivariant trivialization of `Q → M` around `m₀ : M`. -/
private def splittingTrivAt (hρ : IsCoveringMap ρ) (p₀ : TotalSpace G P)
    (hi_inj : Function.Injective (fibreInclusionStar p₀)) (K : Subgroup π₁(TotalSpace G P, p₀))
    (hsplit : IsSplittingSubgroup (fibreInclusionStar p₀).range K) (m₀ : M) :
    Trivialization Gtilde (π Gtilde (SplittingFiber p₀ K)) :=
  (splittingChartAt hρ p₀ hi_inj K hsplit m₀).trivialization
    (subgroupQuotientProj_surjective p₀ K)

/-- **Proposition 7.9**: the fibre bundle structure of `Q → M`. -/
@[instance_reducible]
private def splittingFiberBundle (hρ : IsCoveringMap ρ) (p₀ : TotalSpace G P)
    (hi_inj : Function.Injective (fibreInclusionStar p₀)) (K : Subgroup π₁(TotalSpace G P, p₀))
    (hsplit : IsSplittingSubgroup (fibreInclusionStar p₀).range K) :
    @FiberBundle M Gtilde _ _ (SplittingFiber p₀ K)
      (splittingTotalSpaceTop Gtilde p₀ K) (fun _ ↦ instTopologicalSpaceSubtype) where
  totalSpaceMk_isInducing' b :=
    ⟨by
      -- Unfold the subspace topology and the induced total space topology.
      change instTopologicalSpaceSubtype =
        TopologicalSpace.induced (TotalSpace.mk' Gtilde b)
          (TopologicalSpace.induced (splittingTotalSpaceEquiv Gtilde p₀ K) inferInstance)
      rw [induced_compose]
      rfl⟩
  trivializationAtlas' := Set.range (splittingTrivAt hρ p₀ hi_inj K hsplit)
  trivializationAt' := splittingTrivAt hρ p₀ hi_inj K hsplit
  mem_baseSet_trivializationAt' m₀ := (exists_splittingChart hρ p₀ hi_inj K hsplit m₀).choose_spec
  trivialization_mem_atlas' := Set.mem_range_self

/-- **Proposition 7.9**: `Q → M` is a principal `G̃`-bundle. -/
private theorem splittingPrincipalBundle (hρ : IsCoveringMap ρ) (p₀ : TotalSpace G P)
    (hi_inj : Function.Injective (fibreInclusionStar p₀)) (K : Subgroup π₁(TotalSpace G P, p₀))
    (hsplit : IsSplittingSubgroup (fibreInclusionStar p₀).range K) :
    @PrincipalBundle Gtilde M _ _ _ (SplittingFiber p₀ K)
      (splittingTotalSpaceTop Gtilde p₀ K) (fun _ ↦ instTopologicalSpaceSubtype)
      (splittingFiberBundle hρ p₀ hi_inj K hsplit) (splittingMulAction ρ p₀ K) :=
  letI : FiberBundle Gtilde (SplittingFiber p₀ K) := splittingFiberBundle hρ p₀ hi_inj K hsplit
  letI : ∀ m, MulAction Gtildeᵐᵒᵖ (SplittingFiber p₀ K m) := splittingMulAction ρ p₀ K
  { isEquivariant_trivialization' := fun e he ↦ by
      rcases he.out with ⟨m₀, rfl⟩
      exact (splittingChartAt hρ p₀ hi_inj K hsplit m₀).isEquivariant_trivialization _ }

/-- **Proposition 7.9 and Lemma 7.10**: if `i_* : π₁(G, 1) → π₁(P, p₀)` is injective and
`K ≤ π₁(P, p₀)` is a splitting subgroup for `i_*(π₁(G, 1))`, then the covering space
`u : Q = P̃ / K → P` is a principal `G̃`-bundle over `M` and `u` is `ρ`-equivariant, so `Q` is a
spinor structure on `P`. -/
def SpinorStructure.ofSplittingSubgroup (hρ : IsCoveringMap ρ) (p₀ : TotalSpace G P)
    (hi_inj : Function.Injective (fibreInclusionStar p₀)) (K : Subgroup π₁(TotalSpace G P, p₀))
    (hsplit : IsSplittingSubgroup (fibreInclusionStar p₀).range K) :
    SpinorStructure ρ P where
  Q := SplittingFiber p₀ K
  topTotal := splittingTotalSpaceTop Gtilde p₀ K
  topFiber := fun _ ↦ instTopologicalSpaceSubtype
  fiberBundle := splittingFiberBundle hρ p₀ hi_inj K hsplit
  mulAction := splittingMulAction ρ p₀ K
  principalBundle := splittingPrincipalBundle hρ p₀ hi_inj K hsplit
  u m q := cast (congrArg P q.property) (subgroupQuotientProj p₀ K q.val).snd
  continuous_u := by
    let _ : TopologicalSpace (TotalSpace Gtilde (SplittingFiber p₀ K)) :=
      splittingTotalSpaceTop Gtilde p₀ K
    have heq : (fun q : TotalSpace Gtilde (SplittingFiber p₀ K) ↦
        TotalSpace.mk' G q.proj
          (cast (congrArg P q.snd.property) (subgroupQuotientProj p₀ K q.snd.val).snd)) =
        subgroupQuotientProj p₀ K ∘ splittingTotalSpaceEquiv Gtilde p₀ K := by
      funext q
      exact TotalSpace.ext q.snd.property.symm (cast_heq _ _)
    rw [heq]
    exact (isCoveringMap_subgroupQuotientProj p₀ K).continuous.comp continuous_induced_dom
  equivariant m q g := by
    -- Both sides are the fibre component of `u(q · g̃) = u(q) · ρ(g̃)` in `P`.
    have hq' : (subgroupQuotientProj p₀ K (coverAct ρ p₀ K g q.val)).proj = m :=
      (proj_coverAct ρ g q.val).trans q.property
    have hL : TotalSpace.mk' G m
        (cast (congrArg P hq') (subgroupQuotientProj p₀ K (coverAct ρ p₀ K g q.val)).snd) =
        subgroupQuotientProj p₀ K (coverAct ρ p₀ K g q.val) :=
      TotalSpace.ext hq'.symm (cast_heq _ _)
    have hR : TotalSpace.mk' G m
        (cast (congrArg P q.property) (subgroupQuotientProj p₀ K q.val).snd) =
        subgroupQuotientProj p₀ K q.val :=
      TotalSpace.ext q.property.symm (cast_heq _ _)
    have htot : TotalSpace.mk' G m
        (cast (congrArg P hq') (subgroupQuotientProj p₀ K (coverAct ρ p₀ K g q.val)).snd) =
        TotalSpace.mk' G m
          (op (ρ g) • cast (congrArg P q.property) (subgroupQuotientProj p₀ K q.val).snd) :=
      (hL.trans (subgroupQuotientProj_coverAct ρ p₀ K g q.val)).trans
        (congrArg (op (ρ g) • ·) hR).symm
    exact eq_of_heq ((TotalSpace.mk.injEq _ _ _ _).mp htot).right

/-- The total space of `SpinorStructure.ofSplittingSubgroup` is homeomorphic to the covering
space `P̃ / K = SubgroupQuotient p₀ K` of `P`. -/
def ofSplittingSubgroupTotalSpaceHomeomorph (hρ : IsCoveringMap ρ) (p₀ : TotalSpace G P)
    (hi_inj : Function.Injective (fibreInclusionStar p₀)) (K : Subgroup π₁(TotalSpace G P, p₀))
    (hsplit : IsSplittingSubgroup (fibreInclusionStar p₀).range K) :
    TotalSpace Gtilde (SpinorStructure.ofSplittingSubgroup hρ p₀ hi_inj K hsplit).Q ≃ₜ
      SubgroupQuotient p₀ K :=
  splittingTotalSpaceHomeomorph Gtilde p₀ K

/-- The basepoint of `SpinorStructure.ofSplittingSubgroup` lying over `p₀`. -/
def ofSplittingSubgroupBasepoint (hρ : IsCoveringMap ρ) (p₀ : TotalSpace G P)
    (hi_inj : Function.Injective (fibreInclusionStar p₀)) (K : Subgroup π₁(TotalSpace G P, p₀))
    (hsplit : IsSplittingSubgroup (fibreInclusionStar p₀).range K) :
    TotalSpace Gtilde (SpinorStructure.ofSplittingSubgroup hρ p₀ hi_inj K hsplit).Q :=
  (ofSplittingSubgroupTotalSpaceHomeomorph hρ p₀ hi_inj K hsplit).symm
    (SubgroupQuotient.basepoint p₀ K)

/-- Under `ofSplittingSubgroupTotalSpaceHomeomorph`, the spinor map `u` of
`SpinorStructure.ofSplittingSubgroup` is the covering projection `P̃ / K → P`. -/
theorem ofSplittingSubgroup_uTotal_eq (hρ : IsCoveringMap ρ) (p₀ : TotalSpace G P)
    (hi_inj : Function.Injective (fibreInclusionStar p₀)) (K : Subgroup π₁(TotalSpace G P, p₀))
    (hsplit : IsSplittingSubgroup (fibreInclusionStar p₀).range K)
    (x : TotalSpace Gtilde (SpinorStructure.ofSplittingSubgroup hρ p₀ hi_inj K hsplit).Q) :
    (SpinorStructure.ofSplittingSubgroup hρ p₀ hi_inj K hsplit).uTotal x =
      subgroupQuotientProj p₀ K
        (ofSplittingSubgroupTotalSpaceHomeomorph hρ p₀ hi_inj K hsplit x) :=
  TotalSpace.ext x.snd.property.symm (cast_heq _ _)

/-- The spinor map `u` of `SpinorStructure.ofSplittingSubgroup` sends the basepoint to `p₀`. -/
theorem ofSplittingSubgroup_uTotal_basepoint (hρ : IsCoveringMap ρ) (p₀ : TotalSpace G P)
    (hi_inj : Function.Injective (fibreInclusionStar p₀)) (K : Subgroup π₁(TotalSpace G P, p₀))
    (hsplit : IsSplittingSubgroup (fibreInclusionStar p₀).range K) :
    (SpinorStructure.ofSplittingSubgroup hρ p₀ hi_inj K hsplit).uTotal
      (ofSplittingSubgroupBasepoint hρ p₀ hi_inj K hsplit) = p₀ := by
  rw [ofSplittingSubgroup_uTotal_eq, ofSplittingSubgroupBasepoint,
    Homeomorph.apply_symm_apply, SubgroupQuotient.basepoint_eq_mk, subgroupQuotientProj_mk]

/-- The total space of `SpinorStructure.ofSplittingSubgroup` is path connected. -/
theorem ofSplittingSubgroup_pathConnected (hρ : IsCoveringMap ρ) (p₀ : TotalSpace G P)
    (hi_inj : Function.Injective (fibreInclusionStar p₀)) (K : Subgroup π₁(TotalSpace G P, p₀))
    (hsplit : IsSplittingSubgroup (fibreInclusionStar p₀).range K) :
    PathConnectedSpace
      (TotalSpace Gtilde (SpinorStructure.ofSplittingSubgroup hρ p₀ hi_inj K hsplit).Q) := by
  let e := ofSplittingSubgroupTotalSpaceHomeomorph hρ p₀ hi_inj K hsplit
  have hsq_pc : PathConnectedSpace (SubgroupQuotient p₀ K) := by
    refine ⟨⟨SubgroupQuotient.basepoint p₀ K⟩, fun q₁ q₂ ↦ ?_⟩
    refine Quotient.inductionOn₂' q₁ q₂ fun e₁ e₂ ↦ ?_
    obtain ⟨γ⟩ := PathConnectedSpace.joined e₁ e₂
    exact ⟨(γ.map (isQuotientCoveringMap_subgroupQuotientMap p₀ K).isCoveringMap.continuous).cast
      (subgroupQuotientMap_apply p₀ K e₁).symm (subgroupQuotientMap_apply p₀ K e₂).symm⟩
  refine ⟨⟨e.symm (SubgroupQuotient.basepoint p₀ K)⟩, fun x y ↦ ?_⟩
  obtain ⟨γ⟩ := hsq_pc.joined (e x) (e y)
  exact ⟨(γ.map e.symm.continuous).cast (e.symm_apply_apply x).symm (e.symm_apply_apply y).symm⟩

/-- The total space of `SpinorStructure.ofSplittingSubgroup` is locally path connected. -/
theorem ofSplittingSubgroup_locallyPathConnected (hρ : IsCoveringMap ρ) (p₀ : TotalSpace G P)
    (hi_inj : Function.Injective (fibreInclusionStar p₀)) (K : Subgroup π₁(TotalSpace G P, p₀))
    (hsplit : IsSplittingSubgroup (fibreInclusionStar p₀).range K) :
    LocallyPathConnectedSpace
      (TotalSpace Gtilde (SpinorStructure.ofSplittingSubgroup hρ p₀ hi_inj K hsplit).Q) := by
  let S := SpinorStructure.ofSplittingSubgroup hρ p₀ hi_inj K hsplit
  exact (S.isCoveringMap_uTotal hρ).isLocalHomeomorph.locallyPathConnectedSpace

/-- **Lemma 7.10**: the spinor structure `S = SpinorStructure.ofSplittingSubgroup` recovers
the subgroup `K`: the image of `S.uStar : π₁(Q) → π₁(P, p₀)` is exactly `K`. -/
theorem ofSplittingSubgroup_range (hρ : IsCoveringMap ρ) (p₀ : TotalSpace G P)
    (hi_inj : Function.Injective (fibreInclusionStar p₀)) (K : Subgroup π₁(TotalSpace G P, p₀))
    (hsplit : IsSplittingSubgroup (fibreInclusionStar p₀).range K) :
    (FundamentalGroup.mapOfEq
      ⟨(SpinorStructure.ofSplittingSubgroup hρ p₀ hi_inj K hsplit).uTotal,
        (SpinorStructure.ofSplittingSubgroup hρ p₀ hi_inj K hsplit).continuous_uTotal⟩
      (ofSplittingSubgroup_uTotal_basepoint hρ p₀ hi_inj K hsplit)).range = K := by
  let S := SpinorStructure.ofSplittingSubgroup hρ p₀ hi_inj K hsplit
  let e := ofSplittingSubgroupTotalSpaceHomeomorph hρ p₀ hi_inj K hsplit
  let eC : C(TotalSpace Gtilde S.Q, SubgroupQuotient p₀ K) := ⟨e, e.continuous⟩
  let eSymmC : C(SubgroupQuotient p₀ K, TotalSpace Gtilde S.Q) := ⟨e.symm, e.symm.continuous⟩
  let uSC : C(TotalSpace Gtilde S.Q, TotalSpace G P) := ⟨S.uTotal, S.continuous_uTotal⟩
  let uQC : C(SubgroupQuotient p₀ K, TotalSpace G P) :=
    ⟨subgroupQuotientProj p₀ K, (isCoveringMap_subgroupQuotientProj p₀ K).continuous⟩
  have hbp : subgroupQuotientProj p₀ K (SubgroupQuotient.basepoint p₀ K) = p₀ := by
    rw [SubgroupQuotient.basepoint_eq_mk, subgroupQuotientProj_mk]
  have he_bp : eC (ofSplittingSubgroupBasepoint hρ p₀ hi_inj K hsplit) =
      SubgroupQuotient.basepoint p₀ K := e.apply_symm_apply _
  have he_symm_bp : eSymmC (SubgroupQuotient.basepoint p₀ K) =
      ofSplittingSubgroupBasepoint hρ p₀ hi_inj K hsplit := rfl
  have htarget :
      (FundamentalGroup.mapOfEq uSC
        (ofSplittingSubgroup_uTotal_basepoint hρ p₀ hi_inj K hsplit)).range =
      (FundamentalGroup.mapOfEq uQC hbp).range := by
    ext α
    constructor
    · rintro ⟨β, rfl⟩
      refine ⟨FundamentalGroup.mapOfEq eC he_bp β, ?_⟩
      obtain ⟨γ, hγ⟩ := Quotient.exists_rep β.asHom
      have hβ : β = FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) :=
        CategoryTheory.End.ext hγ.symm
      rw [hβ, FundamentalGroup.mapOfEq_apply, FundamentalGroup.mapOfEq_apply,
        FundamentalGroup.mapOfEq_apply]
      apply CategoryTheory.End.ext
      exact congrArg Path.Homotopic.Quotient.mk
        (Path.ext (funext fun t ↦ (ofSplittingSubgroup_uTotal_eq hρ p₀ hi_inj K hsplit (γ t)).symm))
    · rintro ⟨δ, rfl⟩
      refine ⟨FundamentalGroup.mapOfEq eSymmC he_symm_bp δ, ?_⟩
      obtain ⟨γ, hγ⟩ := Quotient.exists_rep δ.asHom
      have hδ : δ = FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) :=
        CategoryTheory.End.ext hγ.symm
      rw [hδ, FundamentalGroup.mapOfEq_apply, FundamentalGroup.mapOfEq_apply,
        FundamentalGroup.mapOfEq_apply]
      apply CategoryTheory.End.ext
      refine congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun t ↦ ?_))
      -- Unfold mapped path evaluation via `uSC` and `eSymmC`.
      change S.uTotal (e.symm (γ t)) = subgroupQuotientProj p₀ K (γ t)
      rw [ofSplittingSubgroup_uTotal_eq, Homeomorph.apply_symm_apply]
  exact htarget.trans (range_mapOfEq_subgroupQuotientProj p₀ K)

end Sufficiency

end Papers.arxiv_math_ph_0106007
