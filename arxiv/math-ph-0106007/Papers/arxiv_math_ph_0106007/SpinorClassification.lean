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

public import Mathlib.Topology.Instances.AddCircle.Real
public import Papers.arxiv_math_ph_0106007.SpinorConstruction
public import Papers.arxiv_math_ph_0106007.LieGroupTopology

import Mathlib.Topology.Homotopy.Lifting

/-!
# The Existence Theorem and the Classification Theorem for spinor structures

This module proves the two main theorems of Section 7 of `arXiv:math-ph/0106007v2`. Throughout,
`P → M` is a principal `G`-bundle, `ρ : G̃ → G` is a covering homomorphism from a simply
connected group, `i : G → P` is the inclusion `g ↦ p₀ g` of the fibre through a base point
`p₀`, and `I = i_*(π₁(G))`.

* **Existence Theorem** (`exists_spinorStructure_iff`): `P` has a spinor structure if and only
  if `i_* : π₁(G) → π₁(P)` is injective and `I` has a complement `K` in `π₁(P)`, so that
  `π₁(P) = K × I`.
* **Classification Theorem** (`spinorStructuresEquivHom`): when a spinor structure exists, the
  inequivalent spinor structures are in one to one correspondence with the homomorphisms
  `π₁(M) → π₁(G)`. The intermediate form `spinorStructuresEquivSplittingSubgroups` puts them in
  correspondence with the complements `K` of `I`, and `spinorStructuresEquivHom_mul_mem_range`
  makes the correspondence explicit.
* **Lemma 7.16 and Proposition 7.15** (`spinorStructuresEquivCohomology`,
  `spinorStructuresEquivCohomologyZMod2`, `lorentzSpinorStructuresEquivCohomologyZMod2`,
  `so3SpinorStructuresEquivCohomologyZMod2`): equivalently, they are in one to one
  correspondence with the elements of `H¹(M; π₁(G))`, which is `H¹(M; ℤ₂)` when `π₁(G) ≃ ℤ₂`,
  in particular for `G = SO₀(1, 3)` and `G = SO(3)`.
* **Examples** (`trivialSpinorStructure`, `trivialLorentzSpinorStructure`,
  `s1TrivialLorentzSpinorStructure`, `s1TwistedLorentzSpinorStructure`,
  `s1Trivial_not_equiv_s1Twisted`): the trivial spinor structure on a trivial bundle, and the
  two inequivalent spinor structures on the trivial Lorentz bundle over `ℝ³ × S¹` of
  Subsection 14.1.

The thesis assumes that all its manifolds are connected. Here a spinor structure whose total
space is path-connected and locally path-connected is a `ConnectedSpinorStructure`, and
`SpinorStructureClasses ρ P` is the set of their equivalence classes in the sense of
Definition 7.3. The proofs assemble the results of Subsections 7.1 to 7.3: Propositions 7.7
and 7.8 for necessity, Proposition 7.9 and Lemma 7.10 for sufficiency, and Propositions 7.11
and 7.12 and Lemma 7.13 for the classification.
-/

public section

noncomputable section

open Bundle MulOpposite Set Topology
open TauCeti TauCeti.PrincipalBundle

namespace Papers.arxiv_math_ph_0106007

/-! ### Connected spinor structures and their equivalence classes -/

section Classification

universe u

variable {M G Gtilde : Type u} [TopologicalSpace M]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [PathConnectedSpace G]
  [Group Gtilde] [TopologicalSpace Gtilde] [IsTopologicalGroup Gtilde]
  [SimplyConnectedSpace Gtilde] [LocallyPathConnectedSpace Gtilde]
  {ρ : Gtilde →ₜ* G}
  {P : M → Type u} [TopologicalSpace (TotalSpace G P)] [∀ m, TopologicalSpace (P m)]
  [FiberBundle G P] [∀ m, MulAction Gᵐᵒᵖ (P m)] [PrincipalBundle G P]

/-- A spinor structure `u : Q → P` whose total space `Q` is path-connected and locally
path-connected. Section 7 of the thesis works with connected manifolds throughout, so these are
the spinor structures that its Existence and Classification Theorems are about. -/
structure ConnectedSpinorStructure (ρ : Gtilde →ₜ* G) (P : M → Type u)
    [TopologicalSpace (TotalSpace G P)] [∀ m, TopologicalSpace (P m)]
    [FiberBundle G P] [∀ m, MulAction Gᵐᵒᵖ (P m)] [PrincipalBundle G P]
    extends SpinorStructure.{u, u, u, u, u} ρ P where
  /-- The total space `Q` is path-connected. -/
  pathConnected : PathConnectedSpace (TotalSpace Gtilde toSpinorStructure.Q)
  /-- The total space `Q` is locally path-connected. -/
  locallyPathConnected : LocallyPathConnectedSpace (TotalSpace Gtilde toSpinorStructure.Q)

attribute [instance] ConnectedSpinorStructure.pathConnected
  ConnectedSpinorStructure.locallyPathConnected

/-- **Definition 7.3**, as an equivalence relation: two connected spinor structures on `P` are
equivalent if there is a principal bundle morphism `a : Q → Q'` with `u = u' ∘ a`. -/
def ConnectedSpinorStructure.equivSetoid (ρ : Gtilde →ₜ* G) (P : M → Type u)
    [TopologicalSpace (TotalSpace G P)] [∀ m, TopologicalSpace (P m)]
    [FiberBundle G P] [∀ m, MulAction Gᵐᵒᵖ (P m)] [PrincipalBundle G P] :
    Setoid (ConnectedSpinorStructure ρ P) where
  r S₁ S₂ := Nonempty (S₁.Equiv S₂.toSpinorStructure)
  iseqv :=
    ⟨fun S ↦ ⟨SpinorStructure.Equiv.refl S.toSpinorStructure⟩,
     fun ⟨e⟩ ↦ ⟨e.symm⟩,
     fun ⟨e₁⟩ ⟨e₂⟩ ↦ ⟨e₁.trans e₂⟩⟩

/-- The set of equivalence classes of connected spinor structures on `P` (for the covering
homomorphism `ρ`), which the Classification Theorem of Section 7 describes. -/
abbrev SpinorStructureClasses (ρ : Gtilde →ₜ* G) (P : M → Type u)
    [TopologicalSpace (TotalSpace G P)] [∀ m, TopologicalSpace (P m)]
    [FiberBundle G P] [∀ m, MulAction Gᵐᵒᵖ (P m)] [PrincipalBundle G P] : Type (u + 1) :=
  Quotient (ConnectedSpinorStructure.equivSetoid ρ P)

variable [PathConnectedSpace (TotalSpace G P)] [LocallyPathConnectedSpace (TotalSpace G P)]
  [SemilocallySimplyConnectedSpace (TotalSpace G P)]

/-! ### The subgroup `K = u_*(π₁(Q))` of a spinor structure

A connected spinor structure `u : Q → P` determines the subgroup `K = u_*(π₁(Q)) ≤ π₁(P, p₀)`,
which is a complement of `I = i_*(π₁(G))` (Proposition 7.8) and does not depend on the lift of
`p₀` to `Q` (Proposition 7.12). Conversely Proposition 7.9 builds a connected spinor structure
from a complement of `I`. The lemmas in this section package these facts. -/

namespace ConnectedSpinorStructure

section Subgroup

omit [PathConnectedSpace G] [LocallyPathConnectedSpace Gtilde]
  [LocallyPathConnectedSpace (TotalSpace G P)]
  [SemilocallySimplyConnectedSpace (TotalSpace G P)]

omit [SimplyConnectedSpace Gtilde] in
/-- The spinor map `u : Q → P` of a connected spinor structure is surjective, being a covering
map of a connected space (Lemma 7.1). -/
private theorem exists_uTotal_eq (hρ : IsCoveringMap ρ) (S : ConnectedSpinorStructure ρ P)
    (p₀ : TotalSpace G P) : ∃ q₀ : TotalSpace Gtilde S.Q, S.uTotal q₀ = p₀ :=
  have : Nonempty (TotalSpace Gtilde S.Q) := PathConnectedSpace.nonempty
  isCoveringMap_surjective (S.isCoveringMap_uTotal hρ) p₀

omit [PathConnectedSpace (TotalSpace G P)] in
/-- **Proposition 7.8**, at any base point `p₀ = u(q₀)`: the subgroup `K = u_*(π₁(Q, q₀))` is a
complement of `I = i_*(π₁(G, 1))` in `π₁(P, p₀)`. -/
private theorem isSplittingSubgroup_range (S : ConnectedSpinorStructure ρ P)
    {p₀ : TotalSpace G P} {q₀ : TotalSpace Gtilde S.Q} (hq₀ : S.uTotal q₀ = p₀) :
    IsSplittingSubgroup (fibreInclusionStar p₀).range (S.uStar hq₀).range := by
  subst hq₀
  exact S.disjoint_and_sup_eq_top q₀

omit [PathConnectedSpace (TotalSpace G P)] in
/-- The subgroup `u_*(π₁(Q, q))` of `π₁(P, p₀)` is the same for every lift `q` of `p₀`
(a case of Proposition 7.12). -/
private theorem range_uStar_eq (hρ : IsCoveringMap ρ) (S : ConnectedSpinorStructure ρ P)
    {p₀ : TotalSpace G P} {q q' : TotalSpace Gtilde S.Q}
    (hq : S.uTotal q = p₀) (hq' : S.uTotal q' = p₀) :
    (S.uStar hq).range = (S.uStar hq').range :=
  (SpinorStructure.equiv_iff_range_eq hρ S.toSpinorStructure S.toSpinorStructure hq hq').mp
    ⟨SpinorStructure.Equiv.refl _⟩

/-- The complement `K = u_*(π₁(Q)) ≤ π₁(P, p₀)` of `i_*(π₁(G, 1))` determined by a connected
spinor structure. -/
private def recoveredSubgroup (hρ : IsCoveringMap ρ) (p₀ : TotalSpace G P)
    (S : ConnectedSpinorStructure ρ P) :
    {K : Subgroup π₁(TotalSpace G P, p₀) //
      IsSplittingSubgroup (fibreInclusionStar p₀).range K} :=
  ⟨(S.uStar (S.exists_uTotal_eq hρ p₀).choose_spec).range, S.isSplittingSubgroup_range _⟩

/-- The subgroup determined by a spinor structure can be computed at any lift of `p₀`. -/
private theorem recoveredSubgroup_val (hρ : IsCoveringMap ρ) (S : ConnectedSpinorStructure ρ P)
    {p₀ : TotalSpace G P} {q : TotalSpace Gtilde S.Q} (hq : S.uTotal q = p₀) :
    (recoveredSubgroup hρ p₀ S).val = (S.uStar hq).range :=
  S.range_uStar_eq hρ _ hq

/-- **Proposition 7.12**: equivalent spinor structures determine the same subgroup of
`π₁(P, p₀)`, and conversely. -/
private theorem equiv_iff_recoveredSubgroup_eq (hρ : IsCoveringMap ρ) (p₀ : TotalSpace G P)
    (S₁ S₂ : ConnectedSpinorStructure ρ P) :
    Nonempty (S₁.Equiv S₂.toSpinorStructure) ↔
      recoveredSubgroup hρ p₀ S₁ = recoveredSubgroup hρ p₀ S₂ :=
  (SpinorStructure.equiv_iff_range_eq hρ S₁.toSpinorStructure S₂.toSpinorStructure
    (S₁.exists_uTotal_eq hρ p₀).choose_spec (S₂.exists_uTotal_eq hρ p₀).choose_spec).trans
    ⟨fun h ↦ Subtype.ext h, fun h ↦ congrArg Subtype.val h⟩

end Subgroup

/-- **Proposition 7.9 and Lemma 7.10**: the connected spinor structure constructed from a
complement `K` of `i_*(π₁(G, 1))` in `π₁(P, p₀)`, when `i_*` is injective. -/
private def ofSplittingSubgroup (hρ : IsCoveringMap ρ) (p₀ : TotalSpace G P)
    (hi : Function.Injective (fibreInclusionStar p₀)) (K : Subgroup π₁(TotalSpace G P, p₀))
    (hK : IsSplittingSubgroup (fibreInclusionStar p₀).range K) :
    ConnectedSpinorStructure ρ P :=
  ⟨SpinorStructure.ofSplittingSubgroup hρ p₀ hi K hK,
    ofSplittingSubgroup_pathConnected hρ p₀ hi K hK,
    ofSplittingSubgroup_locallyPathConnected hρ p₀ hi K hK⟩

/-- The spinor structure constructed from `K` determines the subgroup `K`. -/
private theorem recoveredSubgroup_ofSplittingSubgroup (hρ : IsCoveringMap ρ)
    (p₀ : TotalSpace G P) (hi : Function.Injective (fibreInclusionStar p₀))
    (K : Subgroup π₁(TotalSpace G P, p₀))
    (hK : IsSplittingSubgroup (fibreInclusionStar p₀).range K) :
    (recoveredSubgroup hρ p₀ (ofSplittingSubgroup hρ p₀ hi K hK)).val = K :=
  (recoveredSubgroup_val hρ (ofSplittingSubgroup hρ p₀ hi K hK)
    (ofSplittingSubgroup_uTotal_basepoint hρ p₀ hi K hK)).trans
    (ofSplittingSubgroup_range hρ p₀ hi K hK)

end ConnectedSpinorStructure

/-! ### The Existence Theorem and the Classification Theorem (Section 7) -/

/-- **Existence Theorem (Section 7)**: a principal `G`-bundle `P → M` has a spinor structure,
for the covering homomorphism `ρ : G̃ → G`, if and only if `i_* : π₁(G) → π₁(P)` is injective
and its image `I = i_*(π₁(G))` has a complement `K` in `π₁(P)`, so that `π₁(P) = K × I`.

The thesis also asks that `π_{P*}` map `K` isomorphically onto `π₁(M)`. For a complement `K`
of `I` this is automatic, since `π_{P*}` is surjective with kernel `I`
(`principalBundle_proj_surjective_pi1` and Lemma 8.1). -/
theorem exists_spinorStructure_iff (hρ : IsCoveringMap ρ) (p₀ : TotalSpace G P) :
    Nonempty (ConnectedSpinorStructure ρ P) ↔
      Function.Injective (fibreInclusionStar p₀) ∧
        ∃ K : Subgroup π₁(TotalSpace G P, p₀),
          IsSplittingSubgroup (fibreInclusionStar p₀).range K := by
  constructor
  · -- Necessity is Propositions 7.7 and 7.8, with `K = u_*(π₁(Q))`.
    rintro ⟨S⟩
    obtain ⟨q₀, rfl⟩ := S.exists_uTotal_eq hρ p₀
    exact ⟨S.fibreInclusion_injective hρ q₀, _, S.isSplittingSubgroup_range rfl⟩
  · -- Sufficiency is the construction of Proposition 7.9 and Lemma 7.10.
    rintro ⟨hi, K, hK⟩
    exact ⟨.ofSplittingSubgroup hρ p₀ hi K hK⟩

/-- **Classification Theorem (Section 7)**, in terms of subgroups: when `i_*` is injective,
the equivalence classes of spinor structures on `P` correspond to the complements `K` of
`I = i_*(π₁(G))` in `π₁(P, p₀)`, a spinor structure `u : Q → P` corresponding to
`K = u_*(π₁(Q))` (Propositions 7.9, 7.11 and 7.12). -/
def spinorStructuresEquivSplittingSubgroups (hρ : IsCoveringMap ρ) (p₀ : TotalSpace G P)
    (hi_inj : Function.Injective (fibreInclusionStar p₀)) :
    SpinorStructureClasses ρ P ≃
      {K : Subgroup π₁(TotalSpace G P, p₀) //
        IsSplittingSubgroup (fibreInclusionStar p₀).range K} where
  toFun := Quotient.lift (ConnectedSpinorStructure.recoveredSubgroup hρ p₀) fun S₁ S₂ h ↦
    (ConnectedSpinorStructure.equiv_iff_recoveredSubgroup_eq hρ p₀ S₁ S₂).mp h
  invFun K := Quotient.mk _ (.ofSplittingSubgroup hρ p₀ hi_inj K.val K.property)
  left_inv := by
    rintro ⟨S⟩
    refine Quotient.sound
      ((ConnectedSpinorStructure.equiv_iff_recoveredSubgroup_eq hρ p₀ _ S).mpr ?_)
    exact Subtype.ext
      (ConnectedSpinorStructure.recoveredSubgroup_ofSplittingSubgroup hρ p₀ hi_inj _ _)
  right_inv K := Subtype.ext
    (ConnectedSpinorStructure.recoveredSubgroup_ofSplittingSubgroup hρ p₀ hi_inj K.val K.property)

/-- The bijection of the Classification Theorem, at a base point of the form `u₀(q)`. It is
the composite of `spinorStructuresEquivSplittingSubgroups`, Lemma 7.13 applied to the
complement `K₀ = u₀_*(π₁(Q₀, q))`, and the isomorphisms `π_{P*} : K₀ ≃ π₁(M)`
(Proposition 7.5) and `i_* : π₁(G) ≃ I` (Proposition 7.7). -/
private def spinorStructuresEquivHomAt (hρ : IsCoveringMap ρ) (S₀ : ConnectedSpinorStructure ρ P)
    (q : TotalSpace Gtilde S₀.Q) :
    SpinorStructureClasses ρ P ≃ (π₁(M, q.proj) →* π₁(G, 1)) :=
  ((spinorStructuresEquivSplittingSubgroups hρ (S₀.uTotal q)
      (S₀.fibreInclusion_injective hρ q)).trans
    (splittingSubgroupsEquivMonoidHom (fibreInclusionStar_range_le_center (S₀.uTotal q))
      (S₀.isSplittingSubgroup_range rfl))).trans
    ((MulEquiv.monoidHomCongrLeftEquiv (S₀.piPRestrictMulEquiv q)).trans
      (MulEquiv.monoidHomCongrRightEquiv
        (MonoidHom.ofInjective (S₀.fibreInclusion_injective hρ q)).symm))

/-- **Classification Theorem (Section 7)**: when a spinor structure `S₀` exists, the
equivalence classes of spinor structures on `P` are in one to one correspondence with the
homomorphisms `π₁(M) → π₁(G)`. The correspondence is relative to `S₀`, which corresponds to
the trivial homomorphism; `spinorStructuresEquivHom_mul_mem_range` describes it. -/
def spinorStructuresEquivHom (hρ : IsCoveringMap ρ) (p₀ : TotalSpace G P)
    (S₀ : ConnectedSpinorStructure ρ P) :
    SpinorStructureClasses ρ P ≃ (π₁(M, p₀.proj) →* π₁(G, 1)) :=
  (spinorStructuresEquivHomAt hρ S₀ (S₀.exists_uTotal_eq hρ p₀).choose).trans
    (Equiv.cast (congrArg (fun m ↦ π₁(M, m) →* π₁(G, 1))
      (congrArg TotalSpace.proj (S₀.exists_uTotal_eq hρ p₀).choose_spec)))

/-- The description of `spinorStructuresEquivHomAt`: see
`spinorStructuresEquivHom_mul_mem_range`. -/
private theorem spinorStructuresEquivHomAt_mul_mem_range (hρ : IsCoveringMap ρ)
    (S₀ S' : ConnectedSpinorStructure ρ P) (q : TotalSpace Gtilde S₀.Q)
    (k : π₁(TotalSpace G P, S₀.uTotal q)) (hk : k ∈ (S₀.uStar rfl).range)
    {q' : TotalSpace Gtilde S'.Q} (hq' : S'.uTotal q' = S₀.uTotal q) :
    k * fibreInclusionStar (S₀.uTotal q)
        (spinorStructuresEquivHomAt hρ S₀ q
          (Quotient.mk (ConnectedSpinorStructure.equivSetoid ρ P) S')
          (projStar G P (y := q.proj) rfl k)) ∈
      (S'.uStar hq').range := by
  let hi := S₀.fibreInclusion_injective hρ q
  let φ := splittingSubgroupsEquivMonoidHom (fibreInclusionStar_range_le_center (S₀.uTotal q))
    (S₀.isSplittingSubgroup_range (rfl : S₀.uTotal q = S₀.uTotal q))
    (ConnectedSpinorStructure.recoveredSubgroup hρ (S₀.uTotal q) S')
  -- `π_{P*}` restricted to `K₀` is the isomorphism of Proposition 7.5, so it is undone on `k`.
  have hproj : (S₀.piPRestrictMulEquiv q).symm (projStar G P (y := q.proj) rfl k) = ⟨k, hk⟩ := by
    apply (S₀.piPRestrictMulEquiv q).injective
    rw [MulEquiv.apply_symm_apply, SpinorStructure.piPRestrictMulEquiv_apply]
    rfl
  have hval : fibreInclusionStar (S₀.uTotal q)
      (spinorStructuresEquivHomAt hρ S₀ q
        (Quotient.mk (ConnectedSpinorStructure.equivSetoid ρ P) S')
        (projStar G P (y := q.proj) rfl k)) = (φ ⟨k, hk⟩).val := by
    -- Unfold the composite of equivalences defining `spinorStructuresEquivHomAt`.
    change fibreInclusionStar (S₀.uTotal q) ((MonoidHom.ofInjective hi).symm
      (φ ((S₀.piPRestrictMulEquiv q).symm (projStar G P (y := q.proj) rfl k)))) = _
    rw [hproj, MonoidHom.apply_ofInjective_symm]
  rw [hval, ← ConnectedSpinorStructure.recoveredSubgroup_val hρ S' hq']
  exact mul_splittingSubgroupsEquivMonoidHom_mem _ _ _ ⟨k, hk⟩

/-- `spinorStructuresEquivHomAt_mul_mem_range`, transported along an equality `u₀(q) = p`. -/
private theorem spinorStructuresEquivHomAt_cast_mul_mem_range (hρ : IsCoveringMap ρ)
    (S₀ S' : ConnectedSpinorStructure ρ P) {p : TotalSpace G P} (q : TotalSpace Gtilde S₀.Q)
    (hq : S₀.uTotal q = p) (k : π₁(TotalSpace G P, p)) (hk : k ∈ (S₀.uStar hq).range)
    {q' : TotalSpace Gtilde S'.Q} (hq' : S'.uTotal q' = p) :
    k * fibreInclusionStar p
        (((spinorStructuresEquivHomAt hρ S₀ q).trans
          (Equiv.cast (congrArg (fun m ↦ π₁(M, m) →* π₁(G, 1))
            (congrArg TotalSpace.proj hq : q.proj = p.proj))))
          (Quotient.mk (ConnectedSpinorStructure.equivSetoid ρ P) S')
          (projStar G P (y := p.proj) rfl k)) ∈
      (S'.uStar hq').range := by
  subst hq
  exact spinorStructuresEquivHomAt_mul_mem_range hρ S₀ S' q k hk hq'

/-- The correspondence of the Classification Theorem, made explicit (Lemma 7.13). Let
`K₀ = u₀_*(π₁(Q₀))` and `K' = u'_*(π₁(Q'))` be the subgroups of `π₁(P, p₀)` determined by the
spinor structures `S₀` and `S'`, and let `φ : π₁(M) → π₁(G)` be the homomorphism that
corresponds to `S'` relative to `S₀`. Then `K'` consists of the elements
`k · i_*(φ(π_{P*} k))` for `k ∈ K₀`. -/
theorem spinorStructuresEquivHom_mul_mem_range
    (hρ : IsCoveringMap ρ) (p₀ : TotalSpace G P) (S₀ S' : ConnectedSpinorStructure ρ P)
    (q₀ : TotalSpace Gtilde S₀.Q) (hq₀ : S₀.uTotal q₀ = p₀)
    (q' : TotalSpace Gtilde S'.Q) (hq' : S'.uTotal q' = p₀)
    (k : π₁(TotalSpace G P, p₀)) (hk : k ∈ (S₀.uStar hq₀).range) :
    k * fibreInclusionStar p₀
        (spinorStructuresEquivHom hρ p₀ S₀
          (Quotient.mk (ConnectedSpinorStructure.equivSetoid ρ P) S')
          (projStar G P rfl k)) ∈
      (S'.uStar hq').range :=
  spinorStructuresEquivHomAt_cast_mul_mem_range hρ S₀ S' _
    (S₀.exists_uTotal_eq hρ p₀).choose_spec k
    (S₀.range_uStar_eq hρ hq₀ (S₀.exists_uTotal_eq hρ p₀).choose_spec ▸ hk) hq'

end Classification

/-! ### The cohomological form of the Classification Theorem (Subsection 7.4) -/

section Cohomology

section General

variable {M G Gtilde : Type} [TopologicalSpace M] [PathConnectedSpace M]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [PathConnectedSpace G]
  [Group Gtilde] [TopologicalSpace Gtilde] [IsTopologicalGroup Gtilde]
  [SimplyConnectedSpace Gtilde] [LocallyPathConnectedSpace Gtilde]
  {ρ : Gtilde →ₜ* G}
  {P : M → Type} [TopologicalSpace (TotalSpace G P)] [∀ m, TopologicalSpace (P m)]
  [FiberBundle G P] [∀ m, MulAction Gᵐᵒᵖ (P m)] [PrincipalBundle G P]
  [PathConnectedSpace (TotalSpace G P)] [LocallyPathConnectedSpace (TotalSpace G P)]
  [SemilocallySimplyConnectedSpace (TotalSpace G P)]

/-- **Classification Theorem (Section 7)**, in cohomological form: by Lemma 7.16, when a
spinor structure `S₀` exists, the equivalence classes of spinor structures on `P` are in one
to one correspondence with the elements of `H¹(M; π₁(G))`. Here `π₁(G)` is abelian by
Lemma A.1, and is written additively as a coefficient group. -/
def spinorStructuresEquivCohomology (hρ : IsCoveringMap ρ) (p₀ : TotalSpace G P)
    (S₀ : ConnectedSpinorStructure ρ P) :
    SpinorStructureClasses ρ P ≃ H¹(M; Additive π₁(G, 1)) :=
  (spinorStructuresEquivHom hρ p₀ S₀).trans
    (homFundamentalGroupEquivCohomology (TopCat.of M) p₀.proj (Additive π₁(G, 1)))

/-- **Proposition 7.15**: if `π₁(G) ≃ ℤ₂`, then when a spinor structure `S₀` exists the
equivalence classes of spinor structures on `P` are in one to one correspondence with the
elements of `H¹(M; ℤ₂)`. -/
def spinorStructuresEquivCohomologyZMod2 (hρ : IsCoveringMap ρ)
    (eG : π₁(G, 1) ≃* Multiplicative (ZMod 2)) (p₀ : TotalSpace G P)
    (S₀ : ConnectedSpinorStructure ρ P) :
    SpinorStructureClasses ρ P ≃ H¹(M; ZMod 2) :=
  ((spinorStructuresEquivHom hρ p₀ S₀).trans (MulEquiv.monoidHomCongrRightEquiv eG)).trans
    (homFundamentalGroupEquivCohomology (TopCat.of M) p₀.proj (ZMod 2))

end General

variable {M : Type} [TopologicalSpace M] [PathConnectedSpace M]

/-- **Proposition 7.15**, for the Lorentz group: when one exists, the equivalence classes of
`SL(2, ℂ)` spinor structures on a principal `SO₀(1, 3)`-bundle `P → M` are in one to one
correspondence with the elements of `H¹(M; ℤ₂)`, since `π₁(SO₀(1, 3)) ≃ ℤ₂`
(Subsection A.3). -/
def lorentzSpinorStructuresEquivCohomologyZMod2 {P : M → Type}
    [TopologicalSpace (TotalSpace LorentzSO0 P)] [∀ m, TopologicalSpace (P m)]
    [FiberBundle LorentzSO0 P] [∀ m, MulAction LorentzSO0ᵐᵒᵖ (P m)]
    [PrincipalBundle LorentzSO0 P]
    [PathConnectedSpace (TotalSpace LorentzSO0 P)]
    [LocallyPathConnectedSpace (TotalSpace LorentzSO0 P)]
    [SemilocallySimplyConnectedSpace (TotalSpace LorentzSO0 P)]
    (p₀ : TotalSpace LorentzSO0 P) (S₀ : ConnectedSpinorStructure rhoLorentz P) :
    SpinorStructureClasses rhoLorentz P ≃ H¹(M; ZMod 2) :=
  spinorStructuresEquivCohomologyZMod2 rhoLorentz_isCoveringMap
    fundamentalGroupLorentzSO0MulEquiv p₀ S₀

/-- `SO(3)` is the group of rotations of `ℝ³`. -/
local notation "SO(3)" => Matrix.specialOrthogonalGroup (Fin 3) ℝ

/-- **Proposition 7.15**, for the rotation group: when one exists, the equivalence classes of
`SU(2)` spinor structures on a principal `SO(3)`-bundle `P → M` are in one to one
correspondence with the elements of `H¹(M; ℤ₂)`, since `π₁(SO(3)) ≃ ℤ₂` (the second Corollary
of Subsection A.1). -/
def so3SpinorStructuresEquivCohomologyZMod2 {P : M → Type}
    [TopologicalSpace (TotalSpace SO(3) P)] [∀ m, TopologicalSpace (P m)]
    [FiberBundle SO(3) P] [∀ m, MulAction SO(3)ᵐᵒᵖ (P m)] [PrincipalBundle SO(3) P]
    [PathConnectedSpace (TotalSpace SO(3) P)] [LocallyPathConnectedSpace (TotalSpace SO(3) P)]
    [SemilocallySimplyConnectedSpace (TotalSpace SO(3) P)]
    (p₀ : TotalSpace SO(3) P) (S₀ : ConnectedSpinorStructure rhoSU2 P) :
    SpinorStructureClasses rhoSU2 P ≃ H¹(M; ZMod 2) :=
  spinorStructuresEquivCohomologyZMod2 rhoSU2_isCoveringMap fundamentalGroupSO3MulEquiv p₀ S₀

end Cohomology

/-! ### Examples: spinor structures on `ℝ⁴` and on `ℝ³ × S¹`

The trivial bundle `M × G` always has the trivial spinor structure `M × G̃`, as the thesis notes
after the Existence Theorem. On `M = ℝ³ × S¹` with `G = SO₀(1, 3)` there is a second one,
twisted by the loop of rotations about the `z` axis, which is the example of Subsection 14.1.
We show that the two are inequivalent, so that the Classification Theorem is not vacuous. -/

section NonVacuity

/-- The trivial spinor structure `Q = M × G̃` on the trivial bundle `P = M × G`, with spinor map
`u(m, g̃) = (m, ρ(g̃))`. -/
@[expose] def trivialSpinorStructure {M G Gtilde : Type*} [TopologicalSpace M]
    [Group G] [TopologicalSpace G] [Group Gtilde] [TopologicalSpace Gtilde]
    (ρ : Gtilde →ₜ* G) :
    SpinorStructure ρ (Bundle.Trivial M G) where
  Q := Bundle.Trivial M Gtilde
  topTotal := Bundle.Trivial.topologicalSpace M Gtilde
  topFiber := inferInstance
  fiberBundle := inferInstance
  mulAction := inferInstance
  principalBundle := inferInstance
  u _ g := ρ g
  continuous_u :=
    (Bundle.Trivial.homeomorphProd M G).symm.continuous.comp
      ((continuous_fst.prodMk (ρ.continuous.comp continuous_snd)).comp
        (Bundle.Trivial.homeomorphProd M Gtilde).continuous)
  equivariant _ x g := map_mul ρ x g

/-- The total space `M × F` of a trivial bundle is path-connected when `M` and `F` are. -/
private theorem pathConnectedSpace_trivial (M F : Type*) [TopologicalSpace M]
    [TopologicalSpace F] [PathConnectedSpace M] [PathConnectedSpace F] :
    PathConnectedSpace (TotalSpace F (Bundle.Trivial M F)) :=
  (Bundle.Trivial.homeomorphProd M F).symm.pathConnectedSpace

/-- The total space `M × F` of a trivial bundle is locally path-connected when `M` and `F`
are. -/
private theorem locallyPathConnectedSpace_trivial (M F : Type*) [TopologicalSpace M]
    [TopologicalSpace F] [LocallyPathConnectedSpace M] [LocallyPathConnectedSpace F] :
    LocallyPathConnectedSpace (TotalSpace F (Bundle.Trivial M F)) :=
  (Bundle.Trivial.homeomorphProd M F).symm.locallyPathConnectedSpace

/-- The trivial `SL(2, ℂ)` spinor structure on the trivial `SO₀(1, 3)`-bundle over Minkowski
space `ℝ⁴`. It shows that the hypotheses of the Existence and Classification Theorems can be
met. -/
def trivialLorentzSpinorStructure :
    ConnectedSpinorStructure rhoLorentz (Bundle.Trivial (Fin 4 → ℝ) LorentzSO0) where
  toSpinorStructure := trivialSpinorStructure rhoLorentz
  pathConnected := pathConnectedSpace_trivial _ _
  locallyPathConnected := locallyPathConnectedSpace_trivial _ _

/-! #### The loop of rotations about the `z` axis -/

private lemma sl2RotZ_zero : sl2RotZ 0 = 1 := by
  apply Subtype.ext
  rw [sl2RotZ_val]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

private lemma sl2RotZ_add (a b : ℝ) : sl2RotZ (a + b) = sl2RotZ a * sl2RotZ b := by
  apply Subtype.ext
  -- Unfold matrix multiplication in `SL(2, ℂ)`.
  change (sl2RotZ (a + b)).val = (sl2RotZ a).val * (sl2RotZ b).val
  rw [sl2RotZ_val, sl2RotZ_val, sl2RotZ_val]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Complex.ofReal_add, Fin.zero_eta, Fin.isValue, Fin.mk_one, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Matrix.mul_apply, Fin.sum_univ_two, ← Complex.exp_add, mul_zero, zero_mul, add_zero,
      zero_add] <;>
    congr 1 <;> ring

private lemma sl2RotZ_two_pi : sl2RotZ (2 * Real.pi) = -1 := by
  apply Subtype.ext
  -- Unfold negation in `SL(2, ℂ)`.
  change (sl2RotZ (2 * Real.pi)).val = -(1 : Matrix (Fin 2) (Fin 2) ℂ)
  rw [sl2RotZ_val]
  have hpi : Complex.exp (Complex.I * (Real.pi : ℂ)) = -1 := by
    rw [mul_comm, Complex.exp_pi_mul_I]
  have hmpi : Complex.exp (-(Complex.I * (Real.pi : ℂ))) = -1 := by
    rw [Complex.exp_neg, hpi, inv_neg, inv_one]
  ext i j
  fin_cases i <;> fin_cases j
  · simpa using hpi
  · simp
  · simp
  · simpa using hmpi

private lemma continuous_sl2RotZ : Continuous sl2RotZ := by
  refine Continuous.subtype_mk (continuous_matrix fun i j ↦ ?_) _
  have hval : (fun θ : ℝ ↦ (sl2RotZ θ).val i j) = fun θ : ℝ ↦
      (!![Complex.exp (Complex.I * (θ / 2)), 0;
          0, Complex.exp (-(Complex.I * (θ / 2)))]) i j :=
    funext fun θ ↦ congrFun (congrFun (sl2RotZ_val θ) i) j
  rw [hval]
  fin_cases i <;> fin_cases j <;>
    dsimp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one] <;> fun_prop

/-- A rotation through a multiple of `2π` is `±1` in `SL(2, ℂ)`, so it is the identity in
`SO₀(1, 3)`. -/
private lemma rhoLorentz_sl2RotZ_zsmul_two_pi (n : ℤ) :
    rhoLorentz (sl2RotZ (n • (2 * Real.pi))) = 1 := by
  -- `θ ↦ sl2RotZ θ` is a homomorphism from `(ℝ, +)`, so it takes `n • θ` to an `n`th power.
  let f : Multiplicative ℝ →* Matrix.SpecialLinearGroup (Fin 2) ℂ :=
    { toFun := fun θ ↦ sl2RotZ θ.toAdd
      map_one' := sl2RotZ_zero
      map_mul' := fun a b ↦ sl2RotZ_add a.toAdd b.toAdd }
  have hpow : sl2RotZ (n • (2 * Real.pi)) = sl2RotZ (2 * Real.pi) ^ n :=
    map_zpow f (Multiplicative.ofAdd (2 * Real.pi)) n
  rw [hpow, map_zpow, sl2RotZ_two_pi, (rhoLorentz_ker (-1)).mpr (Or.inr rfl), one_zpow]

/-- The loop `ζ : S¹ → SO₀(1, 3)`, `θ ↦` rotation by `θ` about the `z` axis, which generates
`π₁(SO₀(1, 3)) ≃ ℤ₂`. It is the image under `ρ` of the path `sl2RotZ` from `1` to `-1` in
`SL(2, ℂ)` (Subsection 14.1). -/
def s1LoopLorentz : C(AddCircle (2 * Real.pi), LorentzSO0) where
  toFun := Quotient.lift (fun θ : ℝ ↦ rhoLorentz (sl2RotZ θ)) fun a b hab ↦ by
    have hdiff : -a + b ∈ AddSubgroup.zmultiples (2 * Real.pi) :=
      QuotientAddGroup.leftRel_apply.mp hab
    rcases hdiff with ⟨n, hn⟩
    have hb : b = a + n • (2 * Real.pi) := by linarith [hn]
    rw [hb, sl2RotZ_add, map_mul, rhoLorentz_sl2RotZ_zsmul_two_pi n, mul_one]
  continuous_toFun :=
    Continuous.quotient_lift (rhoLorentz.continuous.comp continuous_sl2RotZ) _

/-- The loop `ζ` at the angle `θ` is the image under `ρ` of `sl2RotZ θ`. -/
theorem s1LoopLorentz_coe (θ : ℝ) :
    s1LoopLorentz (θ : AddCircle (2 * Real.pi)) = rhoLorentz (sl2RotZ θ) := by
  rfl

/-! #### Two inequivalent spinor structures on `ℝ³ × S¹` -/

/-- The base manifold `ℝ³ × S¹` of Subsection 14.1, with `S¹ = ℝ / 2πℤ`. -/
abbrev R3ProdS1 : Type := (Fin 3 → ℝ) × AddCircle (2 * Real.pi)

private lemma locallyPathConnectedSpace_addCircle_two_pi :
    LocallyPathConnectedSpace (AddCircle (2 * Real.pi)) :=
  (isQuotientMap_quotient_mk' (X := ℝ)).locallyPathConnectedSpace

/-- The trivial spinor structure on the trivial `SO₀(1, 3)`-bundle over `ℝ³ × S¹`
(Subsection 14.1). -/
def s1TrivialLorentzSpinorStructure :
    ConnectedSpinorStructure rhoLorentz (Bundle.Trivial R3ProdS1 LorentzSO0) where
  toSpinorStructure := trivialSpinorStructure rhoLorentz
  pathConnected := pathConnectedSpace_trivial _ _
  locallyPathConnected :=
    have := locallyPathConnectedSpace_addCircle_two_pi
    locallyPathConnectedSpace_trivial _ _

/-- The twisted spinor structure on the trivial `SO₀(1, 3)`-bundle over `ℝ³ × S¹`, with spinor
map `u((x, θ), g̃) = ((x, θ), ζ(θ) ρ(g̃))` for the loop `ζ = s1LoopLorentz`
(Subsection 14.1). -/
def s1TwistedLorentzSpinorStructure :
    ConnectedSpinorStructure rhoLorentz (Bundle.Trivial R3ProdS1 LorentzSO0) where
  toSpinorStructure :=
    { Q := Bundle.Trivial R3ProdS1 (Matrix.SpecialLinearGroup (Fin 2) ℂ)
      topTotal := Bundle.Trivial.topologicalSpace R3ProdS1 (Matrix.SpecialLinearGroup (Fin 2) ℂ)
      topFiber := inferInstance
      fiberBundle := inferInstance
      mulAction := inferInstance
      principalBundle := inferInstance
      u m g := s1LoopLorentz m.snd * rhoLorentz g
      continuous_u :=
        (Bundle.Trivial.homeomorphProd R3ProdS1 LorentzSO0).symm.continuous.comp
          ((continuous_fst.prodMk
            ((s1LoopLorentz.continuous.comp (continuous_snd.comp continuous_fst)).mul
              (rhoLorentz.continuous.comp continuous_snd))).comp
            (Bundle.Trivial.homeomorphProd R3ProdS1
              (Matrix.SpecialLinearGroup (Fin 2) ℂ)).continuous)
      equivariant m x g := by
        -- Unfold right multiplication in the trivial bundle fiber.
        change s1LoopLorentz m.snd * rhoLorentz (x * g) =
          (s1LoopLorentz m.snd * rhoLorentz x) * rhoLorentz g
        rw [map_mul, mul_assoc] }
  pathConnected := s1TrivialLorentzSpinorStructure.pathConnected
  locallyPathConnected := s1TrivialLorentzSpinorStructure.locallyPathConnected

/-- The loop `ζ` of rotations about the `z` axis does not lift to a loop in `SL(2, ℂ)`: its lift
starting at `1` is the path `sl2RotZ`, which ends at `-1`. -/
private theorem not_exists_lift_s1LoopLorentz
    (f : AddCircle (2 * Real.pi) → Matrix.SpecialLinearGroup (Fin 2) ℂ) (hf : Continuous f)
    (hf_rho : ∀ θ, rhoLorentz (f θ) = s1LoopLorentz θ) : False := by
  -- Normalise the lift to start at `1`, and regard it as a path `ℝ → SL(2, ℂ)`.
  let lift : ℝ → Matrix.SpecialLinearGroup (Fin 2) ℂ :=
    fun t ↦ f (t : AddCircle (2 * Real.pi)) * (f ((0 : ℝ) : AddCircle (2 * Real.pi)))⁻¹
  have hlift_cont : Continuous lift := (hf.comp continuous_quotient_mk').mul continuous_const
  have h0 : rhoLorentz (f ((0 : ℝ) : AddCircle (2 * Real.pi))) = 1 := by
    rw [hf_rho, s1LoopLorentz_coe, sl2RotZ_zero, map_one]
  -- Both `lift` and `sl2RotZ` are lifts of `ζ` starting at `1`, so they agree.
  have hcomp : rhoLorentz ∘ lift = rhoLorentz ∘ sl2RotZ := by
    funext t
    simp only [Function.comp_apply, lift, map_mul, map_inv, h0, inv_one, mul_one]
    rw [hf_rho, s1LoopLorentz_coe]
  have hstart : lift 0 = sl2RotZ 0 := by
    simp [lift, sl2RotZ_zero]
  have heq := rhoLorentz_isCoveringMap.eq_of_comp_eq hlift_cont continuous_sl2RotZ hcomp 0 hstart
  -- At `t = 2π` the loop `lift` is back at `1`, while `sl2RotZ` has reached `-1`.
  have hcoe : ((2 * Real.pi : ℝ) : AddCircle (2 * Real.pi)) =
      ((0 : ℝ) : AddCircle (2 * Real.pi)) := by
    simp
  have h2pi := congrFun heq (2 * Real.pi)
  simp only [lift, hcoe, mul_inv_cancel, sl2RotZ_two_pi] at h2pi
  have h00 := congrFun (congrFun (congrArg Subtype.val h2pi) 0) 0
  simp only [Matrix.SpecialLinearGroup.coe_one, Matrix.SpecialLinearGroup.coe_neg,
    Matrix.one_apply_eq, Matrix.neg_apply] at h00
  norm_num at h00

/-- The trivial and the twisted spinor structures on the trivial `SO₀(1, 3)`-bundle over
`ℝ³ × S¹` are not equivalent (Subsection 14.1). An equivalence `a` between them would send the
section `θ ↦ ((0, θ), 1)` to a loop in `SL(2, ℂ)` lifting the inverse of the loop `ζ`, and `ζ`
has no such lift. -/
theorem s1Trivial_not_equiv_s1Twisted :
    ¬ Nonempty (s1TrivialLorentzSpinorStructure.Equiv
      s1TwistedLorentzSpinorStructure.toSpinorStructure) := by
  rintro ⟨e⟩
  let triv := Bundle.Trivial.homeomorphProd R3ProdS1 (Matrix.SpecialLinearGroup (Fin 2) ℂ)
  -- The section `θ ↦ ((0, θ), 1)` of the trivial spinor bundle, and its image under `a`.
  let qOf : AddCircle (2 * Real.pi) →
      TotalSpace (Matrix.SpecialLinearGroup (Fin 2) ℂ) s1TrivialLorentzSpinorStructure.Q :=
    fun θ ↦ ⟨(0, θ), (1 : Matrix.SpecialLinearGroup (Fin 2) ℂ)⟩
  let f : AddCircle (2 * Real.pi) → Matrix.SpecialLinearGroup (Fin 2) ℂ :=
    fun θ ↦ (e.toHomeomorph (qOf θ)).snd
  have hqOf : Continuous qOf :=
    triv.symm.continuous.comp ((continuous_const.prodMk continuous_id).prodMk continuous_const)
  have hf : Continuous f :=
    (continuous_snd.comp triv.continuous).comp (e.toHomeomorph.continuous.comp hqOf)
  -- The condition `u' ∘ a = u` reads `ζ(θ) ρ(f θ) = 1`.
  have hf_rho : ∀ θ, rhoLorentz (f θ)⁻¹ = s1LoopLorentz θ := by
    intro θ
    have hproj : (e.toHomeomorph (qOf θ)).proj.snd = θ := congrArg Prod.snd (e.proj_eq (qOf θ))
    have hu : s1LoopLorentz (e.toHomeomorph (qOf θ)).proj.snd * rhoLorentz (f θ) =
        rhoLorentz (1 : Matrix.SpecialLinearGroup (Fin 2) ℂ) :=
      eq_of_heq ((TotalSpace.mk.injEq _ _ _ _).mp (congrFun e.comp_u (qOf θ))).right
    rw [hproj, map_one] at hu
    rw [map_inv]
    exact (eq_inv_of_mul_eq_one_left hu).symm
  exact not_exists_lift_s1LoopLorentz (fun θ ↦ (f θ)⁻¹) hf.inv hf_rho

end NonVacuity

end Papers.arxiv_math_ph_0106007
