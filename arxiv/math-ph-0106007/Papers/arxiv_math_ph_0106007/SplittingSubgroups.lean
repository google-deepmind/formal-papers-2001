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

public import Mathlib.GroupTheory.Subgroup.Center
public import Papers.arxiv_math_ph_0106007.Notation
public import TauCeti.AlgebraicTopology.Cohomology.UniversalCoefficient
public import TauCeti.AlgebraicTopology.Homotopy.Hurewicz.One.Basic

import TauCeti.AlgebraicTopology.Singular.Reduced

/-!
# Splitting subgroups and `Hom(π₁(M), π₁(G)) ≃ H¹(M; π₁(G))`

This module contains the group theory and the cohomological identification behind the
Classification Theorem of Section 7 of `arXiv:math-ph/0106007v2`. Nothing here mentions
bundles: the thesis applies it with `Γ = π₁(P)`, `J = i_*(π₁(G))` (central by Lemma 7.6) and
`K = u_*(π₁(Q))` for a spinor structure `u : Q → P`.

## Main declarations

* `IsSplittingSubgroup J K`: the subgroup `K ≤ Γ` is a complement of `J`, that is,
  `K ⊓ J = ⊥` and `K ⊔ J = ⊤`. When `J` is central this says `Γ = K × J`, the conclusion of
  Proposition 7.8.
* `IsSplittingSubgroup.centralFactor`: for central `J` with complement `K`, the homomorphism
  `Γ → J` sending `g` to the unique `i ∈ J` with `g * i ∈ K`.
* `splittingSubgroupsEquivMonoidHom` (**Lemma 7.13**): given one complement `K₀` of a central
  subgroup `J`, the complements of `J` are in bijection with `Hom(K₀, J)`. The complement
  attached to `φ` is `{k * φ k | k ∈ K₀}`, exactly as in the thesis; in the thesis
  `K₀ ≅ π₁(M)` and `J ≅ π₁(G)`, which gives `Hom(π₁(M), π₁(G))`.
* `homFundamentalGroupEquivCohomology` (**Lemma 7.16**, and with `A = ℤ₂`
  **Proposition 7.15**): for a path-connected space `M` and an abelian group `A`,
  `Hom(π₁(M, m₀), A) ≃ H¹(M; A)`, by the Hurewicz isomorphism and the Universal Coefficient
  Theorem.
-/

public section

noncomputable section

open CategoryTheory

namespace Papers.arxiv_math_ph_0106007

/-! ### Lemma 7.13: complements of a central subgroup -/

/-- The subgroup `K` is a complement of the subgroup `J`: they meet trivially and together
generate `Γ`. In the thesis `J = i_*(π₁(G))` is central in `Γ = π₁(P)`, and then this says
that `Γ` is the internal direct product `K × J`. -/
@[expose] def IsSplittingSubgroup {Γ : Type*} [Group Γ] (J K : Subgroup Γ) : Prop :=
  Disjoint K J ∧ K ⊔ J = ⊤

namespace IsSplittingSubgroup

variable {Γ : Type*} [Group Γ] {J K : Subgroup Γ}

/-- If `K` is a complement of the central subgroup `J`, every `g` can be moved into `K` by
multiplying with a unique element of `J`. -/
theorem existsUnique_mul_mem (hJ : J ≤ Subgroup.center Γ) (hK : IsSplittingSubgroup J K)
    (g : Γ) : ∃! i : J, g * i.val ∈ K := by
  have : J.Normal := Subgroup.normal_of_le_center hJ
  -- Existence: write `g = k * i` with `k ∈ K`, `i ∈ J`; then `g * i⁻¹ = k`.
  obtain ⟨k, hk, i, hi, rfl⟩ :=
    Subgroup.mem_sup_of_normal_right.mp (hK.right.symm ▸ Subgroup.mem_top g)
  refine ⟨⟨i⁻¹, J.inv_mem hi⟩, by simpa using hk, ?_⟩
  -- Uniqueness: if `k * i * j ∈ K` then `i * j ∈ K ⊓ J = ⊥`.
  rintro ⟨j, hj⟩ hkj
  have hijK : i * j ∈ K := by
    have := K.mul_mem (K.inv_mem hk) hkj
    rwa [mul_assoc, inv_mul_cancel_left] at this
  have hij : i * j = 1 := Subgroup.disjoint_def.mp hK.left hijK (J.mul_mem hi hj)
  exact Subtype.ext (eq_inv_of_mul_eq_one_right hij)

/-- For a complement `K` of the central subgroup `J`, the homomorphism `Γ → J` sending `g` to
the unique `i ∈ J` with `g * i ∈ K`. Under `Γ = K × J` it is `(k, i) ↦ i⁻¹`. -/
def centralFactor (hJ : J ≤ Subgroup.center Γ) (hK : IsSplittingSubgroup J K) : Γ →* J where
  toFun g := (hK.existsUnique_mul_mem hJ g).choose
  map_one' := ((hK.existsUnique_mul_mem hJ 1).choose_spec.right 1 (by simp)).symm
  map_mul' a b := by
    have ha := (hK.existsUnique_mul_mem hJ a).choose_spec.left
    have hb := (hK.existsUnique_mul_mem hJ b).choose_spec.left
    set ia := (hK.existsUnique_mul_mem hJ a).choose
    set ib := (hK.existsUnique_mul_mem hJ b).choose
    refine ((hK.existsUnique_mul_mem hJ (a * b)).choose_spec.right (ia * ib)
      (?_ : a * b * (ia * ib : J).val ∈ K)).symm
    -- `a * b * (ia * ib) = (a * ia) * (b * ib)` because `ia` is central.
    have hcomm : b * ia.val = ia.val * b := Subgroup.mem_center_iff.mp (hJ ia.property) b
    have : a * b * (ia * ib : J).val = a * ia.val * (b * ib.val) := by
      rw [Subgroup.coe_mul, mul_assoc a, ← mul_assoc b, hcomm]
      group
    rw [this]
    exact K.mul_mem ha hb

theorem mul_centralFactor_mem (hJ : J ≤ Subgroup.center Γ) (hK : IsSplittingSubgroup J K)
    (g : Γ) : g * (hK.centralFactor hJ g).val ∈ K :=
  (hK.existsUnique_mul_mem hJ g).choose_spec.left

theorem centralFactor_eq (hJ : J ≤ Subgroup.center Γ) (hK : IsSplittingSubgroup J K)
    {g : Γ} {i : J} (h : g * i.val ∈ K) : hK.centralFactor hJ g = i :=
  ((hK.existsUnique_mul_mem hJ g).choose_spec.right i h).symm

end IsSplittingSubgroup

section Graph

variable {Γ : Type*} [Group Γ] {J K₀ : Subgroup Γ}

/-- For `φ : K₀ →* J` with `J` central, the homomorphism `K₀ → Γ`, `k ↦ k * φ k`. Its range is
the subgroup `L` attached to `φ` in the proof of Lemma 7.13. -/
private def graphHom (hJ : J ≤ Subgroup.center Γ) (φ : K₀ →* J) : K₀ →* Γ where
  toFun k := k.val * (φ k).val
  map_one' := by simp
  map_mul' a b := by
    have hcomm : b.val * (φ a).val = (φ a).val * b.val :=
      Subgroup.mem_center_iff.mp (hJ (φ a).property) b.val
    rw [map_mul, Subgroup.coe_mul, Subgroup.coe_mul, mul_assoc a.val, ← mul_assoc b.val, hcomm]
    group

/-- First half of Lemma 7.13: if `K₀` is a complement of the central subgroup `J` and
`φ : K₀ →* J`, then `{k * φ k | k ∈ K₀}` is again a complement of `J`. -/
private lemma isSplittingSubgroup_range_graphHom (hJ : J ≤ Subgroup.center Γ)
    (hK₀ : IsSplittingSubgroup J K₀) (φ : K₀ →* J) :
    IsSplittingSubgroup J (graphHom hJ φ).range := by
  constructor
  · -- If `k * φ k ∈ J` then `k ∈ K₀ ⊓ J = ⊥`.
    rw [Subgroup.disjoint_def]
    rintro _ ⟨k, rfl⟩ hi
    have hkJ : k.val ∈ J := by
      have := J.mul_mem hi (J.inv_mem (φ k).property)
      rwa [show graphHom hJ φ k = k.val * (φ k).val from rfl, mul_inv_cancel_right] at this
    have hk : k = 1 := Subtype.ext (Subgroup.disjoint_def.mp hK₀.left k.property hkJ)
    rw [hk, map_one]
  · -- Any `g` is `k * i⁻¹ = (k * φ k) * ((φ k)⁻¹ * i⁻¹)` with `k ∈ K₀` and `i ∈ J`.
    rw [eq_top_iff]
    intro g _
    set i := hK₀.centralFactor hJ g
    let k : K₀ := ⟨g * i.val, hK₀.mul_centralFactor_mem hJ g⟩
    have hg : g = graphHom hJ φ k * ((φ k).val⁻¹ * i.val⁻¹) := by
      rw [show graphHom hJ φ k = g * i.val * (φ k).val from rfl]
      group
    rw [hg]
    exact Subgroup.mul_mem _ (Subgroup.mem_sup_left ⟨k, rfl⟩)
      (Subgroup.mem_sup_right (J.mul_mem (J.inv_mem (φ k).property) (J.inv_mem i.property)))

end Graph

/-- **Lemma 7.13**: let `J` be a central subgroup of `Γ` with a complement `K₀`. Then the
complements `K` of `J` are in bijection with the homomorphisms `φ : K₀ →* J`: the complement
attached to `φ` is `{k * φ k | k ∈ K₀}`, and conversely `φ k` is the unique element of `J`
with `k * φ k ∈ K`.

In the thesis `Γ = π₁(P)`, `J = i_*(π₁(G)) ≅ π₁(G)` and `K₀ ≅ π₁(M)`, so the complements
correspond to `Hom(π₁(M), π₁(G))`. -/
def splittingSubgroupsEquivMonoidHom {Γ : Type*} [Group Γ] {J : Subgroup Γ}
    (hJ_center : J ≤ Subgroup.center Γ) {K₀ : Subgroup Γ} (hK₀ : IsSplittingSubgroup J K₀) :
    {K : Subgroup Γ // IsSplittingSubgroup J K} ≃ (K₀ →* J) where
  toFun K := (K.property.centralFactor hJ_center).comp K₀.subtype
  invFun φ := ⟨(graphHom hJ_center φ).range, isSplittingSubgroup_range_graphHom hJ_center hK₀ φ⟩
  left_inv := by
    rintro ⟨K, hK⟩
    apply Subtype.ext
    ext g
    constructor
    · rintro ⟨k, rfl⟩
      exact hK.mul_centralFactor_mem hJ_center k.val
    · -- For `g ∈ K`, take `k = g * i ∈ K₀`; then `g = k * i⁻¹` and `i⁻¹` is the factor of `k`.
      intro hg
      set i := hK₀.centralFactor hJ_center g
      let k : K₀ := ⟨g * i.val, hK₀.mul_centralFactor_mem hJ_center g⟩
      have hki : k.val * (i⁻¹ : J).val = g := by simp [k]
      have hφ : hK.centralFactor hJ_center k.val = i⁻¹ :=
        hK.centralFactor_eq hJ_center (hki ▸ hg)
      exact ⟨k, by
        -- Unfold `graphHom` and the composite with `K₀.subtype`.
        change k.val * (hK.centralFactor hJ_center k.val).val = g
        rw [hφ, hki]⟩
  right_inv φ := by
    ext k
    exact congrArg Subtype.val
      ((isSplittingSubgroup_range_graphHom hJ_center hK₀ φ).centralFactor_eq hJ_center
        (i := φ k) ⟨k, rfl⟩)

/-- The defining property of the homomorphism `φ` attached to a complement `K` by Lemma 7.13:
`k₀ * φ k₀ ∈ K` for every `k₀ ∈ K₀`. -/
theorem mul_splittingSubgroupsEquivMonoidHom_mem {Γ : Type*} [Group Γ] {J K₀ : Subgroup Γ}
    (hJ : J ≤ Subgroup.center Γ) (hK₀ : IsSplittingSubgroup J K₀)
    (K : {K : Subgroup Γ // IsSplittingSubgroup J K}) (k₀ : K₀) :
    k₀.val * (splittingSubgroupsEquivMonoidHom hJ hK₀ K k₀).val ∈ K.val :=
  K.property.mul_centralFactor_mem hJ k₀.val

/-! ### Lemma 7.16 and Proposition 7.15: `Hom(π₁(M), A) ≃ H¹(M; A)` -/

/-- An additive map out of a `ℤ`-module is `ℤ`-linear, whatever the `ℤ`-module structures are.
This turns additive maps out of `H₁(M; ℤ)` into morphisms of `ModuleCat ℤ`. -/
private def addMonoidHomEquivModuleCatHom (H : ModuleCat.{0} ℤ) (A : Type) [AddCommGroup A] :
    (H →+ A) ≃ (H ⟶ ModuleCat.of ℤ A) where
  toFun g := ModuleCat.ofHom
    { toFun := g
      map_add' := map_add g
      map_smul' := fun n x ↦ by simpa using map_intCast_smul g ℤ ℤ n x }
  invFun h := h.hom.toAddMonoidHom
  left_inv _ := rfl
  right_inv _ := rfl

/-- **Lemma 7.16**: for a path-connected space `M` with basepoint `m₀` and an abelian group
`A`, the homomorphisms `π₁(M, m₀) → A` correspond naturally to the elements of `H¹(M; A)`.
The thesis applies this with `A = π₁(G)`, which is abelian by Lemma A.1; with `A = ℤ₂` it
gives **Proposition 7.15**.

Following the thesis, the correspondence is the composite of three bijections:
`Hom(π₁(M), A) ≃ Hom(π₁(M)ᵃᵇ, A)` since `A` is abelian, `π₁(M)ᵃᵇ ≃ H₁(M; ℤ)` (Hurewicz), and
`H¹(M; A) ≃ Hom(H₁(M; ℤ), A)` (Universal Coefficient Theorem, where the `Ext` term vanishes
because `H₀(M; ℤ)` is free).

Here `A` is written additively and `M` is an object of `TopCat`, so the codomain is the
cohomology group written `H¹(M; A)` elsewhere in this formalization. -/
def homFundamentalGroupEquivCohomology (M : TopCat.{0}) [PathConnectedSpace M] (m₀ : M)
    (A : Type) [AddCommGroup A] :
    (π₁(M, m₀) →* Multiplicative A) ≃
      M.singularCohomology (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ A) 1 := by
  let H₁ := ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
    (ModuleCat.of ℤ ℤ)).obj M
  -- Step 1: a homomorphism to an abelian group factors through the abelianization.
  let e₁ : (π₁(M, m₀) →* Multiplicative A) ≃
      (Additive (Group.Abelianization π₁(M, m₀)) →+ A) :=
    Group.Abelianization.lift.trans MonoidHom.toAdditive
  -- Step 2: the Hurewicz isomorphism `π₁(M, m₀)ᵃᵇ ≃ H₁(M; ℤ)`.
  let hurewicz : Additive (Group.Abelianization π₁(M, m₀)) ≃+ H₁ :=
    TauCeti.HurewiczOne.hurewiczHomologyAddEquiv m₀
  let e₂ : (Additive (Group.Abelianization π₁(M, m₀)) →+ A) ≃ (H₁ ⟶ ModuleCat.of ℤ A) :=
    hurewicz.addMonoidHomCongrLeftEquiv.trans (addMonoidHomEquivModuleCatHom H₁ A)
  -- Step 3: the Universal Coefficient Theorem in degree 1; `H₀(M; ℤ)` is projective.
  have hproj : ∀ j < 1,
      Projective (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) j).obj
        (ModuleCat.of ℤ ℤ)).obj M) := by
    intro j hj
    obtain rfl : j = 0 := Nat.lt_one_iff.mp hj
    infer_instance
  let e₃ : M.singularCohomology (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ A) 1 ≃
      (H₁ ⟶ ModuleCat.of ℤ A) :=
    Equiv.ofBijective _
      (M.singularKronecker_bijective_of_projective_homology_lt (R := ModuleCat.of ℤ ℤ)
        (M := ModuleCat.of ℤ A) 1 hproj)
  exact (e₁.trans e₂).trans e₃.symm

end Papers.arxiv_math_ph_0106007
