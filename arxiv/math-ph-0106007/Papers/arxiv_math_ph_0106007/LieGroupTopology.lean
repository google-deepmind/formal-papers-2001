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

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.ZMod.Defs
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import Papers.arxiv_math_ph_0106007.LorentzCovering
public import Papers.arxiv_math_ph_0106007.Notation
public import TauCeti.AlgebraicTopology.FundamentalGroup.TopologicalMonoid
public import TauCeti.Analysis.Matrix.Cartan
public import TauCeti.Analysis.Matrix.Polar.SpecialLinear

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Topology.Covering.Quotient
import TauCeti.AlgebraicTopology.UniversalCover.Group
import TauCeti.AlgebraicTopology.UniversalCover.SemilocallySimplyConnected
import TauCeti.Topology.Algebra.Matrix.SpecialLinearGroup

/-!
# Fundamental groups and maximal compact subgroups of matrix groups

This module formalizes Appendices A and B of `arXiv:math-ph/0106007v2`, which supply the
computation `π₁(SO₀(1, 3)) = ℤ₂` used in Proposition 7.15 and the homotopy equivalences used
in the Corollary of Section 8.

## Appendix A: the fundamental group of `SO₀(p, q)`

* **Lemma A.1** (`fundamentalGroup_topologicalGroup_comm`,
  `fundamentalGroup_pointwise_mul_eq_concat`): for loops `a`, `b` in a topological group,
  `[a ⋆ b] = [a b] = [b ⋆ a]`, where `a b` is the pointwise product. In particular `π₁(G, 1)`
  is abelian.
* **First Corollary of Appendix A.1** (`rhoSU2`, `rhoSU2_surjective`, `rhoSU2_ker`,
  `rhoSU2_isCoveringMap`, `rhoSU2_fiber_card`): the covering map `ρ` of Proposition 11.1
  restricts to a two-to-one covering homomorphism `SU(2) → SO(3)`.
* **Second Corollary of Appendix A.1** (`fundamentalGroupSO3MulEquiv`): `π₁(SO(3)) ≃ ℤ₂`.
* **Appendix A.3** (`fundamentalGroupLorentzSO0MulEquiv`): `SL(2, ℂ)` is the universal cover
  of `SO₀(1, 3)`, and `π₁(SO₀(1, 3)) ≃ ℤ₂`.

The thesis obtains `π₁(SO₀(1, 3))` from the general table of Appendix A.2, which is not
formalized. Here both isomorphisms come directly from the double covers: the kernel of a
covering homomorphism out of a simply connected group is the fundamental group of the base.

## Appendix B: maximal compact subgroups

* **Proposition B.1** (`slComplexCartanHomeomorph`, `slRealCartanHomeomorph`): the Cartan
  decompositions `SU(n) × 𝔭 ≃ₜ SL(n, ℂ)` and `SO(n) × 𝔯 ≃ₜ SL(n, ℝ)`, where `𝔭` and `𝔯` are the
  trace-free Hermitian and symmetric matrices.
* The consequences drawn after it (`suHomotopyEquivSLComplex`, `soHomotopyEquivSLReal`,
  `GLPos`, `slRealProdPosHomeomorphGLPos`): `SL(n, ℂ) ≃ₕ SU(n)`, `SL(n, ℝ) ≃ₕ SO(n)`, and
  `GL⁺(n, ℝ) ≅ SL(n, ℝ) × ℝ⁺`.

The module also records the topological facts about `SU(2)`, `SL(2, ℂ)`, `SO(3)` and
`SO₀(1, 3)` (local path-connectedness, path-connectedness) that later modules need as
instances.
-/

public section

noncomputable section

open Matrix Complex Topology Filter
open scoped Matrix ComplexOrder unitInterval

namespace Papers.arxiv_math_ph_0106007

/-! ### Appendix A: fundamental groups of topological groups, `SO(3)` and `SO₀(1, 3)` -/

/-- **Lemma A.1**, consequence: `[a ⋆ b] = [b ⋆ a]` for loops `a`, `b` in a topological group
`G`, that is, `π₁(G, 1)` is abelian. (TauCeti provides this as a `CommGroup` instance, proved
by the same Eckmann-Hilton argument as in the thesis.) -/
theorem fundamentalGroup_topologicalGroup_comm {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (a b : π₁(G, 1)) :
    a * b = b * a :=
  mul_comm a b

/-- **Lemma A.1**: `[a b] = [a ⋆ b]` in `π₁(G, 1)`, where `a b` is the pointwise product
`t ↦ a(t) b(t)` of two loops and `⋆` is concatenation. -/
theorem fundamentalGroup_pointwise_mul_eq_concat {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (a b : π₁(G, 1)) :
    (.of (((Path.Homotopic.prod a.asHom b.asHom).map
      ⟨fun x : G × G ↦ x.fst * x.snd, continuous_mul⟩).cast (mul_one 1).symm (mul_one 1).symm) :
      π₁(G, 1)) = a * b :=
  FundamentalGroup.cast_map_prod_mul a b

/-- The central element `-1 ∈ SU(2)`, the nontrivial element of the kernel of `SU(2) → SO(3)`. -/
def negOneSU2 : Matrix.specialUnitaryGroup (Fin 2) ℂ :=
  ⟨-1, by
    rw [Matrix.mem_specialUnitaryGroup_iff]
    refine ⟨Matrix.mem_unitaryGroup_iff.mpr (by simp), ?_⟩
    simp [Matrix.det_fin_two]⟩

private lemma negOneSU2_ne_one : negOneSU2 ≠ 1 := by
  intro h
  have h00 := congrFun (congrFun (congrArg Subtype.val h) 0) 0
  simp only [negOneSU2, Matrix.neg_apply, Matrix.one_apply_eq, Submonoid.coe_one] at h00
  norm_num at h00

/-- For `U ∈ SU(2)`, the Lorentz transformation `ρ(U)` fixes the time axis: its first column
is `(1, 0, 0, 0)`. -/
private lemma su2_col0 (U : Matrix.specialUnitaryGroup (Fin 2) ℂ) (k : Fin 4) :
    rhoMatrix (su2ToSL2 U) k 0 = if k = 0 then 1 else 0 := by
  have hW : U.val * U.valᴴ = 1 :=
    Matrix.mem_unitaryGroup_iff.mp (Matrix.mem_specialUnitaryGroup_iff.mp U.property).left
  have hact : (rhoMatrix (su2ToSL2 U)).mulVec (Pi.single 0 1) = Pi.single 0 1 := by
    rw [rhoMatrix_mulVec]
    apply iota.injective
    ext r s
    have h1 : (iota (rhoLin (su2ToSL2 U) (Pi.single 0 1))).val =
        U.val * (iota (Pi.single 0 1)).val * U.valᴴ := by
      simp only [rhoLin, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply,
        sl2ActionHerm2, LinearMap.coe_mk, AddHom.coe_mk, su2ToSL2]
      rfl
    have h0 : (iota (Pi.single 0 1)).val =
        (Real.sqrt 2 : ℂ)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      ext r' s'; fin_cases r' <;> fin_cases s' <;> simp [iota, iotaFun]
    rw [h1, h0, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hW]
  have hk := congrFun hact k
  simpa [Matrix.mulVec_single, Pi.single_apply] using hk

/-- For `U ∈ SU(2)`, the first row of `ρ(U)` is `(1, 0, 0, 0)`. -/
private lemma su2_row0 (U : Matrix.specialUnitaryGroup (Fin 2) ℂ) (k : Fin 4) :
    rhoMatrix (su2ToSL2 U) 0 k = if k = 0 then 1 else 0 := by
  by_cases hk : k = 0
  · subst hk; simpa using su2_col0 U 0
  · have h0k := congrFun (congrFun (rhoMatrix_mem_eta (su2ToSL2 U)) 0) k
    simp only [Matrix.mul_apply, Matrix.transpose_apply, etaMatrix, Matrix.diagonal_apply,
      Fin.sum_univ_succ, Fin.sum_univ_zero, etaDiag, su2_col0] at h0k
    fin_cases k
    · exact (hk rfl).elim
    · norm_num at h0k; simpa using h0k
    · norm_num at h0k; simpa using h0k
    · norm_num at h0k; simpa using h0k

/-- For `U ∈ SU(2)`, the Lorentz matrix `ρ(U)` is `diag(1, R)` (`su2_row0`, `su2_col0`), and
its spatial block `R` lies in `SO(3)`. -/
private lemma rhoMatrix_su2_spatialBlock_mem (U : Matrix.specialUnitaryGroup (Fin 2) ℂ) :
    (Matrix.of fun i j : Fin 3 ↦ rhoMatrix (su2ToSL2 U) i.succ j.succ) ∈
      Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  rw [Matrix.mem_specialOrthogonalGroup_iff]
  refine ⟨Matrix.mem_unitaryGroup_iff'.mpr ?_, ?_⟩
  · ext i j
    have hij := congrFun (congrFun (rhoMatrix_mem_eta (su2ToSL2 U)) i.succ) j.succ
    simp only [Matrix.mul_apply, Matrix.transpose_apply, etaMatrix, Matrix.diagonal_apply,
      Fin.sum_univ_succ, Fin.sum_univ_zero, etaDiag, su2_row0] at hij
    have h0i : i.succ ≠ 0 := Fin.succ_ne_zero i
    have h0j : j.succ ≠ 0 := Fin.succ_ne_zero j
    simp only [h0i, h0j, ↓reduceIte, mul_zero, zero_mul, zero_add] at hij
    have hdiag : (if i.succ = j.succ then (if (i.succ : ℕ) < 1 then (1 : ℝ) else -1) else 0) =
        -(if i = j then (1 : ℝ) else 0) := by
      by_cases h : i = j
      · subst h; simp
      · simp [h, Fin.succ_inj]
    rw [hdiag] at hij
    simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_apply, star_trivial, Fin.sum_univ_three, Matrix.one_apply,
      Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
    -- Simplify `Fin.succ 2 = 3` in the 3-term spatial dot product.
    change rhoMatrix (su2ToSL2 U) 1 i.succ * rhoMatrix (su2ToSL2 U) 1 j.succ +
        rhoMatrix (su2ToSL2 U) 2 i.succ * rhoMatrix (su2ToSL2 U) 2 j.succ +
        rhoMatrix (su2ToSL2 U) 3 i.succ * rhoMatrix (su2ToSL2 U) 3 j.succ =
      if i = j then 1 else 0
    norm_num at hij
    linarith
  · have hdet4 := rhoMatrix_det (su2ToSL2 U)
    rw [Matrix.det_succ_column_zero] at hdet4
    simp only [Fin.sum_univ_four, su2_col0, Fin.isValue, ↓reduceIte,
      Fin.val_zero, pow_zero, one_mul] at hdet4
    norm_num at hdet4
    exact hdet4

/-- The restriction `ρ|_{SU(2)} : SU(2) → SO(3)` of the covering homomorphism
`ρ : SL(2, ℂ) → SO₀(1, 3)` of Proposition 11.1 (first Corollary of Appendix A.1): a unitary
matrix fixes the time axis, and `rhoSU2 U` is the spatial `3 × 3` block of `ρ(U)`. -/
def rhoSU2 : Matrix.specialUnitaryGroup (Fin 2) ℂ →ₜ* Matrix.specialOrthogonalGroup (Fin 3) ℝ where
  toFun U :=
    ⟨Matrix.of fun i j ↦ rhoMatrix (su2ToSL2 U) i.succ j.succ, rhoMatrix_su2_spatialBlock_mem U⟩
  map_one' := by
    ext i j
    -- Unfold `rhoSU2 1` matrix entry.
    change rhoMatrix 1 i.succ j.succ = (1 : Matrix (Fin 3) (Fin 3) ℝ) i j
    rw [rhoMatrix_one]
    simp [Matrix.one_apply, Fin.succ_inj]
  map_mul' U V := by
    ext i j
    -- Unfold `rhoSU2 (U * V)` matrix entry.
    change rhoMatrix (su2ToSL2 (U * V)) i.succ j.succ =
      ∑ k : Fin 3, rhoMatrix (su2ToSL2 U) i.succ k.succ * rhoMatrix (su2ToSL2 V) k.succ j.succ
    rw [map_mul, rhoMatrix_mul, Matrix.mul_apply, Fin.sum_univ_succ]
    simp [su2_col0 U i.succ, Fin.succ_ne_zero]
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_matrix fun i j ↦ ?_) _
    exact (continuous_apply_apply i.succ j.succ).comp
      (continuous_rhoMatrix.comp su2ToSL2.continuous)

/-- Matrix entries of `rhoSU2 U` are the lower-right `3 × 3` block of `rhoMatrix (su2ToSL2 U)`. -/
theorem rhoSU2_apply (U : Matrix.specialUnitaryGroup (Fin 2) ℂ) (i j : Fin 3) :
    (rhoSU2 U).val i j = rhoMatrix (su2ToSL2 U) i.succ j.succ := by
  rfl

/-- `ρ|_{SU(2)} : SU(2) → SO(3)` is surjective. -/
theorem rhoSU2_surjective : Function.Surjective rhoSU2 := by
  intro R
  obtain ⟨U, hU⟩ := exists_su2_rho_eq_blockSO3 R
  refine ⟨U, ?_⟩
  ext i j
  -- Unfold `rhoSU2 U` matrix entry.
  change rhoMatrix (su2ToSL2 U) i.succ j.succ = R.val i j
  rw [hU]
  fin_cases i <;> fin_cases j <;> rfl

/-- The kernel of `ρ|_{SU(2)} : SU(2) → SO(3)` is `{1, -1}`. -/
theorem rhoSU2_ker (U : Matrix.specialUnitaryGroup (Fin 2) ℂ) :
    rhoSU2 U = 1 ↔ U = 1 ∨ U = negOneSU2 := by
  constructor
  · intro h
    have hL : rhoLorentz (su2ToSL2 U) = 1 := by
      ext i j
      rw [coe_rhoLorentz]
      -- Unfold identity matrix entry on `Fin 4`.
      change rhoMatrix (su2ToSL2 U) i j = (1 : Matrix (Fin 4) (Fin 4) ℝ) i j
      refine Fin.cases ?_ (fun i' ↦ Fin.cases ?_ (fun j' ↦ ?_) j) i
      · rw [su2_row0]; simp [Matrix.one_apply, eq_comm]
      · rw [su2_col0]; simp [Fin.succ_ne_zero]
      · have hij := congrFun (congrFun (congrArg Subtype.val h) i') j'
        simpa [rhoSU2, Matrix.one_apply, Fin.succ_inj] using hij
    rcases (rhoLorentz_ker (su2ToSL2 U)).mp hL with h1 | hneg
    · left; exact Subtype.ext (congrArg (fun M : Matrix.SpecialLinearGroup (Fin 2) ℂ ↦ M.val) h1)
    · right; exact Subtype.ext (congrArg (fun M : Matrix.SpecialLinearGroup (Fin 2) ℂ ↦ M.val) hneg)
  · rintro (rfl | rfl)
    · exact map_one rhoSU2
    · ext i j
      have hneg1 : rhoLorentz (-1) = 1 := (rhoLorentz_ker (-1)).mpr (Or.inr rfl)
      have hmat : rhoMatrix (-1) = 1 := by
        rw [← coe_rhoLorentz, hneg1]
        rfl
      have hsu : su2ToSL2 negOneSU2 = -1 := by ext r c; rfl
      -- Unfold `rhoSU2 negOneSU2` matrix entry.
      change rhoMatrix (su2ToSL2 negOneSU2) i.succ j.succ = (1 : Matrix (Fin 3) (Fin 3) ℝ) i j
      rw [hsu, hmat]
      simp [Matrix.one_apply, Fin.succ_inj]

/-- **First Corollary of Appendix A.1**: the restriction `ρ|_{SU(2)} : SU(2) → SO(3)` is a
covering homomorphism. It is two-to-one by `rhoSU2_ker` and `rhoSU2_fiber_card`.

The proof: `SU(2)` is compact, so `ρ|_{SU(2)}` is a closed surjection, hence a quotient map,
and a quotient homomorphism with discrete kernel is a covering map. -/
theorem rhoSU2_isCoveringMap : IsCoveringMap rhoSU2 := by
  have : CompactSpace (Matrix.specialUnitaryGroup (Fin 2) ℂ) :=
    su2HomeomorphSphere.symm.compactSpace
  have hclosed : IsClosedMap rhoSU2 := rhoSU2.continuous.isClosedMap
  have hquot : IsQuotientMap rhoSU2 :=
    hclosed.isQuotientMap rhoSU2.continuous rhoSU2_surjective
  have hfin : (rhoSU2.toMonoidHom.ker : Set (Matrix.specialUnitaryGroup (Fin 2) ℂ)).Finite := by
    have hsub : (rhoSU2.toMonoidHom.ker : Set (Matrix.specialUnitaryGroup (Fin 2) ℂ)) =
        {1, negOneSU2} := by
      ext U
      simp [MonoidHom.mem_ker, rhoSU2_ker]
    rw [hsub]
    exact Set.toFinite _
  have hdisc : DiscreteTopology rhoSU2.toMonoidHom.ker := by
    have : Finite rhoSU2.toMonoidHom.ker := hfin.to_subtype
    infer_instance
  exact (IsQuotientMap.isQuotientCoveringMap_of_isDiscrete_ker_monoidHom
    (f := rhoSU2.toMonoidHom) hquot (isDiscrete_iff_discreteTopology.mpr hdisc)).isCoveringMap

/-- Every fibre of `ρ|_{SU(2)} : SU(2) → SO(3)` has exactly two elements. -/
theorem rhoSU2_fiber_card (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    Nat.card (rhoSU2 ⁻¹' {R}) = 2 := by
  obtain ⟨U, rfl⟩ := rhoSU2_surjective R
  have hfib : (rhoSU2 ⁻¹' {rhoSU2 U} : Set (Matrix.specialUnitaryGroup (Fin 2) ℂ)) =
      {U, negOneSU2 * U} := by
    ext V
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_insert_iff]
    constructor
    · intro h
      have hker : rhoSU2 (V * U⁻¹) = 1 := by rw [map_mul, map_inv, h, mul_inv_cancel]
      rcases (rhoSU2_ker (V * U⁻¹)).mp hker with h1 | hneg
      · left; exact mul_inv_eq_one.mp h1
      · right
        have := congrArg (· * U) hneg
        simpa [mul_assoc] using this
    · rintro (rfl | rfl)
      · rfl
      · have hneg1 : rhoSU2 negOneSU2 = 1 := (rhoSU2_ker negOneSU2).mpr (Or.inr rfl)
        rw [map_mul, hneg1, one_mul]
  have hne : U ≠ negOneSU2 * U := by
    intro h
    exact negOneSU2_ne_one (mul_eq_right.mp h.symm)
  rw [hfib, Nat.card_coe_set_eq, Set.ncard_pair hne]

/-- A subgroup `{1, u}` with `u ≠ 1` and `u² = 1` is isomorphic to `ℤ₂`. -/
private def pairKerMulEquivZMod2 {G : Type*} [Group G] (K : Subgroup G) (u : G)
    (hu : u ≠ 1) (hsq : u * u = 1) (hK : ∀ g, g ∈ K ↔ g = 1 ∨ g = u) :
    K ≃* Multiplicative (ZMod 2) := by
  classical
  exact
    { toFun := fun g ↦ if (g : G) = 1 then 1 else Multiplicative.ofAdd (1 : ZMod 2)
      invFun := fun z ↦ if Multiplicative.toAdd z = 0 then 1 else ⟨u, (hK u).mpr (Or.inr rfl)⟩
      left_inv := fun g ↦ by
        rcases (hK g.val).mp g.property with h1 | h2
        · ext; simp [h1]
        · ext; simp [h2, hu]
      right_inv := fun z ↦ by
        have hz : Multiplicative.toAdd z = 0 ∨ Multiplicative.toAdd z = 1 := by
          generalize Multiplicative.toAdd z = a
          fin_cases a
          · left; rfl
          · right; rfl
        rcases hz with h0 | h1
        · simp only [h0, ↓reduceIte, Subgroup.coe_one]
          exact Multiplicative.toAdd.injective (by simpa using h0.symm)
        · simp only [h1, one_ne_zero, ↓reduceIte, hu]
          exact Multiplicative.toAdd.injective (by simpa using h1.symm)
      map_mul' := fun a b ↦ by
        rcases (hK a.val).mp a.property with ha | ha <;>
          rcases (hK b.val).mp b.property with hb | hb
        · simp [ha, hb]
        · simp [ha, hb, hu]
        · simp [ha, hb, hu]
        · simp only [Subgroup.coe_mul, ha, hb, hsq, ↓reduceIte, hu]
          rw [← ofAdd_add]
          decide }

/-- `SU(2)` is locally path-connected, being homeomorphic to the manifold `S³`. -/
instance locallyPathConnectedSpace_SU2 :
    LocallyPathConnectedSpace (Matrix.specialUnitaryGroup (Fin 2) ℂ) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℂ (Fin 2)) = 3 + 1) :=
    ⟨by rw [finrank_real_of_complex, finrank_euclideanSpace_fin]⟩
  have : LocallyPathConnectedSpace (Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) _
  exact su2HomeomorphSphere.symm.locallyPathConnectedSpace

/-- The trace-free Hermitian `2 × 2` matrices are homeomorphic to `ℝ³`, by
`(a, b, c) ↦ !![a, b + c i; b - c i, -a]`. -/
private def tracelessSelfAdjointHomeomorph :
    {X : selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ) //
      Matrix.trace (X : Matrix (Fin 2) (Fin 2) ℂ) = 0} ≃ₜ (Fin 3 → ℝ) where
  toFun X := ![(X.val.val 0 0).re, (X.val.val 0 1).re, (X.val.val 0 1).im]
  invFun v :=
    ⟨⟨!![(v 0 : ℂ), (v 1 : ℂ) + (v 2 : ℂ) * Complex.I;
         (v 1 : ℂ) - (v 2 : ℂ) * Complex.I, -(v 0 : ℂ)], by
      -- Unfold `selfAdjoint` membership via conjugate transpose.
      change (!![(v 0 : ℂ), (v 1 : ℂ) + (v 2 : ℂ) * Complex.I;
                (v 1 : ℂ) - (v 2 : ℂ) * Complex.I, -(v 0 : ℂ)])ᴴ = _
      ext i j; fin_cases i <;> fin_cases j <;> simp [sub_eq_add_neg]⟩, by
      simp [Matrix.trace, Fin.sum_univ_two]⟩
  left_inv X := by
    have hH : X.val.valᴴ = X.val.val := X.val.property
    have htr : X.val.val 0 0 + X.val.val 1 1 = 0 := by
      simpa [Matrix.trace, Fin.sum_univ_two] using X.property
    have h00_im : (X.val.val 0 0).im = 0 := by
      have h := congrArg Complex.im (congrFun (congrFun hH 0) 0)
      simp only [Matrix.conjTranspose_apply, star_def, Complex.conj_im] at h
      linarith
    have h00 : ((X.val.val 0 0).re : ℂ) = X.val.val 0 0 := Complex.ext rfl (by simp [h00_im])
    have h11 : -((X.val.val 0 0).re : ℂ) = X.val.val 1 1 := by
      rw [h00]
      exact (eq_neg_of_add_eq_zero_right htr).symm
    have h01 : ((X.val.val 0 1).re : ℂ) + ((X.val.val 0 1).im : ℂ) * Complex.I = X.val.val 0 1 :=
      Complex.re_add_im _
    have h10 : ((X.val.val 0 1).re : ℂ) - ((X.val.val 0 1).im : ℂ) * Complex.I = X.val.val 1 0 := by
      have h := (congrFun (congrFun hH 1) 0).symm
      rw [Matrix.conjTranspose_apply] at h
      rw [h]
      apply Complex.ext <;> simp
    apply Subtype.ext; apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j
    · exact h00
    · exact h01
    · exact h10
    · exact h11
  right_inv v := by
    ext k; fin_cases k <;> simp
  continuous_toFun := by
    refine continuous_pi fun k ↦ ?_
    have hM : Continuous fun X : {X : selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ) //
        Matrix.trace (X : Matrix (Fin 2) (Fin 2) ℂ) = 0} ↦ X.val.val :=
      continuous_subtype_val.comp continuous_subtype_val
    fin_cases k
    · exact Complex.continuous_re.comp ((continuous_apply_apply 0 0).comp hM)
    · exact Complex.continuous_re.comp ((continuous_apply_apply 0 1).comp hM)
    · exact Complex.continuous_im.comp ((continuous_apply_apply 0 1).comp hM)
  continuous_invFun := by
    refine Continuous.subtype_mk (Continuous.subtype_mk (continuous_matrix fun i j ↦ ?_) _) _
    have hc : ∀ k : Fin 3, Continuous fun v : Fin 3 → ℝ ↦ (v k : ℂ) := fun k ↦
      Complex.continuous_ofReal.comp (continuous_apply k)
    fin_cases i <;> fin_cases j
    · exact hc 0
    · exact (hc 1).add ((hc 2).mul continuous_const)
    · exact (hc 1).sub ((hc 2).mul continuous_const)
    · exact (hc 0).neg

/-- `SL(2, ℂ)` is locally path-connected, by the homeomorphism `SU(2) × 𝔭 ≃ₜ SL(2, ℂ)` of
Proposition B.1 with `𝔭 ≅ ℝ³`. -/
instance locallyPathConnectedSpace_SL2C :
    LocallyPathConnectedSpace (Matrix.SpecialLinearGroup (Fin 2) ℂ) := by
  have : LocallyPathConnectedSpace
      {X : selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ) //
        Matrix.trace (X : Matrix (Fin 2) (Fin 2) ℂ) = 0} :=
    tracelessSelfAdjointHomeomorph.symm.locallyPathConnectedSpace
  exact (Matrix.SpecialLinearGroup.cartanHomeomorph (Fin 2) ℂ).locallyPathConnectedSpace

/-- `SO(3)` is path-connected, as the continuous image of `SU(2)`. -/
instance pathConnectedSpace_SO3 :
    PathConnectedSpace (Matrix.specialOrthogonalGroup (Fin 3) ℝ) :=
  rhoSU2_surjective.pathConnectedSpace rhoSU2.continuous

/-- `SO₀(1, 3)` is path-connected, as the continuous image of `SL(2, ℂ)`. -/
instance pathConnectedSpace_LorentzSO0 : PathConnectedSpace LorentzSO0 :=
  rhoLorentz_surjective.pathConnectedSpace rhoLorentz.continuous

/-- If `ρ : G̃ → G` is a covering homomorphism from a simply connected, locally path-connected
group onto a path-connected group, and the kernel of `ρ` is `{1, u}` with `u ≠ 1`, then
`π₁(G, 1) ≃ ℤ₂`: the kernel of a simply connected covering group is the fundamental group of
the base. -/
private def fundamentalGroupMulEquivZMod2OfDoubleCover {Gt G : Type}
    [Group Gt] [TopologicalSpace Gt] [IsTopologicalGroup Gt] [SimplyConnectedSpace Gt]
    [LocallyPathConnectedSpace Gt] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [PathConnectedSpace G] (ρ : Gt →ₜ* G) (hρ : IsCoveringMap ρ) (u : Gt) (hu : u ≠ 1)
    (hsq : u * u = 1) (hker : ∀ g, ρ g = 1 ↔ g = 1 ∨ g = u) :
    π₁(G, 1) ≃* Multiplicative (ZMod 2) := by
  -- A space with a simply connected cover is locally path-connected and semilocally simply
  -- connected, which is what the identification `ker ρ ≃ π₁(G, 1)` needs.
  have hloc : LocallyPathConnectedSpace G ∧ TauCeti.SemilocallySimplyConnectedSpace G :=
    (TauCeti.locallyPathConnectedSpace_and_semilocallySimplyConnectedSpace_iff_exists_universalCover
      G).mpr ⟨Gt, inferInstance, inferInstance, ρ, hρ, inferInstance⟩
  have := hloc.left
  have := hloc.right
  exact hρ.kerMulEquivFundamentalGroup.symm.trans
    (pairKerMulEquivZMod2 ρ.toMonoidHom.ker u hu hsq
      (fun g ↦ by simpa [MonoidHom.mem_ker] using hker g))

/-- **Second Corollary of Appendix A.1**: the fundamental group of `SO(3)` is `ℤ₂`, because
`ρ|_{SU(2)} : SU(2) → SO(3)` is a covering with kernel `{1, -1}` and `SU(2) ≅ S³` is simply
connected. -/
def fundamentalGroupSO3MulEquiv :
    π₁(Matrix.specialOrthogonalGroup (Fin 3) ℝ, 1) ≃* Multiplicative (ZMod 2) :=
  fundamentalGroupMulEquivZMod2OfDoubleCover rhoSU2 rhoSU2_isCoveringMap negOneSU2
    negOneSU2_ne_one (by ext i j; simp [negOneSU2]) rhoSU2_ker

/-- **Appendix A.3**: `SL(2, ℂ)` is the universal covering group of `SO₀(1, 3)`, so
`π₁(SO₀(1, 3)) ≃ ℤ₂`, the kernel `{1, -1}` of `ρ : SL(2, ℂ) → SO₀(1, 3)` (Proposition 11.1). -/
def fundamentalGroupLorentzSO0MulEquiv :
    π₁(LorentzSO0, 1) ≃* Multiplicative (ZMod 2) := by
  have hneg_ne : (-1 : Matrix.SpecialLinearGroup (Fin 2) ℂ) ≠ 1 := by
    intro h
    have h00 := congrFun (congrFun (congrArg Subtype.val h) 0) 0
    simp only [Matrix.SpecialLinearGroup.coe_neg, Matrix.SpecialLinearGroup.coe_one,
      Matrix.neg_apply, Matrix.one_apply_eq] at h00
    norm_num at h00
  exact fundamentalGroupMulEquivZMod2OfDoubleCover rhoLorentz rhoLorentz_isCoveringMap (-1)
    hneg_ne (by ext i j; simp) rhoLorentz_ker

/-! ### Appendix B: maximal compact subgroups -/

/-- **Proposition B.1 (1)**: there is a homeomorphism `SU(n) × 𝔭 ≃ₜ SL(n, ℂ)`, where `𝔭` is
the real vector space of Hermitian matrices in `𝔰𝔩(n, ℂ)`. -/
def slComplexCartanHomeomorph (n : Type*) [Fintype n] [DecidableEq n] :
    (Matrix.specialUnitaryGroup n ℂ ×
      {X : selfAdjoint (Matrix n n ℂ) // Matrix.trace (X : Matrix n n ℂ) = 0}) ≃ₜ
      Matrix.SpecialLinearGroup n ℂ :=
  Matrix.SpecialLinearGroup.cartanHomeomorph n ℂ

/-- **Proposition B.1 (2)**: there is a homeomorphism `SO(n) × 𝔯 ≃ₜ SL(n, ℝ)`, where `𝔯` is
the real vector space of symmetric matrices in `𝔰𝔩(n, ℝ)`. -/
def slRealCartanHomeomorph (n : Type*) [Fintype n] [DecidableEq n] :
    (Matrix.specialOrthogonalGroup n ℝ ×
      {X : selfAdjoint (Matrix n n ℝ) // Matrix.trace (X : Matrix n n ℝ) = 0}) ≃ₜ
      Matrix.SpecialLinearGroup n ℝ :=
  Matrix.SpecialLinearGroup.cartanHomeomorph n ℝ

/-- The inclusion `SU(n) → SL(n, ℂ)` is a homotopy equivalence (the remark after
Proposition B.1). -/
def suHomotopyEquivSLComplex (n : Type*) [Fintype n] [DecidableEq n] :
    ContinuousMap.HomotopyEquiv (Matrix.specialUnitaryGroup n ℂ)
      (Matrix.SpecialLinearGroup n ℂ) :=
  Matrix.SpecialLinearGroup.polarHomotopyEquiv n ℂ

/-- The inclusion `SO(n) → SL(n, ℝ)` is a homotopy equivalence (the remark after
Proposition B.1). -/
def soHomotopyEquivSLReal (n : Type*) [Fintype n] [DecidableEq n] :
    ContinuousMap.HomotopyEquiv (Matrix.specialOrthogonalGroup n ℝ)
      (Matrix.SpecialLinearGroup n ℝ) :=
  Matrix.SpecialLinearGroup.polarHomotopyEquiv n ℝ

/-- `soHomotopyEquivSLReal` is the inclusion `SO(n) → SL(n, ℝ)`. -/
theorem soHomotopyEquivSLReal_apply (n : Type*) [Fintype n] [DecidableEq n]
    (A : Matrix.specialOrthogonalGroup n ℝ) :
    ((soHomotopyEquivSLReal n).toFun A : Matrix n n ℝ) = A.val := by
  -- Unfold `soHomotopyEquivSLReal` to `polarHomotopyEquiv`.
  change ((Matrix.SpecialLinearGroup.polarHomotopyEquiv n ℝ A :
    Matrix.SpecialLinearGroup n ℝ) : Matrix n n ℝ) = A.val
  rw [Matrix.SpecialLinearGroup.polarHomotopyEquiv_apply, Matrix.specialUnitaryGroup.coe_toSL]

/-- The group `GL⁺(n, ℝ)` of real matrices with positive determinant (Section 8 and
Appendix B). -/
def GLPos (n : ℕ) : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℝ) where
  carrier := {g | 0 < g.val.det}
  one_mem' := by simp
  mul_mem' {a b} ha hb := by
    -- Unfold `GL` product in carrier membership.
    change 0 < (a.val * b.val).det
    rw [Matrix.det_mul]
    exact mul_pos ha hb
  inv_mem' {a} ha := by
    -- Unfold `GL` inverse in carrier membership.
    change 0 < a.inv.det
    have ha' : 0 < a.val.det := ha
    have hdet := congrArg Matrix.det a.val_inv
    rw [Matrix.det_mul, Matrix.det_one] at hdet
    nlinarith

/-- Membership in `GL⁺(n, ℝ)` is positivity of the determinant. -/
theorem mem_glPos_iff {n : ℕ} {g : Matrix.GeneralLinearGroup (Fin n) ℝ} :
    g ∈ GLPos n ↔ 0 < g.val.det := by
  rfl

/-- For `A ∈ SL(n, ℝ)` and `r ≠ 0`, the matrices `r • A` and `r⁻¹ • A⁻¹` are mutually inverse. -/
private lemma smul_coe_mul_inv_smul_coe_inv {n : ℕ} (A : Matrix.SpecialLinearGroup (Fin n) ℝ)
    {r : ℝ} (hr : r ≠ 0) : (r • A.val) * (r⁻¹ • (A⁻¹).val) = 1 := by
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hr, one_smul]
  exact congrArg Subtype.val (mul_inv_cancel A)

private lemma inv_smul_coe_inv_mul_smul_coe {n : ℕ} (A : Matrix.SpecialLinearGroup (Fin n) ℝ)
    {r : ℝ} (hr : r ≠ 0) : (r⁻¹ • (A⁻¹).val) * (r • A.val) = 1 := by
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hr, one_smul]
  exact congrArg Subtype.val (inv_mul_cancel A)

/-- Matrix inversion on `SL(n, ℝ)` is continuous, being the adjugate. -/
private lemma continuous_coe_inv_SL {n : ℕ} :
    Continuous fun A : Matrix.SpecialLinearGroup (Fin n) ℝ ↦ (A⁻¹).val := by
  have heq : (fun A : Matrix.SpecialLinearGroup (Fin n) ℝ ↦ (A⁻¹).val) =
      fun A ↦ Matrix.adjugate A.val := funext Matrix.SpecialLinearGroup.coe_inv
  rw [heq]
  exact (continuous_induced_dom : Continuous fun A : Matrix.SpecialLinearGroup (Fin n) ℝ ↦
    A.val).matrix_adjugate

/-- **Proposition B.1**, the remark on `GL⁺(n, ℝ)`: for `n ≥ 1` the map
`(A, r) ↦ r • A` is a homeomorphism `SL(n, ℝ) × ℝ⁺ ≃ₜ GL⁺(n, ℝ)`, with inverse
`g ↦ ((det g)^(-1/n) • g, (det g)^(1/n))`. Hence `GL⁺(n, ℝ)` deformation retracts onto
`SL(n, ℝ)`, and so onto `SO(n)`. -/
def slRealProdPosHomeomorphGLPos (n : ℕ) (hn : 0 < n) :
    Matrix.SpecialLinearGroup (Fin n) ℝ × {r : ℝ // 0 < r} ≃ₜ GLPos n where
  toFun p :=
    ⟨⟨p.snd.val • p.fst.val, p.snd.val⁻¹ • (p.fst⁻¹).val,
        smul_coe_mul_inv_smul_coe_inv p.fst p.snd.property.ne',
        inv_smul_coe_inv_mul_smul_coe p.fst p.snd.property.ne'⟩, by
      rw [mem_glPos_iff, Matrix.det_smul, Fintype.card_fin, p.fst.property, mul_one]
      exact pow_pos p.snd.property n⟩
  invFun g :=
    ⟨⟨(g.val.val.det ^ ((n : ℝ)⁻¹))⁻¹ • g.val.val, by
      rw [Matrix.det_smul, Fintype.card_fin, inv_pow,
        Real.rpow_inv_natCast_pow g.property.le hn.ne', inv_mul_cancel₀ g.property.ne']⟩,
      ⟨g.val.val.det ^ ((n : ℝ)⁻¹), Real.rpow_pos_of_pos g.property _⟩⟩
  left_inv p := by
    have hdet : (p.snd.val • p.fst.val).det = p.snd.val ^ n := by
      simp [p.fst.property]
    have hr : (p.snd.val ^ n) ^ ((n : ℝ)⁻¹) = p.snd.val :=
      Real.pow_rpow_inv_natCast p.snd.property.le hn.ne'
    ext : 1
    · ext i j
      simp [hdet, hr, inv_mul_cancel_left₀ p.snd.property.ne']
    · ext
      simp [hdet, hr]
  right_inv g := by
    have hr_pos : 0 < g.val.val.det ^ ((n : ℝ)⁻¹) := Real.rpow_pos_of_pos g.property _
    ext i j
    simp [mul_inv_cancel_left₀ hr_pos.ne']
  continuous_toFun := by
    have hr : Continuous fun p : Matrix.SpecialLinearGroup (Fin n) ℝ × {r : ℝ // 0 < r} ↦
        p.snd.val := continuous_subtype_val.comp continuous_snd
    refine Continuous.subtype_mk (Units.continuous_iff.mpr ⟨?_, ?_⟩) _
    · exact hr.smul (continuous_induced_dom.comp continuous_fst)
    · -- The inverse of the unit `r • A` is `r⁻¹ • A⁻¹` by construction.
      change Continuous fun p : Matrix.SpecialLinearGroup (Fin n) ℝ × {r : ℝ // 0 < r} ↦
        p.snd.val⁻¹ • (p.fst⁻¹).val
      exact (hr.inv₀ fun p ↦ p.snd.property.ne').smul (continuous_coe_inv_SL.comp continuous_fst)
  continuous_invFun := by
    have hval : Continuous fun g : GLPos n ↦ g.val.val :=
      Units.continuous_val.comp continuous_subtype_val
    have hroot : Continuous fun g : GLPos n ↦ g.val.val.det ^ ((n : ℝ)⁻¹) :=
      (continuous_id.matrix_det.comp hval).rpow continuous_const fun g ↦ Or.inl g.property.ne'
    refine Continuous.prodMk (Continuous.subtype_mk ?_ _) (hroot.subtype_mk _)
    exact (hroot.inv₀ fun g ↦ (Real.rpow_pos_of_pos g.property _).ne').smul hval

/-- `slRealProdPosHomeomorphGLPos` sends `(A, r)` to the matrix `r • A`. -/
theorem slRealProdPosHomeomorphGLPos_apply_val (n : ℕ) (hn : 0 < n)
    (A : Matrix.SpecialLinearGroup (Fin n) ℝ) (r : {r : ℝ // 0 < r}) :
    (slRealProdPosHomeomorphGLPos n hn (A, r)).val.val = r.val • A.val := by
  rfl

end Papers.arxiv_math_ph_0106007
