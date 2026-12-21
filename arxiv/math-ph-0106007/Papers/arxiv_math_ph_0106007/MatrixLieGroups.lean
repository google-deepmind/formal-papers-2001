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

public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Geometry.Manifold.Instances.UnitsOfNormedAlgebra
public import Papers.arxiv_math_ph_0106007.LorentzCovering
public import TauCeti.Analysis.Matrix.Normed
public import TauCeti.Geometry.Lie.Subgroup.Differential
public import TauCeti.Geometry.Lie.Subgroup.Embedded
public import TauCeti.Geometry.Lie.Subgroup.SpecialLinear
public import TauCeti.Geometry.Manifold.Algebra.LieGroup
public import TauCeti.Geometry.Manifold.Instances.Comap

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Geometry.Lie.ContinuousFunctor
import TauCeti.Geometry.Lie.Subgroup.Units
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Geometry.Lie.Covering
import TauCeti.Geometry.Manifold.Immersion.Basic

/-!
# Lie group structures on `O(p, q)`, `SO(p, q)`, `SO₀(1, 3)` and `SL(2, ℂ)`

The thesis `arXiv:math-ph/0106007v2` treats its structure groups as Lie groups without comment.
This module supplies the smooth structures, the Lie algebra `𝔬(p, q)` of Subsection 3.4, and the
smoothness of the covering homomorphism `ρ : SL(2, ℂ) → SO₀(1, 3)` of Proposition 11.1.

## One construction, four groups

Each group is realised as a closed subgroup `K` of a general linear group, and Cartan's
closed-subgroup theorem (`TauCeti.Lie.EmbeddedLieSubgroupData.ofIsClosed`) makes `K` an embedded
Lie subgroup modelled on its Lie algebra `lieSubalgebraOfSubgroup K`:

| group         | closed subgroup `K`                    | data                                 |
|---------------|----------------------------------------|--------------------------------------|
| `O(p, q)`     | `IndefOrthogonalGroup p q`             | `indefOrthogonalEmbeddedData`        |
| `SO(p, q)`    | `indefSpecialOrthogonalGLSubgroup p q` | `indefSpecialOrthogonalEmbeddedData` |
| `SO₀(1, 3)`   | `lorentzSO0GLSubgroup`                 | `lorentzSO0EmbeddedData`             |
| `SL(2, ℂ)`    | `sl2CGLSubgroup`                       | `sl2CEmbeddedData`                   |

The last three groups are defined in this development as subgroups of a special linear group
rather than of `GL`, so their structures are transported along the evident homeomorphisms
`indefSpecialOrthogonalHomeomorphGL`, `lorentzSO0HomeomorphGL` and `sl2CHomeomorphGL`.

The steps shared by all four groups are stated once, in the section of general lemmas:

* `contMDiffOn_subgroup_of_val`: a map into an embedded Lie subgroup of `GL(n, ℝ)` is smooth as
  soon as its matrix entries are;
* `lieSubalgebraLinearEquiv`: a description of the one-parameter subgroups of `K` identifies
  `lieSubalgebraOfSubgroup K` with a space of matrices;
* `finiteDimensional_lieSubalgebraOfSubgroup`: the model space is finite dimensional.

## Main results

* `isPseudoOrthogonalLieAlg`, `pseudoOrthogonalLieAlgSubmodule`: the matrix Lie algebra
  `𝔬(p, q) = {X | Xᵀ η + η X = 0}` (Subsection 3.4).
* `unitsLieAlgebraLieEquiv_symm_mem_indefOrthogonal_iff`, `indefOrthogonalGroupLieAlgebraEquiv`:
  the Lie algebra of `O(p, q)` is `𝔬(p, q)`, compatibly with the differential of the inclusion
  into `GL(p + q, ℝ)` (`coe_indefOrthogonalGroupLieAlgebraEquiv_eq_groupLieAlgebraMap`).
* `contMDiffOn_generalLinearGroup_of_val`, `contMDiffOn_indefOrthogonalGroup_of_val`,
  `contMDiffOn_indefSpecialOrthogonalGroup_of_val`: smoothness of maps into `GL(n, ℝ)`,
  `O(p, q)` and `SO(p, q)` can be checked on matrix entries.
* `unitsLieAlgebraLieEquiv_symm_mem_lorentzSO0_iff`: the Lie algebra of `SO₀(1, 3)` is
  `𝔬(1, 3)`.
* `finrank_lorentzSO0LieModel`, `finrank_sl2CLieModel`: `SO₀(1, 3)` and `SL(2, ℂ)` are
  six-dimensional real Lie groups.
* `contMDiff_rhoLorentz`, `isLocalDiffeomorph_rhoLorentz`: the covering homomorphism
  `rhoLorentz : SL(2, ℂ) → SO₀(1, 3)` of Proposition 11.1 is smooth and a local diffeomorphism.
-/

public section

noncomputable section

open Complex Manifold Matrix NormedSpace Set Topology
open TauCeti TauCeti.Lie
open scoped ContDiff Manifold Matrix MatrixGroups Matrix.Norms.Operator

namespace Papers.arxiv_math_ph_0106007

/-! ### The pseudo-orthogonal Lie algebra `𝔬(p, q)` (Subsection 3.4) -/

/-- Infinitesimal metric-preservation condition `Xᵀ η + η X = 0` defining `𝔬(p, q)`. -/
@[expose] def isPseudoOrthogonalLieAlg (p q : ℕ)
    (X : Matrix (Fin (p + q)) (Fin (p + q)) ℝ) : Prop :=
  Xᵀ * etaMatrix p q + etaMatrix p q * X = 0

/-- The real Lie subalgebra `𝔬(p, q) = {X | Xᵀ η + η X = 0}` as a submodule of
`Matrix (Fin (p + q)) (Fin (p + q)) ℝ`. -/
@[expose] def pseudoOrthogonalLieAlgSubmodule (p q : ℕ) :
    Submodule ℝ (Matrix (Fin (p + q)) (Fin (p + q)) ℝ) where
  carrier := {X | isPseudoOrthogonalLieAlg p q X}
  add_mem' {X Y} hX hY := by
    -- Expand transpose and distributivity for `(X + Y)ᵀ η + η (X + Y) = 0`.
    change (X + Y)ᵀ * etaMatrix p q + etaMatrix p q * (X + Y) = 0
    calc (X + Y)ᵀ * etaMatrix p q + etaMatrix p q * (X + Y)
        = (Xᵀ * etaMatrix p q + etaMatrix p q * X) +
            (Yᵀ * etaMatrix p q + etaMatrix p q * Y) := by
          rw [Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add]; abel
      _ = 0 := by rw [hX, hY, add_zero]
  zero_mem' := by
    -- Zero matrix lies in `𝔬(p, q)`.
    change (0 : Matrix (Fin (p + q)) (Fin (p + q)) ℝ)ᵀ * etaMatrix p q + etaMatrix p q * 0 = 0
    simp
  smul_mem' c X hX := by
    -- Scalar multiple of an element of `𝔬(p, q)` lies in `𝔬(p, q)`.
    change (c • X)ᵀ * etaMatrix p q + etaMatrix p q * (c • X) = 0
    rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, ← smul_add, hX, smul_zero]

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] Matrix.linftyOpTopologicalSpace ContMDiffMul.boundarylessManifold
  LieGroup.minSmoothness_of_isRCLikeNormedField

/-! ### General lemmas

Everything in this section is independent of the particular group. -/

private lemma continuous_matrix_transpose {n : ℕ} :
    Continuous (fun A : Matrix (Fin n) (Fin n) ℝ ↦ Aᵀ) := by
  rw [Matrix.linftyOpTopologicalSpace_eq]
  exact continuous_matrix fun i j ↦ continuous_apply_apply j i

private lemma continuous_matrix_det {n : ℕ} :
    Continuous (Matrix.det : Matrix (Fin n) (Fin n) ℝ → ℝ) := by
  rw [Matrix.linftyOpTopologicalSpace_eq]
  exact continuous_id.matrix_det

private lemma continuous_matrix_entry {n : ℕ} (i j : Fin n) :
    Continuous fun A : Matrix (Fin n) (Fin n) ℝ ↦ A i j := by
  rw [Matrix.linftyOpTopologicalSpace_eq]
  exact continuous_apply_apply i j

/-- The matrix exponential commutes with transposition. -/
private lemma matrix_exp_transpose {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    (NormedSpace.exp A)ᵀ = NormedSpace.exp Aᵀ :=
  (Matrix.exp_transpose A).symm

/-- A continuous real function without zeros that is positive at `0` is positive everywhere. -/
private lemma pos_of_continuous_of_ne_zero {f : ℝ → ℝ} (hf : Continuous f)
    (hne : ∀ s, f s ≠ 0) (h0 : 0 < f 0) (t : ℝ) : 0 < f t := by
  by_contra hle
  have hlt : f t < 0 := lt_of_le_of_ne (not_lt.mp hle) (hne t)
  obtain ⟨c, _, hc⟩ := intermediate_value_uIcc (a := 0) (b := t) hf.continuousOn
    (Set.mem_uIcc.mpr (Or.inr ⟨hlt.le, h0.le⟩))
  exact hne c hc

variable {EM HM M : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM} [TopologicalSpace M] [ChartedSpace HM M]

/-- Smoothness on an open set is smoothness of the restriction to the open submanifold. -/
private lemma contMDiffOn_iff_contMDiff_restrict
    {EN HN N : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN]
    [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN} [TopologicalSpace N] [ChartedSpace HN N]
    {U : Set M} (hU : IsOpen U) {f : M → N} :
    ContMDiffOn IM IN ∞ f U ↔
      ContMDiff IM IN ∞ (fun x : (⟨U, hU⟩ : TopologicalSpace.Opens M) ↦ f x.val) :=
  ⟨fun hf x ↦ contMDiffAt_subtype_iff.mpr
      ((hf x.val x.property).contMDiffAt (hU.mem_nhds x.property)),
    fun hf m hm ↦ (contMDiffAt_subtype_iff.mp
      (hf (⟨m, hm⟩ : (⟨U, hU⟩ : TopologicalSpace.Opens M)))).contMDiffWithinAt⟩

/-- A map from an open subset of a manifold into `GL(n, ℝ)` is smooth (`C^∞`) whenever its
underlying matrix-valued map is smooth. -/
theorem contMDiffOn_generalLinearGroup_of_val {n : ℕ} {U : Set M} (hU : IsOpen U)
    {f : M → Matrix.GeneralLinearGroup (Fin n) ℝ}
    (hf : ContMDiffOn IM 𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ) ∞ (fun m ↦ (f m).val) U) :
    ContMDiffOn IM 𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ) ∞ f U := by
  rw [contMDiffOn_iff_contMDiff_restrict hU] at hf ⊢
  exact ContMDiff.of_comp_isOpenEmbedding
    (Units.isOpenEmbedding_val (R := Matrix (Fin n) (Fin n) ℝ)) hf

/-- A map from an open subset of a manifold into an embedded Lie subgroup `K ≤ GL(n, ℝ)` is
smooth whenever its underlying matrix-valued map is smooth: the inclusion of `K` is a smooth
embedding, so smoothness can be tested after composing with it. -/
private lemma contMDiffOn_subgroup_of_val {n : ℕ}
    {K : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℝ)} {E' : Type*}
    [NormedAddCommGroup E'] [NormedSpace ℝ E']
    (d : EmbeddedLieSubgroupData 𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ) K E')
    {U : Set M} (hU : IsOpen U) {f : M → K}
    (hf : ContMDiffOn IM 𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ) ∞ (fun m ↦ (f m).val.val) U) :
    let _ := d.chartedSpace
    ContMDiffOn IM 𝓘(ℝ, E') ∞ f U := by
  intro _
  rw [contMDiffOn_iff_contMDiff_restrict hU] at hf ⊢
  have hemb := d.isSmoothEmbedding_subtypeVal
  have hval : ContMDiff IM 𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ) ∞
      (fun x : (⟨U, hU⟩ : TopologicalSpace.Opens M) ↦ (f x.val).val) :=
    ContMDiff.of_comp_isOpenEmbedding
      (Units.isOpenEmbedding_val (R := Matrix (Fin n) (Fin n) ℝ)) hf
  exact (ContMDiff.iff_comp_isImmersion hemb.isImmersion).mpr
    ⟨hemb.isEmbedding.continuous_iff.mpr hval.continuous, hval⟩

section UnitsLieAlgebra

variable {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] [FiniteDimensional ℝ R]

attribute [local instance] TauCeti.normedAlgebraRatOfReal

local instance : CompleteSpace R := FiniteDimensional.completeSpace ℝ R

/-- If the elements `x : R` generating a one-parameter subgroup of `K ≤ Rˣ` are exactly those of
a submodule `S`, then the Lie algebra of `K` is linearly equivalent to `S`. -/
private def lieSubalgebraLinearEquiv (K : Subgroup Rˣ) (S : Submodule ℝ R)
    (h : ∀ x : R, (unitsLieAlgebraLieEquiv (R := R)).symm x ∈
      lieSubalgebraOfSubgroup (I := 𝓘(ℝ, R)) K ↔ x ∈ S) :
    lieSubalgebraOfSubgroup (I := 𝓘(ℝ, R)) K ≃ₗ[ℝ] S where
  toFun X := ⟨unitsLieAlgebraLieEquiv X.val, (h _).mp (by
    simpa only [LieEquiv.symm_apply_apply] using X.property)⟩
  invFun A := ⟨(unitsLieAlgebraLieEquiv (R := R)).symm A.val, (h A.val).mpr A.property⟩
  map_add' X Y := Subtype.ext (map_add unitsLieAlgebraLieEquiv X.val Y.val)
  map_smul' c X := Subtype.ext (map_smul unitsLieAlgebraLieEquiv c X.val)
  left_inv X := Subtype.ext (LieEquiv.symm_apply_apply unitsLieAlgebraLieEquiv X.val)
  right_inv A := Subtype.ext (LieEquiv.apply_symm_apply unitsLieAlgebraLieEquiv A.val)

/-- The Lie algebra of a subgroup of the units of a finite-dimensional algebra is finite
dimensional. -/
private lemma finiteDimensional_lieSubalgebraOfSubgroup (K : Subgroup Rˣ) :
    FiniteDimensional ℝ (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, R)) K).toSubmodule := by
  have _ : FiniteDimensional ℝ (LeftInvariantDerivation 𝓘(ℝ, R) Rˣ) :=
    finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
  exact inferInstance

end UnitsLieAlgebra

/-! ### The Lie group `O(p, q) ≤ GL(p + q, ℝ)` -/

/-- `O(p, q)` is a closed subgroup of `GL(p + q, ℝ)`. -/
theorem isClosed_indefOrthogonalGroup (p q : ℕ) :
    IsClosed (IndefOrthogonalGroup p q : Set (Matrix.GeneralLinearGroup (Fin (p + q)) ℝ)) := by
  have hcont : Continuous fun g : Matrix.GeneralLinearGroup (Fin (p + q)) ℝ ↦
      g.valᵀ * etaMatrix p q * g.val :=
    ((continuous_matrix_transpose.comp Units.continuous_val).mul continuous_const).mul
      Units.continuous_val
  have heq : (IndefOrthogonalGroup p q : Set (Matrix.GeneralLinearGroup (Fin (p + q)) ℝ)) =
      (fun g : Matrix.GeneralLinearGroup (Fin (p + q)) ℝ ↦ g.valᵀ * etaMatrix p q * g.val) ⁻¹'
        {etaMatrix p q} := by
    ext g
    exact mem_indefOrthogonalGroup_iff
  rw [heq]
  exact isClosed_singleton.preimage hcont

/-- Model vector space of `O(p, q)`, given by its ambient Lie subalgebra in `GL(p + q, ℝ)`. -/
abbrev indefOrthogonalLieModel (p q : ℕ) : Type :=
  (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix (Fin (p + q)) (Fin (p + q)) ℝ))
    (IndefOrthogonalGroup p q)).toSubmodule

/-- Normed additive group structure on `indefOrthogonalLieModel p q`. -/
scoped instance instNormedAddCommGroupIndefOrthogonalLieModel (p q : ℕ) :
    NormedAddCommGroup (indefOrthogonalLieModel p q) := inferInstance

/-- Real normed space structure on `indefOrthogonalLieModel p q`. -/
scoped instance instNormedSpaceIndefOrthogonalLieModel (p q : ℕ) :
    NormedSpace ℝ (indefOrthogonalLieModel p q) := inferInstance

/-- Embedded Lie-subgroup data on `O(p, q) ≤ GL(p + q, ℝ)` via Cartan's closed-subgroup theorem. -/
def indefOrthogonalEmbeddedData (p q : ℕ) :
    EmbeddedLieSubgroupData 𝓘(ℝ, Matrix (Fin (p + q)) (Fin (p + q)) ℝ)
      (IndefOrthogonalGroup p q) (indefOrthogonalLieModel p q) :=
  EmbeddedLieSubgroupData.ofIsClosed (I := 𝓘(ℝ, Matrix (Fin (p + q)) (Fin (p + q)) ℝ))
    (isClosed_indefOrthogonalGroup p q)

/-- Smooth manifold atlas on `O(p, q)` inherited from `GL(p + q, ℝ)`. -/
scoped instance instChartedSpaceIndefOrthogonalGroup (p q : ℕ) :
    ChartedSpace (indefOrthogonalLieModel p q) (IndefOrthogonalGroup p q) :=
  (indefOrthogonalEmbeddedData p q).chartedSpace

/-- Smooth (`C^∞`) real Lie-group structure on `O(p, q)`. -/
scoped instance instLieGroupIndefOrthogonalGroup (p q : ℕ) :
    LieGroup 𝓘(ℝ, indefOrthogonalLieModel p q) ∞ (IndefOrthogonalGroup p q) :=
  (indefOrthogonalEmbeddedData p q).lieGroup

/-- The subgroup inclusion `O(p, q) ↪ GL(p + q, ℝ)` is smooth (`C^∞`). -/
theorem contMDiff_indefOrthogonalGroup_subtypeVal (p q : ℕ) :
    ContMDiff 𝓘(ℝ, indefOrthogonalLieModel p q)
      𝓘(ℝ, Matrix (Fin (p + q)) (Fin (p + q)) ℝ) ∞
      (fun g : IndefOrthogonalGroup p q ↦ (g : Matrix.GeneralLinearGroup (Fin (p + q)) ℝ)) :=
  (indefOrthogonalEmbeddedData p q).contMDiff_subtypeVal

/-- A map from an open subset of a manifold into `O(p, q)` is smooth (`C^∞`) whenever its
underlying matrix-valued map is smooth. -/
theorem contMDiffOn_indefOrthogonalGroup_of_val {p q : ℕ} {U : Set M} (hU : IsOpen U)
    {f : M → IndefOrthogonalGroup p q}
    (hf : ContMDiffOn IM 𝓘(ℝ, Matrix (Fin (p + q)) (Fin (p + q)) ℝ) ∞
      (fun m ↦ (f m).val.val) U) :
    ContMDiffOn IM 𝓘(ℝ, indefOrthogonalLieModel p q) ∞ f U :=
  contMDiffOn_subgroup_of_val (indefOrthogonalEmbeddedData p q) hU hf

/-- Finite-dimensionality of `indefOrthogonalLieModel p q`. -/
scoped instance instFiniteDimensionalIndefOrthogonalLieModel (p q : ℕ) :
    FiniteDimensional ℝ (indefOrthogonalLieModel p q) :=
  finiteDimensional_lieSubalgebraOfSubgroup _

/-! ### The Lie algebra of `O(p, q)` is `𝔬(p, q)` (Subsection 3.4)

A matrix `X` lies in the Lie algebra of the closed subgroup `O(p, q)` exactly when `exp (t X)`
preserves `η` for all `t`. Differentiating `exp (t X)ᵀ η exp (t X) = η` at `t = 0` gives
`Xᵀ η + η X = 0`; conversely that identity says `Xᵀ = η (-X) η`, and exponentiating gives
`(exp X)ᵀ = η (exp X)⁻¹ η`. -/

/-- Conjugation by `η` commutes with the matrix exponential, since `η⁻¹ = η`. -/
private lemma matrix_exp_conj_eta {p q : ℕ} (A : Matrix (Fin (p + q)) (Fin (p + q)) ℝ) :
    etaMatrix p q * NormedSpace.exp A * etaMatrix p q =
      NormedSpace.exp (etaMatrix p q * A * etaMatrix p q) := by
  have hinv : (etaMatrix p q)⁻¹ = etaMatrix p q := Matrix.inv_eq_right_inv (etaMatrix_sq p q)
  have h := Matrix.exp_conj (etaMatrix p q) A
    ((Matrix.isUnit_iff_isUnit_det _).mpr (Matrix.isUnit_det_of_right_inverse (etaMatrix_sq p q)))
  rw [hinv] at h
  exact h.symm

/-- The exponential of `t X` lies in `O(p, q)` exactly when it preserves `η`. -/
private lemma expUnit_mem_indefOrthogonalGroup_iff {p q : ℕ}
    {X : Matrix (Fin (p + q)) (Fin (p + q)) ℝ} :
    TauCeti.expUnit X ∈ IndefOrthogonalGroup p q ↔
      (NormedSpace.exp X)ᵀ * etaMatrix p q * NormedSpace.exp X = etaMatrix p q := by
  rw [mem_indefOrthogonalGroup_iff, TauCeti.expUnit_coe]

/-- If `exp (t X)` preserves `η` for all `t`, then `Xᵀ η + η X = 0`: differentiate at `t = 0`. -/
private lemma isPseudoOrthogonalLieAlg_of_exp_smul {p q : ℕ}
    {X : Matrix (Fin (p + q)) (Fin (p + q)) ℝ}
    (h : ∀ t : ℝ, (NormedSpace.exp (t • X))ᵀ * etaMatrix p q * NormedSpace.exp (t • X) =
      etaMatrix p q) :
    isPseudoOrthogonalLieAlg p q X := by
  have hexp (Y : Matrix (Fin (p + q)) (Fin (p + q)) ℝ) :
      HasDerivAt (fun t : ℝ ↦ NormedSpace.exp (t • Y)) Y 0 := by
    simpa using hasDerivAt_exp_smul_const (𝕂 := ℝ) Y 0
  have hexpT : HasDerivAt (fun t : ℝ ↦ (NormedSpace.exp (t • X))ᵀ) Xᵀ 0 := by
    have hfun : (fun t : ℝ ↦ (NormedSpace.exp (t • X))ᵀ) = fun t ↦ NormedSpace.exp (t • Xᵀ) :=
      funext fun t ↦ by rw [matrix_exp_transpose, Matrix.transpose_smul]
    rw [hfun]
    exact hexp Xᵀ
  have hprod : HasDerivAt
      (fun t : ℝ ↦ (NormedSpace.exp (t • X))ᵀ * etaMatrix p q * NormedSpace.exp (t • X))
      (Xᵀ * etaMatrix p q * NormedSpace.exp ((0 : ℝ) • X) +
        (NormedSpace.exp ((0 : ℝ) • X))ᵀ * etaMatrix p q * X) 0 :=
    (hexpT.mul_const (etaMatrix p q)).mul (hexp X)
  rw [funext h] at hprod
  have h0 := hprod.unique (hasDerivAt_const (0 : ℝ) (etaMatrix p q))
  simp only [zero_smul, NormedSpace.exp_zero, Matrix.mul_one, Matrix.transpose_one,
    Matrix.one_mul] at h0
  exact h0

/-- If `Xᵀ η + η X = 0` then `exp X` preserves `η`. -/
private lemma exp_transpose_mul_eta_mul_exp {p q : ℕ}
    {X : Matrix (Fin (p + q)) (Fin (p + q)) ℝ} (hX : isPseudoOrthogonalLieAlg p q X) :
    (NormedSpace.exp X)ᵀ * etaMatrix p q * NormedSpace.exp X = etaMatrix p q := by
  have hXT : Xᵀ = etaMatrix p q * -X * etaMatrix p q := by
    calc Xᵀ = Xᵀ * etaMatrix p q * etaMatrix p q := by
          rw [Matrix.mul_assoc, etaMatrix_sq, Matrix.mul_one]
      _ = etaMatrix p q * -X * etaMatrix p q := by
          rw [eq_neg_of_add_eq_zero_left hX, Matrix.mul_neg]
  calc (NormedSpace.exp X)ᵀ * etaMatrix p q * NormedSpace.exp X
      = etaMatrix p q * NormedSpace.exp (-X) * (etaMatrix p q * etaMatrix p q) *
          NormedSpace.exp X := by
        rw [matrix_exp_transpose, hXT, ← matrix_exp_conj_eta]
        simp only [Matrix.mul_assoc]
    _ = etaMatrix p q * (NormedSpace.exp (-X) * NormedSpace.exp X) := by
        rw [etaMatrix_sq, Matrix.mul_one, Matrix.mul_assoc]
    _ = etaMatrix p q := by
        rw [← NormedSpace.exp_add_of_commute (Commute.neg_left rfl), neg_add_cancel,
          NormedSpace.exp_zero, Matrix.mul_one]

/-- **The Lie algebra of `O(p, q)`** (Subsection 3.4), in matrix coordinates: a matrix `X`
generates a one-parameter subgroup of `O(p, q)` if and only if `Xᵀ η + η X = 0`. -/
theorem unitsLieAlgebraLieEquiv_symm_mem_indefOrthogonal_iff {p q : ℕ}
    (X : Matrix (Fin (p + q)) (Fin (p + q)) ℝ) :
    (unitsLieAlgebraLieEquiv (R := Matrix (Fin (p + q)) (Fin (p + q)) ℝ)).symm X ∈
        lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix (Fin (p + q)) (Fin (p + q)) ℝ))
          (IndefOrthogonalGroup p q) ↔
      isPseudoOrthogonalLieAlg p q X := by
  rw [unitsLieAlgebraLieEquiv_symm_mem_lieSubalgebraOfSubgroup_iff
    (isClosed_indefOrthogonalGroup p q)]
  simp only [expUnit_mem_indefOrthogonalGroup_iff]
  exact ⟨isPseudoOrthogonalLieAlg_of_exp_smul, fun hX t ↦
    exp_transpose_mul_eta_mul_exp ((pseudoOrthogonalLieAlgSubmodule p q).smul_mem t hX)⟩

/-- The Lie algebra of `O(p, q)` is `𝔬(p, q)` (Subsection 3.4): the differential at the identity
of the inclusion `O(p, q) ↪ GL(p + q, ℝ)` is a continuous linear equivalence from
`GroupLieAlgebra` of `O(p, q)` onto `𝔬(p, q)`; see
`coe_indefOrthogonalGroupLieAlgebraEquiv_eq_groupLieAlgebraMap`. -/
def indefOrthogonalGroupLieAlgebraEquiv (p q : ℕ) :
    GroupLieAlgebra 𝓘(ℝ, indefOrthogonalLieModel p q) (IndefOrthogonalGroup p q) ≃L[ℝ]
      pseudoOrthogonalLieAlgSubmodule p q :=
  let IH := 𝓘(ℝ, indefOrthogonalLieModel p q)
  let e1 : GroupLieAlgebra IH (IndefOrthogonalGroup p q) ≃ₗ[ℝ]
      LeftInvariantDerivation IH (IndefOrthogonalGroup p q) :=
    (leftInvariantDerivationLieEquivGroupLieAlgebra
      (I := IH) (G := IndefOrthogonalGroup p q)
      BoundarylessManifold.isInteriorPoint).symm.toLinearEquiv
  let e2 := (indefOrthogonalEmbeddedData p q).lieEquivLieSubalgebraOfSubgroup.toLinearEquiv
  let e3 := lieSubalgebraLinearEquiv (IndefOrthogonalGroup p q)
    (pseudoOrthogonalLieAlgSubmodule p q) unitsLieAlgebraLieEquiv_symm_mem_indefOrthogonal_iff
  ((e1.trans e2).trans e3).toContinuousLinearEquiv

/-- Compatibility of `indefOrthogonalGroupLieAlgebraEquiv` with the subgroup-inclusion differential
`(IndefOrthogonalGroup p q).subtype.groupLieAlgebraMap`. -/
theorem coe_indefOrthogonalGroupLieAlgebraEquiv_eq_groupLieAlgebraMap (p q : ℕ)
    (ξ : GroupLieAlgebra 𝓘(ℝ, indefOrthogonalLieModel p q) (IndefOrthogonalGroup p q)) :
    (indefOrthogonalGroupLieAlgebraEquiv p q ξ).val =
      (IndefOrthogonalGroup p q).subtype.groupLieAlgebraMap
        𝓘(ℝ, indefOrthogonalLieModel p q) 𝓘(ℝ, Matrix (Fin (p + q)) (Fin (p + q)) ℝ) ξ := by
  let IGL := 𝓘(ℝ, Matrix (Fin (p + q)) (Fin (p + q)) ℝ)
  let IH := 𝓘(ℝ, indefOrthogonalLieModel p q)
  let d := indefOrthogonalEmbeddedData p q
  let D : LeftInvariantDerivation IH (IndefOrthogonalGroup p q) :=
    (leftInvariantDerivationLieEquivGroupLieAlgebra
      (I := IH) (G := IndefOrthogonalGroup p q) BoundarylessManifold.isInteriorPoint).symm ξ
  -- Unfold `indefOrthogonalGroupLieAlgebraEquiv` and `GroupLieAlgebra` carrier.
  change unitsLieAlgebraLieEquiv (d.lieEquivLieSubalgebraOfSubgroup D).val =
    show Matrix (Fin (p + q)) (Fin (p + q)) ℝ from
      (IndefOrthogonalGroup p q).subtype.groupLieAlgebraMap IH IGL ξ
  rw [d.lieEquivLieSubalgebraOfSubgroup_apply, unitsLieAlgebraLieEquiv_apply]
  have h1 := leftInvariantDerivationLieEquivGroupLieAlgebra_lieMap d.subtypeVal D
  have hξ : leftInvariantDerivationLieEquivGroupLieAlgebra
      (ContMDiffMul.isInteriorPoint (I := IH) (n := ∞) (by simp) (1 : IndefOrthogonalGroup p q))
      D = ξ :=
    LieEquiv.apply_symm_apply _ ξ
  rw [hξ] at h1
  have h2 := congrArg (fun z : GroupLieAlgebra IGL (Matrix.GeneralLinearGroup (Fin (p + q)) ℝ) ↦
    show Matrix (Fin (p + q)) (Fin (p + q)) ℝ from z) h1
  have hfun : (d.subtypeVal : IndefOrthogonalGroup p q →
      Matrix.GeneralLinearGroup (Fin (p + q)) ℝ) = (IndefOrthogonalGroup p q).subtype :=
    funext d.subtypeVal_apply
  rw [d.lieMapSubtypeVal_apply, MonoidHom.groupLieAlgebraMap_apply]
  rw [hfun] at h2
  simpa only [unitsLieAlgebraEquiv_apply, leftInvariantDerivationLieEquivGroupLieAlgebra_apply]
    using h2

/-! ### The Lie group `SO(p, q)` -/

/-- The image of `SO(p, q)` inside `GL(p + q, ℝ)`. -/
def indefSpecialOrthogonalGLSubgroup (p q : ℕ) :
    Subgroup (Matrix.GeneralLinearGroup (Fin (p + q)) ℝ) where
  carrier := {g | g.val.det = 1 ∧ g ∈ IndefOrthogonalGroup p q}
  one_mem' := ⟨Matrix.det_one, (IndefOrthogonalGroup p q).one_mem⟩
  mul_mem' {a b} ha hb :=
    ⟨by
        -- Unfold `GL` multiplication determinant.
        change (a.val * b.val).det = 1
        rw [Matrix.det_mul, ha.left, hb.left, mul_one],
      (IndefOrthogonalGroup p q).mul_mem ha.right hb.right⟩
  inv_mem' {a} ha :=
    ⟨by
        have hmul : a.val * a.inv = 1 := a.val_inv
        have hdet := congrArg Matrix.det hmul
        rw [Matrix.det_mul, ha.left, one_mul, Matrix.det_one] at hdet
        exact hdet,
      (IndefOrthogonalGroup p q).inv_mem ha.right⟩

theorem mem_indefSpecialOrthogonalGLSubgroup_iff {p q : ℕ}
    {g : Matrix.GeneralLinearGroup (Fin (p + q)) ℝ} :
    g ∈ indefSpecialOrthogonalGLSubgroup p q ↔
      g.val.det = 1 ∧ g ∈ IndefOrthogonalGroup p q :=
  Iff.rfl

/-- `indefSpecialOrthogonalGLSubgroup p q` is closed in `GL(p + q, ℝ)`. -/
theorem isClosed_indefSpecialOrthogonalGLSubgroup (p q : ℕ) :
    IsClosed (indefSpecialOrthogonalGLSubgroup p q :
      Set (Matrix.GeneralLinearGroup (Fin (p + q)) ℝ)) := by
  have heq : (indefSpecialOrthogonalGLSubgroup p q :
      Set (Matrix.GeneralLinearGroup (Fin (p + q)) ℝ)) =
      (fun g : Matrix.GeneralLinearGroup (Fin (p + q)) ℝ ↦ g.val.det) ⁻¹' {1} ∩
        (IndefOrthogonalGroup p q : Set (Matrix.GeneralLinearGroup (Fin (p + q)) ℝ)) := by
    ext g
    exact mem_indefSpecialOrthogonalGLSubgroup_iff
  rw [heq]
  exact (isClosed_singleton.preimage (continuous_matrix_det.comp Units.continuous_val)).inter
    (isClosed_indefOrthogonalGroup p q)

/-- Model vector space of `SO(p, q)`. -/
abbrev indefSpecialOrthogonalLieModel (p q : ℕ) : Type :=
  (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix (Fin (p + q)) (Fin (p + q)) ℝ))
    (indefSpecialOrthogonalGLSubgroup p q)).toSubmodule

/-- Normed additive group structure on `indefSpecialOrthogonalLieModel p q`. -/
scoped instance instNormedAddCommGroupIndefSpecialOrthogonalLieModel (p q : ℕ) :
    NormedAddCommGroup (indefSpecialOrthogonalLieModel p q) := inferInstance

/-- Real normed space structure on `indefSpecialOrthogonalLieModel p q`. -/
scoped instance instNormedSpaceIndefSpecialOrthogonalLieModel (p q : ℕ) :
    NormedSpace ℝ (indefSpecialOrthogonalLieModel p q) := inferInstance

/-- Embedded Lie-subgroup data on `SO(p, q)` inside `GL(p + q, ℝ)` via Cartan's closed-subgroup
theorem. -/
def indefSpecialOrthogonalEmbeddedData (p q : ℕ) :
    EmbeddedLieSubgroupData 𝓘(ℝ, Matrix (Fin (p + q)) (Fin (p + q)) ℝ)
      (indefSpecialOrthogonalGLSubgroup p q) (indefSpecialOrthogonalLieModel p q) :=
  EmbeddedLieSubgroupData.ofIsClosed (I := 𝓘(ℝ, Matrix (Fin (p + q)) (Fin (p + q)) ℝ))
    (isClosed_indefSpecialOrthogonalGLSubgroup p q)

/-- Canonical homeomorphism `SO(p, q) ≃ₜ indefSpecialOrthogonalGLSubgroup p q`. -/
def indefSpecialOrthogonalHomeomorphGL (p q : ℕ) :
    IndefSpecialOrthogonalGroup p q ≃ₜ indefSpecialOrthogonalGLSubgroup p q where
  toFun g :=
    ⟨Matrix.SpecialLinearGroup.toGL g.val,
      (mem_indefSpecialOrthogonalGLSubgroup_iff).mpr
        ⟨g.val.property,
          (mem_indefOrthogonalGroup_iff).mpr ((mem_indefSpecialOrthogonalGroup_iff).mp g.property)⟩⟩
  invFun u :=
    ⟨⟨u.val.val, ((mem_indefSpecialOrthogonalGLSubgroup_iff).mp u.property).left⟩,
      (mem_indefSpecialOrthogonalGroup_iff).mpr
        ((mem_indefOrthogonalGroup_iff).mp
          ((mem_indefSpecialOrthogonalGLSubgroup_iff).mp u.property).right)⟩
  left_inv _ := Subtype.ext (Subtype.ext rfl)
  right_inv _ := Subtype.ext (Units.ext rfl)
  continuous_toFun :=
    (Matrix.SpecialLinearGroup.continuous_toGL.comp continuous_subtype_val).subtype_mk _
  continuous_invFun :=
    ((Units.continuous_val.comp continuous_subtype_val).subtype_mk _).subtype_mk _

/-- Embedded manifold atlas on `indefSpecialOrthogonalGLSubgroup p q`. -/
scoped instance instChartedSpaceIndefSpecialOrthogonalGLSubgroup (p q : ℕ) :
    ChartedSpace (indefSpecialOrthogonalLieModel p q) (indefSpecialOrthogonalGLSubgroup p q) :=
  (indefSpecialOrthogonalEmbeddedData p q).chartedSpace

/-- Smooth Lie-group structure on `indefSpecialOrthogonalGLSubgroup p q`. -/
scoped instance instLieGroupIndefSpecialOrthogonalGLSubgroup (p q : ℕ) :
    LieGroup 𝓘(ℝ, indefSpecialOrthogonalLieModel p q) ∞ (indefSpecialOrthogonalGLSubgroup p q) :=
  (indefSpecialOrthogonalEmbeddedData p q).lieGroup

/-- Smooth manifold atlas on `SO(p, q)` pulled back from `GL(p + q, ℝ)`. -/
scoped instance instChartedSpaceIndefSpecialOrthogonalGroup (p q : ℕ) :
    ChartedSpace (indefSpecialOrthogonalLieModel p q) (IndefSpecialOrthogonalGroup p q) :=
  (indefSpecialOrthogonalHomeomorphGL p q).isLocalHomeomorph.chartedSpaceComap

/-- Smooth (`C^∞`) real Lie-group structure on `SO(p, q)`. -/
scoped instance instLieGroupIndefSpecialOrthogonalGroup (p q : ℕ) :
    LieGroup 𝓘(ℝ, indefSpecialOrthogonalLieModel p q) ∞ (IndefSpecialOrthogonalGroup p q) :=
  (indefSpecialOrthogonalHomeomorphGL p q).isLocalHomeomorph.lieGroup_chartedSpaceComap
    fun _ _ ↦ Subtype.ext (Units.ext rfl)

/-- Finite-dimensionality of `indefSpecialOrthogonalLieModel p q`. -/
scoped instance instFiniteDimensionalIndefSpecialOrthogonalLieModel (p q : ℕ) :
    FiniteDimensional ℝ (indefSpecialOrthogonalLieModel p q) :=
  finiteDimensional_lieSubalgebraOfSubgroup _

/-- The canonical group inclusion `SO(p, q) → GL(p + q, ℝ)` is smooth (`C^∞`). -/
theorem contMDiff_indefSpecialOrthogonalGroup_toGL (p q : ℕ) :
    ContMDiff 𝓘(ℝ, indefSpecialOrthogonalLieModel p q)
      𝓘(ℝ, Matrix (Fin (p + q)) (Fin (p + q)) ℝ) ∞
      (fun g : IndefSpecialOrthogonalGroup p q ↦ Matrix.SpecialLinearGroup.toGL g.val) :=
  (indefSpecialOrthogonalEmbeddedData p q).contMDiff_subtypeVal.comp
    (indefSpecialOrthogonalHomeomorphGL p q).isLocalHomeomorph.contMDiff_chartedSpaceComap

/-- A map from an open subset of a manifold into `SO(p, q)` is smooth (`C^∞`) whenever its
underlying matrix-valued map is smooth. -/
theorem contMDiffOn_indefSpecialOrthogonalGroup_of_val {p q : ℕ} {U : Set M} (hU : IsOpen U)
    {f : M → IndefSpecialOrthogonalGroup p q}
    (hf : ContMDiffOn IM 𝓘(ℝ, Matrix (Fin (p + q)) (Fin (p + q)) ℝ) ∞
      (fun m ↦ (f m).val.val) U) :
    ContMDiffOn IM 𝓘(ℝ, indefSpecialOrthogonalLieModel p q) ∞ f U := by
  have hcomp : ContMDiffOn IM 𝓘(ℝ, indefSpecialOrthogonalLieModel p q) ∞
      (indefSpecialOrthogonalHomeomorphGL p q ∘ f) U :=
    contMDiffOn_subgroup_of_val (indefSpecialOrthogonalEmbeddedData p q) hU hf
  have hcont : ContinuousOn f U :=
    ((indefSpecialOrthogonalHomeomorphGL p q).symm.continuous.comp_continuousOn
      hcomp.continuousOn).congr
      fun m _ ↦ ((indefSpecialOrthogonalHomeomorphGL p q).symm_apply_apply (f m)).symm
  have hloc := (indefSpecialOrthogonalHomeomorphGL p q).isLocalHomeomorph
  exact (hloc.contMDiffOn_chartedSpaceComap_iff
    (I := 𝓘(ℝ, indefSpecialOrthogonalLieModel p q)) (I' := IM) (n := ∞)).mpr ⟨hcont, hcomp⟩

/-! ### The Lie group `SO₀(1, 3)`

The orthochronous condition `0 < A₀₀` is open, not closed. On `O(1, 3)` the first column
satisfies `A₀₀² = 1 + A₁₀² + A₂₀² + A₃₀²`, so `0 < A₀₀` is equivalent to the closed condition
`1 ≤ A₀₀`, and `SO₀(1, 3)` is a closed subgroup of `GL(4, ℝ)` after all. -/

private lemma lorentz_one_le_entry_zero_zero_sq {A : Matrix (Fin 4) (Fin 4) ℝ}
    (hA : Aᵀ * etaMatrix 1 3 * A = etaMatrix 1 3) : 1 ≤ A 0 0 ^ 2 := by
  have h00 := congrFun (congrFun hA 0) 0
  simp only [Matrix.mul_apply, Matrix.transpose_apply, etaMatrix, Matrix.diagonal_apply,
    Fin.sum_univ_succ, Fin.sum_univ_zero, etaDiag] at h00
  norm_num at h00
  nlinarith [sq_nonneg (A 1 0), sq_nonneg (A 2 0), sq_nonneg (A 3 0)]

private lemma lorentz_entry_zero_zero_ge_one {A : Matrix (Fin 4) (Fin 4) ℝ}
    (hA : Aᵀ * etaMatrix 1 3 * A = etaMatrix 1 3) (hpos : 0 < A 0 0) : 1 ≤ A 0 0 := by
  nlinarith [lorentz_one_le_entry_zero_zero_sq hA]

private lemma lorentz_entry_zero_zero_ne_zero {A : Matrix (Fin 4) (Fin 4) ℝ}
    (hA : Aᵀ * etaMatrix 1 3 * A = etaMatrix 1 3) : A 0 0 ≠ 0 := fun h0 ↦ by
  have h := lorentz_one_le_entry_zero_zero_sq hA
  rw [h0] at h
  norm_num at h

private lemma one_le_entry_of_mem_lorentzSO0 {g : Matrix.SpecialLinearGroup (Fin 4) ℝ}
    (hg : g ∈ LorentzSO0) : 1 ≤ g.val 0 0 :=
  lorentz_entry_zero_zero_ge_one (mem_lorentzSO0_iff.mp hg).left (mem_lorentzSO0_iff.mp hg).right

/-- An element of `SO(1, 3) ≤ GL(4, ℝ)` with `1 ≤ g₀₀` lies in `SO₀(1, 3)`. -/
private lemma specialLinear_mem_lorentzSO0 {g : Matrix.GeneralLinearGroup (Fin 4) ℝ}
    (hg : g ∈ indefSpecialOrthogonalGLSubgroup 1 3) (h00 : 1 ≤ g.val 0 0) :
    (⟨g.val, (mem_indefSpecialOrthogonalGLSubgroup_iff.mp hg).left⟩ :
      Matrix.SpecialLinearGroup (Fin 4) ℝ) ∈ LorentzSO0 :=
  mem_lorentzSO0_iff.mpr
    ⟨mem_indefOrthogonalGroup_iff.mp (mem_indefSpecialOrthogonalGLSubgroup_iff.mp hg).right,
      zero_lt_one.trans_le h00⟩

/-- The embedded image of `SO₀(1, 3)` inside `GL(4, ℝ)`. Since `A₀₀² ≥ 1` on `O(1, 3)`, the
orthochronous condition `A₀₀ > 0` is equivalent to the closed condition `1 ≤ A₀₀`. -/
def lorentzSO0GLSubgroup : Subgroup (Matrix.GeneralLinearGroup (Fin 4) ℝ) where
  carrier := {g | g ∈ indefSpecialOrthogonalGLSubgroup 1 3 ∧ 1 ≤ g.val 0 0}
  one_mem' := ⟨(indefSpecialOrthogonalGLSubgroup 1 3).one_mem, by simp⟩
  mul_mem' {a b} ha hb :=
    ⟨(indefSpecialOrthogonalGLSubgroup 1 3).mul_mem ha.left hb.left,
      one_le_entry_of_mem_lorentzSO0 (LorentzSO0.mul_mem
        (specialLinear_mem_lorentzSO0 ha.left ha.right)
        (specialLinear_mem_lorentzSO0 hb.left hb.right))⟩
  inv_mem' {a} ha := by
    refine ⟨(indefSpecialOrthogonalGLSubgroup 1 3).inv_mem ha.left, ?_⟩
    let aSL : Matrix.SpecialLinearGroup (Fin 4) ℝ :=
      ⟨a.val, (mem_indefSpecialOrthogonalGLSubgroup_iff.mp ha.left).left⟩
    have haSL : aSL ∈ LorentzSO0 := specialLinear_mem_lorentzSO0 ha.left ha.right
    have h := one_le_entry_of_mem_lorentzSO0 (LorentzSO0.inv_mem haSL)
    -- The inverse in `GL(4, ℝ)` and the inverse in `SL(4, ℝ)` have the same matrix.
    have hval : (a⁻¹).val = aSL⁻¹.val :=
      Units.inv_eq_of_mul_eq_one_right (congrArg Subtype.val (mul_inv_cancel aSL))
    rw [← hval] at h
    exact h

theorem mem_lorentzSO0GLSubgroup_iff {g : Matrix.GeneralLinearGroup (Fin 4) ℝ} :
    g ∈ lorentzSO0GLSubgroup ↔ g ∈ indefSpecialOrthogonalGLSubgroup 1 3 ∧ 1 ≤ g.val 0 0 :=
  Iff.rfl

/-- `lorentzSO0GLSubgroup` is closed in `GL(4, ℝ)`. -/
theorem isClosed_lorentzSO0GLSubgroup :
    IsClosed (lorentzSO0GLSubgroup : Set (Matrix.GeneralLinearGroup (Fin 4) ℝ)) :=
  (isClosed_indefSpecialOrthogonalGLSubgroup 1 3).inter
    (isClosed_Ici.preimage ((continuous_matrix_entry 0 0).comp Units.continuous_val))

/-- Model vector space of `SO₀(1, 3)`. -/
abbrev lorentzSO0LieModel : Type :=
  (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix (Fin 4) (Fin 4) ℝ)) lorentzSO0GLSubgroup).toSubmodule

/-- Embedded Lie-subgroup data on `lorentzSO0GLSubgroup ≤ GL(4, ℝ)`. -/
def lorentzSO0EmbeddedData :
    EmbeddedLieSubgroupData 𝓘(ℝ, Matrix (Fin 4) (Fin 4) ℝ)
      lorentzSO0GLSubgroup lorentzSO0LieModel :=
  EmbeddedLieSubgroupData.ofIsClosed (I := 𝓘(ℝ, Matrix (Fin 4) (Fin 4) ℝ))
    isClosed_lorentzSO0GLSubgroup

/-- Canonical homeomorphism `LorentzSO0 ≃ₜ lorentzSO0GLSubgroup`. -/
def lorentzSO0HomeomorphGL : LorentzSO0 ≃ₜ lorentzSO0GLSubgroup where
  toFun g :=
    ⟨Matrix.SpecialLinearGroup.toGL g.val, mem_lorentzSO0GLSubgroup_iff.mpr
      ⟨mem_indefSpecialOrthogonalGLSubgroup_iff.mpr
        ⟨g.val.property, mem_indefOrthogonalGroup_iff.mpr (mem_lorentzSO0_iff.mp g.property).left⟩,
      one_le_entry_of_mem_lorentzSO0 g.property⟩⟩
  invFun u :=
    have hu := mem_lorentzSO0GLSubgroup_iff.mp u.property
    ⟨_, specialLinear_mem_lorentzSO0 hu.left hu.right⟩
  left_inv _ := Subtype.ext (Subtype.ext rfl)
  right_inv _ := Subtype.ext (Units.ext rfl)
  continuous_toFun :=
    (Matrix.SpecialLinearGroup.continuous_toGL.comp continuous_subtype_val).subtype_mk _
  continuous_invFun :=
    ((Units.continuous_val.comp continuous_subtype_val).subtype_mk _).subtype_mk _

/-- Embedded manifold atlas on `lorentzSO0GLSubgroup`. -/
scoped instance instChartedSpaceLorentzSO0GLSubgroup :
    ChartedSpace lorentzSO0LieModel lorentzSO0GLSubgroup :=
  lorentzSO0EmbeddedData.chartedSpace

/-- Smooth Lie-group structure on `lorentzSO0GLSubgroup`. -/
scoped instance instLieGroupLorentzSO0GLSubgroup :
    LieGroup 𝓘(ℝ, lorentzSO0LieModel) ∞ lorentzSO0GLSubgroup :=
  lorentzSO0EmbeddedData.lieGroup

/-- Smooth manifold atlas on `SO₀(1, 3)` pulled back from `GL(4, ℝ)`. -/
scoped instance instChartedSpaceLorentzSO0 : ChartedSpace lorentzSO0LieModel LorentzSO0 :=
  lorentzSO0HomeomorphGL.isLocalHomeomorph.chartedSpaceComap

/-- Normed additive group structure on `lorentzSO0LieModel`. -/
scoped instance instNormedAddCommGroupLorentzSO0LieModel :
    NormedAddCommGroup lorentzSO0LieModel := inferInstance

/-- Real normed space structure on `lorentzSO0LieModel`. -/
scoped instance instNormedSpaceLorentzSO0LieModel :
    NormedSpace ℝ lorentzSO0LieModel := inferInstance

/-- Smooth (`C^∞`) real Lie-group structure on `SO₀(1, 3)`. -/
scoped instance instLieGroupLorentzSO0 : LieGroup 𝓘(ℝ, lorentzSO0LieModel) ∞ LorentzSO0 :=
  lorentzSO0HomeomorphGL.isLocalHomeomorph.lieGroup_chartedSpaceComap
    fun _ _ ↦ Subtype.ext (Units.ext rfl)

/-- The standard action `g ↦ g · v₀` of `SO₀(1, 3)` on `ℝ⁴` is smooth (`C^∞`). -/
theorem contMDiff_lorentzSO0_smul (v₀ : Fin 4 → ℝ) :
    ContMDiff 𝓘(ℝ, lorentzSO0LieModel) 𝓘(ℝ, Fin 4 → ℝ) ∞
      (fun g : LorentzSO0 ↦ g.val.val.mulVec v₀) := by
  let φ : LorentzSO0 →ₜ* Matrix.GeneralLinearGroup (Fin 4) ℝ :=
    ContinuousMonoidHom.mk
      { toFun := fun g ↦ Matrix.SpecialLinearGroup.toGL g.val
        map_one' := Units.ext rfl
        map_mul' := fun _ _ ↦ Units.ext rfl }
      (Matrix.SpecialLinearGroup.continuous_toGL.comp continuous_subtype_val)
  have hφ : ContMDiff 𝓘(ℝ, lorentzSO0LieModel) 𝓘(ℝ, Matrix (Fin 4) (Fin 4) ℝ) ∞ φ :=
    TauCeti.Lie.contMDiff_of_continuous_monoidHom φ φ.continuous
  have hval : ContMDiff 𝓘(ℝ, lorentzSO0LieModel) 𝓘(ℝ, Matrix (Fin 4) (Fin 4) ℝ) ∞
      (fun g : LorentzSO0 ↦ g.val.val) :=
    (Units.contMDiff_val (𝕜 := ℝ) (R := Matrix (Fin 4) (Fin 4) ℝ)).comp hφ
  let L : Matrix (Fin 4) (Fin 4) ℝ →L[ℝ] (Fin 4 → ℝ) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun M ↦ M.mulVec v₀
        map_add' := fun M₁ M₂ ↦ Matrix.add_mulVec M₁ M₂ v₀
        map_smul' := fun c M ↦ Matrix.smul_mulVec c M v₀ }
  exact L.contMDiff.comp hval

/-- Finite-dimensionality of `lorentzSO0LieModel`. -/
scoped instance instFiniteDimensionalLorentzSO0LieModel :
    FiniteDimensional ℝ lorentzSO0LieModel :=
  finiteDimensional_lieSubalgebraOfSubgroup _

/-! ### The Lie algebra of `SO₀(1, 3)` is `𝔬(1, 3)`

A one-parameter subgroup `t ↦ exp (t X)` of `O(1, 3)` stays in `SO₀(1, 3)`: along it the
determinant and the `(0, 0)` entry are continuous, never vanish, and equal `1` at `t = 0`, so
both stay positive. -/

/-- A matrix preserving `η` has determinant `±1`. -/
private lemma det_sq_eq_one_of_transpose_mul_eta_mul {p q : ℕ}
    {A : Matrix (Fin (p + q)) (Fin (p + q)) ℝ}
    (hA : Aᵀ * etaMatrix p q * A = etaMatrix p q) : A.det ^ 2 = 1 := by
  have hdet := congrArg Matrix.det hA
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose] at hdet
  have heta : (etaMatrix p q).det ≠ 0 := fun h0 ↦ by
    have h := congrArg Matrix.det (etaMatrix_sq p q)
    rw [Matrix.det_mul, h0, Matrix.det_one, mul_zero] at h
    exact zero_ne_one h
  exact mul_right_cancel₀ heta (by linarith)

/-- A one-parameter subgroup of `GL(4, ℝ)` that lies in `O(1, 3)` lies in `SO₀(1, 3)`. -/
private lemma expUnit_smul_mem_lorentzSO0GLSubgroup {X : Matrix (Fin 4) (Fin 4) ℝ}
    (hX : ∀ s : ℝ, TauCeti.expUnit (s • X) ∈ IndefOrthogonalGroup 1 3) (t : ℝ) :
    TauCeti.expUnit (t • X) ∈ lorentzSO0GLSubgroup := by
  have hO (s : ℝ) :
      (NormedSpace.exp (s • X))ᵀ * etaMatrix 1 3 * NormedSpace.exp (s • X) = etaMatrix 1 3 :=
    expUnit_mem_indefOrthogonalGroup_iff.mp (hX s)
  have hcont : Continuous fun s : ℝ ↦ NormedSpace.exp (s • X) :=
    NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const)
  have hdet_ne (s : ℝ) : (NormedSpace.exp (s • X)).det ≠ 0 := fun h0 ↦ by
    have h := det_sq_eq_one_of_transpose_mul_eta_mul (p := 1) (q := 3) (hO s)
    rw [h0] at h
    norm_num at h
  have hdet_pos : 0 < (NormedSpace.exp (t • X)).det :=
    pos_of_continuous_of_ne_zero (f := fun s ↦ (NormedSpace.exp (s • X)).det)
      (continuous_matrix_det.comp hcont) hdet_ne (by simp) t
  have h00_pos : 0 < NormedSpace.exp (t • X) 0 0 :=
    pos_of_continuous_of_ne_zero (f := fun s ↦ NormedSpace.exp (s • X) 0 0)
      ((continuous_matrix_entry 0 0).comp hcont)
      (fun s ↦ lorentz_entry_zero_zero_ne_zero (hO s)) (by simp) t
  have hdet : (NormedSpace.exp (t • X)).det = 1 :=
    (sq_eq_one_iff.mp
      (det_sq_eq_one_of_transpose_mul_eta_mul (p := 1) (q := 3) (hO t))).resolve_right
      fun h ↦ by linarith
  rw [mem_lorentzSO0GLSubgroup_iff, mem_indefSpecialOrthogonalGLSubgroup_iff,
    mem_indefOrthogonalGroup_iff, TauCeti.expUnit_coe]
  exact ⟨⟨hdet, hO t⟩, lorentz_entry_zero_zero_ge_one (hO t) h00_pos⟩

/-- **The Lie algebra of `SO₀(1, 3)`** is `𝔬(1, 3) = {X | Xᵀ η + η X = 0}`, the same as that of
`O(1, 3)`. -/
theorem unitsLieAlgebraLieEquiv_symm_mem_lorentzSO0_iff (X : Matrix (Fin 4) (Fin 4) ℝ) :
    (unitsLieAlgebraLieEquiv (R := Matrix (Fin 4) (Fin 4) ℝ)).symm X ∈
        lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix (Fin 4) (Fin 4) ℝ)) lorentzSO0GLSubgroup ↔
      isPseudoOrthogonalLieAlg 1 3 X := by
  rw [← unitsLieAlgebraLieEquiv_symm_mem_indefOrthogonal_iff,
    unitsLieAlgebraLieEquiv_symm_mem_lieSubalgebraOfSubgroup_iff isClosed_lorentzSO0GLSubgroup,
    unitsLieAlgebraLieEquiv_symm_mem_lieSubalgebraOfSubgroup_iff
      (isClosed_indefOrthogonalGroup 1 3)]
  exact ⟨fun h t ↦ (mem_indefSpecialOrthogonalGLSubgroup_iff.mp
      (mem_lorentzSO0GLSubgroup_iff.mp (h t)).left).right,
    expUnit_smul_mem_lorentzSO0GLSubgroup⟩

/-- `𝔬(1, 3)` is six-dimensional: an element is determined by its six entries above the
diagonal. -/
private def pseudoOrthogonalLieAlgEquivFin6 :
    pseudoOrthogonalLieAlgSubmodule 1 3 ≃ₗ[ℝ] (Fin 6 → ℝ) where
  toFun A := ![A.val 0 1, A.val 0 2, A.val 0 3, A.val 1 2, A.val 1 3, A.val 2 3]
  invFun v :=
    ⟨!![0, v 0, v 1, v 2;
        v 0, 0, v 3, v 4;
        v 1, -v 3, 0, v 5;
        v 2, -v 4, -v 5, 0], by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [etaMatrix, etaDiag, Matrix.mul_apply, Fin.sum_univ_succ]⟩
  map_add' A B := by ext k; fin_cases k <;> rfl
  map_smul' c A := by ext k; fin_cases k <;> rfl
  left_inv A := by
    apply Subtype.ext
    ext i j
    have hij : A.val j i * etaDiag 1 3 j + etaDiag 1 3 i * A.val i j = 0 := by
      have h := congrFun (congrFun A.property i) j
      simpa only [Matrix.add_apply, etaMatrix, Matrix.mul_diagonal, Matrix.diagonal_mul,
        Matrix.transpose_apply, Matrix.zero_apply] using h
    fin_cases i <;> fin_cases j <;>
      dsimp only [etaDiag, Matrix.of_apply, Fin.isValue] at hij ⊢ <;>
      norm_num at hij ⊢ <;>
      linarith
  right_inv v := by ext k; fin_cases k <;> rfl

/-- The real dimension of `Lie(SO₀(1, 3))` is `6`. -/
theorem finrank_lorentzSO0LieModel : Module.finrank ℝ lorentzSO0LieModel = 6 :=
  ((lieSubalgebraLinearEquiv lorentzSO0GLSubgroup (pseudoOrthogonalLieAlgSubmodule 1 3)
    unitsLieAlgebraLieEquiv_symm_mem_lorentzSO0_iff).trans
      pseudoOrthogonalLieAlgEquivFin6).finrank_eq.trans (Module.finrank_fin_fun ℝ)

/-! ### The Lie group `SL(2, ℂ)`, as a real Lie group -/

/-- The embedded image of `SL(2, ℂ)` inside `GL(2, ℂ)`. -/
abbrev sl2CGLSubgroup : Subgroup (Matrix.GeneralLinearGroup (Fin 2) ℂ) :=
  (Matrix.SpecialLinearGroup.toGL :
    Matrix.SpecialLinearGroup (Fin 2) ℂ →* Matrix.GeneralLinearGroup (Fin 2) ℂ).range

/-- Real model vector space of `SL(2, ℂ)`. -/
abbrev sl2CLieModel : Type :=
  (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ)) sl2CGLSubgroup).toSubmodule

/-- Embedded Lie-subgroup data on `sl2CGLSubgroup ≤ GL(2, ℂ)` over `ℝ`. -/
def sl2CEmbeddedData :
    EmbeddedLieSubgroupData 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ) sl2CGLSubgroup sl2CLieModel :=
  EmbeddedLieSubgroupData.ofIsClosed (I := 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ))
    (TauCeti.Lie.isClosed_range_toGL (n := Fin 2) (𝕂 := ℂ))

/-- Canonical homeomorphism `SL(2, ℂ) ≃ₜ sl2CGLSubgroup`. -/
def sl2CHomeomorphGL : Matrix.SpecialLinearGroup (Fin 2) ℂ ≃ₜ sl2CGLSubgroup where
  toFun g := ⟨Matrix.SpecialLinearGroup.toGL g, ⟨g, rfl⟩⟩
  invFun u := ⟨u.val.val, by obtain ⟨g, hg⟩ := u.property; simp [← hg]⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext (Units.ext rfl)
  continuous_toFun := Matrix.SpecialLinearGroup.continuous_toGL.subtype_mk _
  continuous_invFun :=
    (Units.continuous_val.comp continuous_subtype_val).subtype_mk fun u ↦ by
      obtain ⟨g, hg⟩ := u.property; simp [← hg]

/-- Embedded manifold atlas on `sl2CGLSubgroup`. -/
scoped instance instChartedSpaceSL2CGLSubgroup :
    ChartedSpace sl2CLieModel sl2CGLSubgroup :=
  sl2CEmbeddedData.chartedSpace

/-- Smooth real Lie-group structure on `sl2CGLSubgroup`. -/
scoped instance instLieGroupSL2CGLSubgroup :
    LieGroup 𝓘(ℝ, sl2CLieModel) ∞ sl2CGLSubgroup :=
  sl2CEmbeddedData.lieGroup

/-- Smooth manifold atlas on `SL(2, ℂ)` pulled back from `GL(2, ℂ)`. -/
scoped instance instChartedSpaceSL2C :
    ChartedSpace sl2CLieModel (Matrix.SpecialLinearGroup (Fin 2) ℂ) :=
  sl2CHomeomorphGL.isLocalHomeomorph.chartedSpaceComap

/-- Normed additive group structure on `sl2CLieModel`. -/
scoped instance instNormedAddCommGroupSL2CLieModel : NormedAddCommGroup sl2CLieModel :=
  inferInstance

/-- Real normed space structure on `sl2CLieModel`. -/
scoped instance instNormedSpaceSL2CLieModel : NormedSpace ℝ sl2CLieModel :=
  inferInstance

/-- Smooth (`C^∞`) real Lie-group structure on `SL(2, ℂ)`. -/
scoped instance instLieGroupSL2C :
    LieGroup 𝓘(ℝ, sl2CLieModel) ∞ (Matrix.SpecialLinearGroup (Fin 2) ℂ) :=
  sl2CHomeomorphGL.isLocalHomeomorph.lieGroup_chartedSpaceComap
    fun a b ↦ Subtype.ext (Units.ext (by
      -- Multiplication in `SL(2, ℂ)` maps to multiplication in `GL(2, ℂ)`.
      change (a * b).val = a.val * b.val
      exact Matrix.SpecialLinearGroup.coe_mul a b))

/-- Finite-dimensionality of `sl2CLieModel`. -/
scoped instance instFiniteDimensionalSL2CLieModel : FiniteDimensional ℝ sl2CLieModel :=
  finiteDimensional_lieSubalgebraOfSubgroup _

/-- The real vector space of traceless complex `2 × 2` matrices. -/
private abbrev sl2RealSubmodule : Submodule ℝ (Matrix (Fin 2) (Fin 2) ℂ) :=
  (LieAlgebra.SpecialLinear.sl (Fin 2) ℂ).toSubmodule.restrictScalars ℝ

/-- `𝔰𝔩(2, ℂ)` is six-dimensional over `ℝ`: a traceless matrix is determined by the real and
imaginary parts of three of its entries. -/
private def sl2RealSubmoduleEquivFin6 : sl2RealSubmodule ≃ₗ[ℝ] (Fin 6 → ℝ) where
  toFun A :=
    ![(A.val 0 0).re, (A.val 0 0).im, (A.val 0 1).re, (A.val 0 1).im,
      (A.val 1 0).re, (A.val 1 0).im]
  invFun v :=
    ⟨!![⟨v 0, v 1⟩, ⟨v 2, v 3⟩; ⟨v 4, v 5⟩, ⟨-v 0, -v 1⟩], by
      -- Unfold membership in the traceless `2 × 2` complex matrix submodule.
      change (!![⟨v 0, v 1⟩, ⟨v 2, v 3⟩; ⟨v 4, v 5⟩, ⟨-v 0, -v 1⟩] :
        Matrix (Fin 2) (Fin 2) ℂ).trace = 0
      simp [Matrix.trace, Fin.sum_univ_two, Complex.ext_iff]⟩
  map_add' A B := by ext k; fin_cases k <;> simp
  map_smul' c A := by ext k; fin_cases k <;> simp
  left_inv A := by
    apply Subtype.ext
    have htr0 : A.val.trace = 0 := A.property
    have htr : A.val 0 0 + A.val 1 1 = 0 := by
      simpa [Matrix.trace, Fin.sum_univ_two] using htr0
    have h11 : A.val 1 1 = -A.val 0 0 := eq_neg_of_add_eq_zero_right htr
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Complex.ext_iff, h11]
  right_inv v := by ext k; fin_cases k <;> rfl

/-- The real dimension of `Lie(SL(2, ℂ))` is `6`. -/
theorem finrank_sl2CLieModel : Module.finrank ℝ sl2CLieModel = 6 :=
  ((lieSubalgebraLinearEquiv sl2CGLSubgroup sl2RealSubmodule
    (TauCeti.Lie.unitsLieAlgebraLieEquiv_symm_mem_lieSubalgebraOfSubgroup_iff_mem_sl
      (n := Fin 2) (𝕂 := ℂ))).trans sl2RealSubmoduleEquivFin6).finrank_eq.trans
    (Module.finrank_fin_fun ℝ)

/-! ### The covering homomorphism `ρ : SL(2, ℂ) → SO₀(1, 3)` is smooth (Proposition 11.1)

Proposition 11.1 of the thesis constructs the two-to-one covering homomorphism
`rhoLorentz : SL(2, ℂ) → SO₀(1, 3)`; its topological content is `rhoLorentz_isCoveringMap`.
A continuous homomorphism of Lie groups is automatically smooth, and a smooth homomorphism that
is a local homeomorphism is a local diffeomorphism, so the covering is one of Lie groups. -/

/-- The Lorentz covering homomorphism `rhoLorentz : SL(2, ℂ) → SO₀(1, 3)` as a smooth (`C^∞`)
Lie-group morphism (via automatic smoothness of continuous homomorphisms). -/
def rhoLorentzSmooth :
    ContMDiffMonoidMorphism 𝓘(ℝ, sl2CLieModel) 𝓘(ℝ, lorentzSO0LieModel) ∞
      (Matrix.SpecialLinearGroup (Fin 2) ℂ) LorentzSO0 :=
  rhoLorentz.toContMDiffMonoidMorphism 𝓘(ℝ, sl2CLieModel) 𝓘(ℝ, lorentzSO0LieModel)

/-- **Smoothness of `rhoLorentz`**: `rhoLorentz : SL(2, ℂ) → SO₀(1, 3)` is `C^∞`. -/
theorem contMDiff_rhoLorentz :
    ContMDiff 𝓘(ℝ, sl2CLieModel) 𝓘(ℝ, lorentzSO0LieModel) ∞ rhoLorentz :=
  TauCeti.Lie.contMDiff_of_continuous_monoidHom rhoLorentz rhoLorentz.continuous

/-- **Local diffeomorphism property of `rhoLorentz`** (Proposition 11.1):
`rhoLorentz : SL(2, ℂ) → SO₀(1, 3)` is a smooth (`C^∞`) local diffeomorphism everywhere, because
it is a homomorphism of Lie groups and a covering map (`rhoLorentz_isCoveringMap`). -/
theorem isLocalDiffeomorph_rhoLorentz :
    IsLocalDiffeomorph 𝓘(ℝ, sl2CLieModel) 𝓘(ℝ, lorentzSO0LieModel) ∞ rhoLorentz :=
  rhoLorentz.toMonoidHom.isLocalDiffeomorph_of_isLocalHomeomorph _ _
    rhoLorentz_isCoveringMap.isLocalHomeomorph

end Papers.arxiv_math_ph_0106007
