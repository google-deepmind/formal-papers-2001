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

public import Papers.arxiv_math_ph_0106007.LorentzToGLPos
public import Papers.arxiv_math_ph_0106007.ReductionInvariance

import TauCeti.AlgebraicTopology.SemilocallySimplyConnected.Covering
import TauCeti.Geometry.Manifold.LocallyContractible
import TauCeti.Topology.Covering.Homeomorph

/-!
# Metric independence of spinor structures (the Corollary of Section 8)

Let `M` be a 4-manifold with oriented frame bundle `F⁺M`, a principal `GL⁺(4, ℝ)` bundle. A
Lorentz metric on `M` (together with a time orientation) is a reduction of `F⁺M` to a Lorentz
structure, a principal `SO₀(1, 3)` bundle. The Corollary of Section 8 of
`arXiv:math-ph/0106007v2` states:

> A spinor structure exists for the Lorentz structure if and only if the oriented frame bundle
> `F⁺M` has a `GL̃⁺(4, ℝ)` spinor structure. In this case, every such spinor structure is a
> reduction of a spinor structure for `F⁺M`.

In particular the existence and the classification of spinor structures do not depend on the
Lorentz metric. The Corollary follows from Propositions 8.3 and 8.4 (module
`ReductionInvariance`) because the inclusion `SO₀(1, 3) → GL⁺(4, ℝ)` induces an isomorphism of
fundamental groups (`lorentzToGLPos_pi1_bijective`, module `LorentzToGLPos`).

Throughout, `R` is a principal `SO₀(1, 3)` bundle and `P` a principal `GL⁺(4, ℝ)` bundle over
the same base `M`, and `κ : PrincipalReduction lorentzToGLPos R P` exhibits `R` as a reduction
of `P`.

## Main declarations

* `GLPosCover4`, `rhoGLPos4`, `rhoGLPos4_isCoveringMap`: the universal covering group
  `GL̃⁺(4, ℝ)` of `GL⁺(4, ℝ)` and its covering homomorphism.
* `lorentz_spinorStructure_iff_orientedFrame`: the first sentence of the Corollary, for any
  simply connected covering group of `GL⁺(4, ℝ)`;
  `lorentz_spinorStructure_iff_orientedFrame_universalCover` is the case `GL̃⁺(4, ℝ)`.
* `lorentzSpinorStructuresEquivOrientedFrame`: the resulting bijection
  `SpinorStructureClasses rhoLorentz R ≃ SpinorStructureClasses rhoGLPos4 P`.
* `lorentzSpinorStructure_isReduction`: the second sentence of the Corollary.
* `trivialLorentzToGLPosReduction`: a reduction of the trivial oriented frame bundle over `ℝ⁴`,
  showing that the hypothesis `κ` can be satisfied.
-/

public section

noncomputable section

open Bundle TauCeti TauCeti.PrincipalBundle

namespace Papers.arxiv_math_ph_0106007

/-! ### Topology of `GL⁺(4, ℝ)` -/

/-- Open subset `{f ∈ ℝ^(4×4) | det(of f) > 0}` of the normed space `Fin 4 × Fin 4 → ℝ`. -/
private def glPos4OpenMat : TopologicalSpace.Opens (Fin 4 × Fin 4 → ℝ) :=
  ⟨{f | 0 < (Matrix.of (fun i j ↦ f (i, j))).det},
    isOpen_lt continuous_const
      (Continuous.matrix_det (continuous_matrix fun i j ↦ continuous_apply (i, j)))⟩

/-- Homeomorphism `GL⁺(4, ℝ) ≃ₜ {f ∈ ℝ^(4×4) | det(of f) > 0}`. -/
private def glPos4HomeomorphOpenMat : GLPos 4 ≃ₜ glPos4OpenMat where
  toFun g := ⟨fun ij ↦ g.val.val ij.fst ij.snd, mem_glPos_iff.mp g.property⟩
  invFun A := ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero
      (Matrix.of fun i j ↦ A.val (i, j)) A.property.ne', by
    rw [mem_glPos_iff]
    exact A.property⟩
  left_inv g := by
    apply Subtype.ext; apply Units.ext; ext i j
    rfl
  right_inv A := by
    apply Subtype.ext; funext ⟨i, j⟩
    rfl
  continuous_toFun := by
    have hval : Continuous (fun g : Matrix.GeneralLinearGroup (Fin 4) ℝ ↦
        (g : Matrix (Fin 4) (Fin 4) ℝ)) :=
      @Units.continuous_val (Matrix (Fin 4) (Fin 4) ℝ) _ _
    exact Continuous.subtype_mk
      (continuous_pi fun ij : Fin 4 × Fin 4 ↦
        (continuous_apply_apply ij.fst ij.snd).comp
          (hval.comp continuous_subtype_val)) _
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    rw [Units.continuous_iff]
    have hmat : Continuous fun A : glPos4OpenMat ↦ Matrix.of (fun i j ↦ A.val (i, j)) :=
      continuous_matrix fun i j ↦ (continuous_apply (i, j)).comp continuous_subtype_val
    refine ⟨hmat, ?_⟩
    have hinv_eq : (fun A : glPos4OpenMat ↦
        (Matrix.GeneralLinearGroup.mkOfDetNeZero
          (Matrix.of fun i j ↦ A.val (i, j)) A.property.ne').inv) =
        fun A : glPos4OpenMat ↦
          ((Matrix.of fun i j ↦ A.val (i, j)).det)⁻¹ •
            Matrix.adjugate (Matrix.of fun i j ↦ A.val (i, j)) := by
      funext A
      simp [Matrix.GeneralLinearGroup.mkOfDetNeZero, Matrix.inv_def]
    -- Rewrite `Units.inv` explicitly via `det⁻¹ • adjugate`.
    change Continuous fun A : glPos4OpenMat ↦
      (Matrix.GeneralLinearGroup.mkOfDetNeZero
        (Matrix.of fun i j ↦ A.val (i, j)) A.property.ne').inv
    rw [hinv_eq]
    exact (Continuous.inv₀ hmat.matrix_det (fun A ↦ A.property.ne')).smul hmat.matrix_adjugate


/-- `SO(4)` is path-connected, as the continuous image of `SU(2) × SU(2)`. -/
private lemma so4_pathConnectedSpace :
    PathConnectedSpace (Matrix.specialOrthogonalGroup (Fin 4) ℝ) :=
  rhoSU2Prod_surjective.pathConnectedSpace rhoSU2Prod.continuous

/-- The space of traceless symmetric `4 × 4` real matrices is path-connected, because it is
convex. -/
private lemma tracelessSelfAdjoint_pathConnectedSpace :
    PathConnectedSpace {X : selfAdjoint (Matrix (Fin 4) (Fin 4) ℝ) //
      Matrix.trace (X : Matrix (Fin 4) (Fin 4) ℝ) = 0} := by
  let S : Set (Matrix (Fin 4) (Fin 4) ℝ) := {A | A ∈ selfAdjoint _ ∧ Matrix.trace A = 0}
  have hconv : Convex ℝ S := by
    intro A hA B hB a b _ _ _
    refine ⟨?_, by simp [hA.right, hB.right]⟩
    have hA1 : star A = A := selfAdjoint.mem_iff.mp hA.left
    have hB1 : star B = B := selfAdjoint.mem_iff.mp hB.left
    rw [selfAdjoint.mem_iff]
    simp [star_add, star_smul, hA1, hB1]
  have : PathConnectedSpace S :=
    isPathConnected_iff_pathConnectedSpace.mp (hconv.isPathConnected ⟨0, by simp [S]⟩)
  -- Repackage the subset `S` of matrices as the iterated subtype.
  let f : S → {X : selfAdjoint (Matrix (Fin 4) (Fin 4) ℝ) //
      Matrix.trace (X : Matrix (Fin 4) (Fin 4) ℝ) = 0} :=
    fun A ↦ ⟨⟨A.val, A.property.left⟩, A.property.right⟩
  have hf : Function.Surjective f := fun X ↦ ⟨⟨X.val.val, X.val.property, X.property⟩, rfl⟩
  exact hf.pathConnectedSpace
    (Continuous.subtype_mk (Continuous.subtype_mk continuous_subtype_val _) _)

/-- `GL⁺(4, ℝ)` is path-connected. By the polar decomposition of Proposition B.1 it is
homeomorphic to the product of `SO(4)`, the traceless symmetric matrices and the positive
reals, each of which is path-connected. -/
theorem glPos4_pathConnectedSpace : PathConnectedSpace (GLPos 4) := by
  have := so4_pathConnectedSpace
  have := tracelessSelfAdjoint_pathConnectedSpace
  have : PathConnectedSpace (Matrix.SpecialLinearGroup (Fin 4) ℝ) :=
    (slRealCartanHomeomorph (Fin 4)).surjective.pathConnectedSpace
      (slRealCartanHomeomorph (Fin 4)).continuous
  have : PathConnectedSpace {r : ℝ // 0 < r} :=
    isPathConnected_iff_pathConnectedSpace.mp ((convex_Ioi (0 : ℝ)).isPathConnected ⟨1, one_pos⟩)
  exact (slRealProdPosHomeomorphGLPos 4 (by norm_num)).surjective.pathConnectedSpace
    (slRealProdPosHomeomorphGLPos 4 (by norm_num)).continuous

/-- `GL⁺(4, ℝ)` is locally path-connected (as an open subset of `ℝ^(4×4)`). -/
theorem glPos4_locallyPathConnectedSpace : LocallyPathConnectedSpace (GLPos 4) := by
  have hU : LocallyPathConnectedSpace glPos4OpenMat :=
    glPos4OpenMat.isOpen.isOpenEmbedding_subtypeVal.isLocalHomeomorph.locallyPathConnectedSpace
  exact glPos4HomeomorphOpenMat.isOpenEmbedding.isLocalHomeomorph.locallyPathConnectedSpace

/-- `GL⁺(4, ℝ)` is semilocally simply connected (as an open subset of `ℝ^(4×4)`). -/
theorem glPos4_semilocallySimplyConnectedSpace : SemilocallySimplyConnectedSpace (GLPos 4) := by
  have hM : StronglyLocallyContractibleSpace (Fin 4 × Fin 4 → ℝ) :=
    (modelWithCornersSelf ℝ (Fin 4 × Fin 4 → ℝ)).stronglyLocallyContractibleSpace
  have hU : StronglyLocallyContractibleSpace glPos4OpenMat :=
    ChartedSpace.stronglyLocallyContractibleSpace (Fin 4 × Fin 4 → ℝ) glPos4OpenMat
  exact glPos4HomeomorphOpenMat.isCoveringMap.semilocallySimplyConnectedSpace

/-- The universal covering group `GL̃⁺(4, ℝ)` of `GL⁺(4, ℝ)` (Section 8 Corollary). -/
abbrev GLPosCover4 : Type := TauCeti.UniversalCover (1 : GLPos 4)

/-- `GL̃⁺(4, ℝ)` is a topological group. -/
scoped instance instIsTopologicalGroupGLPosCover4 : IsTopologicalGroup GLPosCover4 := by
  have := glPos4_locallyPathConnectedSpace
  have := glPos4_semilocallySimplyConnectedSpace
  infer_instance

/-- `GL̃⁺(4, ℝ)` is simply connected. -/
scoped instance instSimplyConnectedSpaceGLPosCover4 : SimplyConnectedSpace GLPosCover4 := by
  have := glPos4_pathConnectedSpace
  have := glPos4_locallyPathConnectedSpace
  have := glPos4_semilocallySimplyConnectedSpace
  infer_instance

/-- `GL̃⁺(4, ℝ)` is locally path-connected. -/
scoped instance instLocallyPathConnectedSpaceGLPosCover4 :
    LocallyPathConnectedSpace GLPosCover4 := by
  have := glPos4_locallyPathConnectedSpace
  have := glPos4_semilocallySimplyConnectedSpace
  infer_instance

/-- The universal covering homomorphism `ρ : GL̃⁺(4, ℝ) →ₜ* GL⁺(4, ℝ)` (Section 8 Corollary). -/
def rhoGLPos4 : GLPosCover4 →ₜ* GLPos 4 :=
  have := glPos4_locallyPathConnectedSpace
  have := glPos4_semilocallySimplyConnectedSpace
  TauCeti.UniversalCover.projHom

/-- `rhoGLPos4 : GL̃⁺(4, ℝ) →ₜ* GL⁺(4, ℝ)` is a covering map. -/
theorem rhoGLPos4_isCoveringMap : IsCoveringMap rhoGLPos4 := by
  have := glPos4_pathConnectedSpace
  have := glPos4_locallyPathConnectedSpace
  have := glPos4_semilocallySimplyConnectedSpace
  exact TauCeti.UniversalCover.isCoveringMap_projHom (G := GLPos 4)

/-! ### The Corollary of Section 8 -/

variable {M : Type} [TopologicalSpace M]
  {R : M → Type} [TopologicalSpace (TotalSpace LorentzSO0 R)] [∀ m, TopologicalSpace (R m)]
  [FiberBundle LorentzSO0 R] [∀ m, MulAction LorentzSO0ᵐᵒᵖ (R m)] [PrincipalBundle LorentzSO0 R]
  {P : M → Type} [TopologicalSpace (TotalSpace (GLPos 4) P)] [∀ m, TopologicalSpace (P m)]
  [FiberBundle (GLPos 4) P] [∀ m, MulAction (GLPos 4)ᵐᵒᵖ (P m)] [PrincipalBundle (GLPos 4) P]
  [PathConnectedSpace (TotalSpace (GLPos 4) P)]
  [LocallyPathConnectedSpace (TotalSpace (GLPos 4) P)]
  [SemilocallySimplyConnectedSpace (TotalSpace (GLPos 4) P)]

section Existence

variable [PathConnectedSpace (TotalSpace LorentzSO0 R)]
  [LocallyPathConnectedSpace (TotalSpace LorentzSO0 R)]
  [SemilocallySimplyConnectedSpace (TotalSpace LorentzSO0 R)]

/-- **The Corollary of Section 8, first sentence.** Let the Lorentz structure `R`, a principal
`SO₀(1, 3)` bundle, be a reduction of the oriented frame bundle `P = F⁺M`, a principal
`GL⁺(4, ℝ)` bundle. Then a spinor structure exists for `R` (with spin group `SL(2, ℂ)`) if and
only if a spinor structure exists for `P`, with respect to any simply connected covering group
`ρG : G̃ → GL⁺(4, ℝ)`. -/
theorem lorentz_spinorStructure_iff_orientedFrame
    {Gtilde : Type} [Group Gtilde] [TopologicalSpace Gtilde] [IsTopologicalGroup Gtilde]
    [SimplyConnectedSpace Gtilde] [LocallyPathConnectedSpace Gtilde]
    {ρG : Gtilde →ₜ* GLPos 4} (hρG : IsCoveringMap ρG)
    (κ : PrincipalReduction lorentzToGLPos R P) (r₀ : TotalSpace LorentzSO0 R) :
    Nonempty (ConnectedSpinorStructure rhoLorentz R) ↔
      Nonempty (ConnectedSpinorStructure ρG P) := by
  have := locallyPathConnectedSpace_SL2C
  have := glPos4_pathConnectedSpace
  exact reduction_exists_spinorStructure_iff rhoLorentz_isCoveringMap hρG κ
    lorentzToGLPos_pi1_bijective r₀

/-- **The Corollary of Section 8, first sentence**, for the universal covering group: a spinor
structure exists for the Lorentz structure `R` if and only if the oriented frame bundle `P` has
a `GL̃⁺(4, ℝ)` spinor structure. -/
theorem lorentz_spinorStructure_iff_orientedFrame_universalCover
    (κ : PrincipalReduction lorentzToGLPos R P) (r₀ : TotalSpace LorentzSO0 R) :
    Nonempty (ConnectedSpinorStructure rhoLorentz R) ↔
      Nonempty (ConnectedSpinorStructure rhoGLPos4 P) :=
  lorentz_spinorStructure_iff_orientedFrame rhoGLPos4_isCoveringMap κ r₀

/-- **The Corollary of Section 8, as a bijection.** Equivalence classes of spinor structures for
the Lorentz structure `R` correspond bijectively to equivalence classes of `GL̃⁺(4, ℝ)` spinor
structures for the oriented frame bundle `P`. This is Proposition 8.4 applied to the reduction
`κ`; the hypothesis `hiR` says that the fibre inclusion `SO₀(1, 3) → R` is injective on `π₁`,
which by Proposition 7.7 holds as soon as a spinor structure exists. -/
def lorentzSpinorStructuresEquivOrientedFrame
    (κ : PrincipalReduction lorentzToGLPos R P) (r₀ : TotalSpace LorentzSO0 R)
    (hiR : Function.Injective (fibreInclusionStar r₀)) :
    SpinorStructureClasses rhoLorentz R ≃ SpinorStructureClasses rhoGLPos4 P := by
  have := locallyPathConnectedSpace_SL2C
  have := glPos4_pathConnectedSpace
  exact reductionSpinorStructuresEquiv rhoLorentz_isCoveringMap rhoGLPos4_isCoveringMap κ
    lorentzToGLPos_pi1_bijective r₀ hiR

end Existence

/-- **The Corollary of Section 8, second sentence.** Every spinor structure `S` for the Lorentz
structure `R` is a reduction of a `GL̃⁺(4, ℝ)` spinor structure `Q` for the oriented frame
bundle `P`: there is a reduction `κ̃` of `Q` to `S` along the lift `SL(2, ℂ) → GL̃⁺(4, ℝ)` of the
inclusion of structure groups, compatible with the spinor maps, `u_Q ∘ κ̃ = κ ∘ u_S`.

The spinor structure `Q` is the one constructed in Section 7.2 from the image in
`π₁(P, κ r₀)` of the subgroup `(u_S)_* π₁(S, s₀)` of `π₁(R, r₀)`. -/
theorem lorentzSpinorStructure_isReduction
    (κ : PrincipalReduction lorentzToGLPos R P) (S : ConnectedSpinorStructure rhoLorentz R) :
    ∃ (Q : ConnectedSpinorStructure rhoGLPos4 P)
      (κt : PrincipalReduction
        (liftCoveringHom rhoGLPos4_isCoveringMap lorentzToGLPos (ρH := rhoLorentz)).val
        S.Q Q.Q),
      ∀ s, Q.uTotal (κt.toTotalMap s) = κ.toTotalMap (S.uTotal s) := by
  have := locallyPathConnectedSpace_SL2C
  have := glPos4_pathConnectedSpace
  -- Base points `s₀ ∈ S`, `r₀ = u_S s₀ ∈ R` and `κ r₀ ∈ P`.
  obtain ⟨s₀⟩ := S.pathConnected.nonempty
  let r₀ := S.uTotal s₀
  -- By Propositions 7.7 and 7.8, the fibre inclusion is injective on `π₁` and
  -- `(u_S)_* π₁(S, s₀)` is a complement of the image of `π₁(SO₀(1, 3))` in `π₁(R, r₀)`.
  have hiR : Function.Injective (fibreInclusionStar r₀) :=
    S.fibreInclusion_injective rhoLorentz_isCoveringMap s₀
  have hsplitR : IsSplittingSubgroup (fibreInclusionStar r₀).range (S.uStar rfl).range :=
    S.disjoint_and_sup_eq_top s₀
  -- Transport both facts to `P` along the isomorphism `π₁(R, r₀) ≃ π₁(P, κ r₀)` of Lemma 8.2.
  have hiP : Function.Injective (fibreInclusionStar (κ.toTotalMap r₀)) :=
    (reduction_fibreInclusion_injective_iff κ lorentzToGLPos_pi1_bijective r₀).mp hiR
  let K_P : Subgroup π₁(TotalSpace (GLPos 4) P, κ.toTotalMap r₀) :=
    (S.uStar rfl).range.map (reductionPi1MulEquiv κ lorentzToGLPos_pi1_bijective r₀).toMonoidHom
  have hsplitP : IsSplittingSubgroup (fibreInclusionStar (κ.toTotalMap r₀)).range K_P :=
    (reduction_isSplittingSubgroup_iff κ lorentzToGLPos_pi1_bijective r₀ _).mp hsplitR
  -- The spinor structure `Q` for `P` classified by the complement `K_P`.
  let Q : ConnectedSpinorStructure rhoGLPos4 P :=
    { toSpinorStructure := SpinorStructure.ofSplittingSubgroup rhoGLPos4_isCoveringMap
        (κ.toTotalMap r₀) hiP K_P hsplitP
      pathConnected := ofSplittingSubgroup_pathConnected rhoGLPos4_isCoveringMap
        (κ.toTotalMap r₀) hiP K_P hsplitP
      locallyPathConnected := ofSplittingSubgroup_locallyPathConnected rhoGLPos4_isCoveringMap
        (κ.toTotalMap r₀) hiP K_P hsplitP }
  let q₀ : TotalSpace GLPosCover4 Q.Q :=
    ofSplittingSubgroupBasepoint rhoGLPos4_isCoveringMap (κ.toTotalMap r₀) hiP K_P hsplitP
  have hq₀ : Q.uTotal q₀ = κ.toTotalMap r₀ :=
    ofSplittingSubgroup_uTotal_basepoint rhoGLPos4_isCoveringMap (κ.toTotalMap r₀) hiP K_P hsplitP
  have hrange : (Q.uStar hq₀).range = K_P :=
    ofSplittingSubgroup_range rhoGLPos4_isCoveringMap (κ.toTotalMap r₀) hiP K_P hsplitP
  -- Since `κ_* (u_S)_* π₁(S, s₀) = (u_Q)_* π₁(Q, q₀)`, the map `κ ∘ u_S` lifts through `u_Q`.
  have hmatch : (S.uStar rfl).range.map (FundamentalGroup.mapOfEq κ.toTotalMap rfl) ≤
      (Q.uStar hq₀).range := by
    rw [hrange, ← reductionPi1MulEquiv_toMonoidHom κ lorentzToGLPos_pi1_bijective r₀]
  obtain ⟨κt, hκt⟩ := reductionSpinorStructureLift rhoGLPos4_isCoveringMap κ S Q rfl hq₀ hmatch
  exact ⟨Q, κt, hκt⟩

/-- A reduction along `lorentzToGLPos` exists: the trivial `SO₀(1, 3)` bundle over `ℝ⁴` is a
reduction of the trivial `GL⁺(4, ℝ)` bundle. This shows that the hypothesis `κ` of the theorems
above can be satisfied. -/
def trivialLorentzToGLPosReduction :
    PrincipalReduction lorentzToGLPos
      (Bundle.Trivial (Fin 4 → ℝ) LorentzSO0)
      (Bundle.Trivial (Fin 4 → ℝ) (GLPos 4)) :=
  PrincipalReduction.ofTrivial (M := Fin 4 → ℝ) lorentzToGLPos

end Papers.arxiv_math_ph_0106007
