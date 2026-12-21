# Formalization of `arxiv:math-ph/0106007`

> This formalization is of v2 of the paper on arXiv (see [`formalization.yaml`](formalization.yaml) for details). The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Classifying Spinor Structures*
- **Author(s)**: Kim Morrison
- **Copyright**: Copyright © 2001 Kim Morrison (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/math-ph/0106007 (`arXiv:math-ph/0106007v2`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This standalone Lean 4 package formalizes *Classifying Spinor Structures* (Kim Morrison, Honours Thesis, University of New South Wales, 2001, `arXiv:math-ph/0106007v2`). It consists of 31 modules and 20,054 lines of Lean, built on Mathlib, TauCeti and PaperLib, with no `sorry` and using only the standard Lean axioms.

The thesis asks when a principal `G`-bundle `P → M` admits a *spinor structure*, that is, a principal `G̃`-bundle `Q → M` for the simply connected covering group `ρ : G̃ → G` together with a `ρ`-equivariant bundle map `u : Q → P`, and how many inequivalent spinor structures there are. Its answer is in terms of fundamental groups:

- **Existence Theorem (Section 7).** `P` has a spinor structure if and only if `i_* : π₁(G) → π₁(P)` is injective and its image has a complement `K` in `π₁(P)`.
- **Classification Theorem (Section 7).** When one exists, the inequivalent spinor structures correspond to the homomorphisms `π₁(M) → π₁(G)`, and so to the elements of `H¹(M; π₁(G))`; for the Lorentz group this is `H¹(M; ℤ₂)`.
- **Corollary (Section 8).** A Lorentz structure has a spinor structure if and only if the oriented frame bundle has one, so existence does not depend on the metric.

The thesis then lifts connections to the spinor structure (Section 9), studies when the inequivalent spinor structures are isomorphic as bundles (Section 10), and works out the consequences for two-spinors and the Dirac equation (Sections 11 to 14). All of this, together with the differential geometry of Part I that it rests on (principal bundles, frame bundles, connections, covariant derivatives, metric connections), is formalized here.

### Headline theorems

The statements below are copied from the Lean sources, omitting the standing instance
hypotheses on `M`, `G`, `G̃` and `P` (topological groups, `G̃` simply connected, `P` a principal
`G`-bundle with path connected, locally path connected and semilocally simply connected total
space).

**Existence Theorem** ([`SpinorClassification.lean`](Papers/arxiv_math_ph_0106007/SpinorClassification.lean)):

```lean
theorem exists_spinorStructure_iff (hρ : IsCoveringMap ρ) (p₀ : TotalSpace G P) :
    Nonempty (ConnectedSpinorStructure ρ P) ↔
      Function.Injective (fibreInclusionStar p₀) ∧
        ∃ K : Subgroup π₁(TotalSpace G P, p₀),
          IsSplittingSubgroup (fibreInclusionStar p₀).range K
```

**Classification Theorem**, in the two forms given in the thesis, and Proposition 7.15 for the Lorentz group:

```lean
def spinorStructuresEquivHom (hρ : IsCoveringMap ρ) (p₀ : TotalSpace G P)
    (S₀ : ConnectedSpinorStructure ρ P) :
    SpinorStructureClasses ρ P ≃ (π₁(M, p₀.proj) →* π₁(G, 1))

def spinorStructuresEquivCohomology (hρ : IsCoveringMap ρ) (p₀ : TotalSpace G P)
    (S₀ : ConnectedSpinorStructure ρ P) :
    SpinorStructureClasses ρ P ≃ H¹(M; Additive π₁(G, 1))

def lorentzSpinorStructuresEquivCohomologyZMod2
    (p₀ : TotalSpace LorentzSO0 P) (S₀ : ConnectedSpinorStructure rhoLorentz P) :
    SpinorStructureClasses rhoLorentz P ≃ H¹(M; ZMod 2)
```

**Corollary of Section 8** ([`MetricIndependence.lean`](Papers/arxiv_math_ph_0106007/MetricIndependence.lean)), where `R` is a principal `SO₀(1, 3)`-bundle, `P` a principal `GL⁺(4, ℝ)`-bundle, and `ρG : G̃ → GL⁺(4, ℝ)` a simply connected covering group:

```lean
theorem lorentz_spinorStructure_iff_orientedFrame (hρG : IsCoveringMap ρG)
    (κ : PrincipalReduction lorentzToGLPos R P) (r₀ : TotalSpace LorentzSO0 R) :
    Nonempty (ConnectedSpinorStructure rhoLorentz R) ↔
      Nonempty (ConnectedSpinorStructure ρG P)
```

Throughout, `π₁(X, x)` is notation for `FundamentalGroup X x`, `H¹(M; A)` is the first singular cohomology of `M` with coefficients in `A`, `fibreInclusionStar p₀` is `i_* : π₁(G, 1) → π₁(P, p₀)`, and `SpinorStructureClasses ρ P` is the set of equivalence classes of connected spinor structures on `P`.

### Module Map

The modules follow the three parts of the thesis and its appendices. Result numbers are those of the compiled thesis; definitions, lemmas and propositions share one counter in each section, and corollaries and the named theorems are unnumbered.

**Shared**

| Module | Contents |
| :--- | :--- |
| [`Notation`](Papers/arxiv_math_ph_0106007/Notation.lean) | The notation `π₁(X, x)` and `H¹(M; A)` |

**Part I: Geometry of Orthonormal Structures (Sections 1 to 5, Appendix C)**

| Module | Contents |
| :--- | :--- |
| [`PrincipalBundleFoundations`](Papers/arxiv_math_ph_0106007/PrincipalBundleFoundations.lean) | Definition 1.1, Lemma 1.2; product bundles (Subsection 2.5); reductions (Subsection 4.2); Proposition 4.2; Lemma C.2 |
| [`IndefiniteOrthogonalGroups`](Papers/arxiv_math_ph_0106007/IndefiniteOrthogonalGroups.lean) | Section 3: the form `η` and the groups `O(p, q)`, `SO(p, q)`, `SO₀(1, 3)` |
| [`MatrixLieGroups`](Papers/arxiv_math_ph_0106007/MatrixLieGroups.lean) | Lie group structures on `O(p, q)`, `SO(p, q)`, `SO₀(1, 3)`, `SL(2, ℂ)`; the Lie algebra `𝔬(p, q)` (Subsection 3.4); smoothness of `ρ` |
| [`FrameAndMetricBundles`](Papers/arxiv_math_ph_0106007/FrameAndMetricBundles.lean) | Subsections 4.1 to 4.3, fibrewise: Definition 4.1, orientations, frames, the actions of `GL(n, ℝ)`, `O(p, q)` and `SO(p, q)` |
| [`LocalSectionBundles`](Papers/arxiv_math_ph_0106007/LocalSectionBundles.lean) | Smooth principal bundles built from local sections (the construction behind Lemma 1.2) |
| [`LinearFrameBundle`](Papers/arxiv_math_ph_0106007/LinearFrameBundle.lean) | Subsection 1.3: the frame bundle `FM` as a smooth principal `GL(n, ℝ)`-bundle |
| [`GramSchmidt`](Papers/arxiv_math_ph_0106007/GramSchmidt.lean) | Subsection 4.3: smooth local orthonormal frames in signature `(p, q)` |
| [`OrthonormalFrameBundles`](Papers/arxiv_math_ph_0106007/OrthonormalFrameBundles.lean) | Subsection 4.3: the bundles of orthonormal and oriented orthonormal frames, as reductions of `FM` |
| [`PrincipalConnections`](Papers/arxiv_math_ph_0106007/PrincipalConnections.lean) | Subsections 5.1 and 5.2: Definition 5.1, Proposition 5.2 and its Corollaries, Lemma 5.3, Propositions 5.5 and 5.6; Lemmas C.1 and C.3 |
| [`ConnectionExtensions`](Papers/arxiv_math_ph_0106007/ConnectionExtensions.lean) | Appendix C.2: smooth reductions and Proposition C.4 |
| [`SmoothFrameReductions`](Papers/arxiv_math_ph_0106007/SmoothFrameReductions.lean) | Subsection 4.3 in the smooth category: metrics and orientations from smooth reductions of `FM`, and conversely |
| [`CovariantDerivatives`](Papers/arxiv_math_ph_0106007/CovariantDerivatives.lean) | Subsection 5.3: covariant derivatives on associated bundles, Equation (5.10); Proposition 5.8 |
| [`BilinearForms`](Papers/arxiv_math_ph_0106007/BilinearForms.lean) | The representation of `GL(n, ℝ)` on bilinear forms, used for the metric tensor |
| [`MetricConnections`](Papers/arxiv_math_ph_0106007/MetricConnections.lean) | Subsection 5.4: Proposition 5.7 and the Corollary of Proposition 5.8 |

**Part II: Spinor Structure Classification (Sections 6 to 10)**

| Module | Contents |
| :--- | :--- |
| [`CoveringSpaces`](Papers/arxiv_math_ph_0106007/CoveringSpaces.lean) | Section 6: Proposition 6.3, Definition 6.4, the Classification of Covering Spaces Theorem and its Corollary, Proposition 6.7 |
| [`SplittingSubgroups`](Papers/arxiv_math_ph_0106007/SplittingSubgroups.lean) | Lemmas 7.13 and 7.16: complements of a central subgroup, and `Hom(π₁(M), A) ≃ H¹(M; A)` |
| [`SpinorStructures`](Papers/arxiv_math_ph_0106007/SpinorStructures.lean) | Section 7 through Subsection 7.1: spinor structures, Lemma 7.1, Proposition 7.2, Definition 7.3, Propositions 7.4 to 7.8; also Propositions 7.11 and 7.12 |
| [`SubgroupQuotientAction`](Papers/arxiv_math_ph_0106007/SubgroupQuotientAction.lean) | Subsection 7.2: the action of `G̃` on the covering space of `P` attached to `K ≤ π₁(P)` |
| [`SpinorConstruction`](Papers/arxiv_math_ph_0106007/SpinorConstruction.lean) | Subsection 7.2: Proposition 7.9 and Lemma 7.10 |
| [`SpinorClassification`](Papers/arxiv_math_ph_0106007/SpinorClassification.lean) | The Existence Theorem and the Classification Theorem; Proposition 7.15; the two spinor structures over `ℝ³ × S¹` |
| [`ReductionInvariance`](Papers/arxiv_math_ph_0106007/ReductionInvariance.lean) | Section 8: Lemmas 8.1 and 8.2, Propositions 8.3 and 8.4 |
| [`SO4Covering`](Papers/arxiv_math_ph_0106007/SO4Covering.lean) | The double cover `SU(2) × SU(2) → SO(4)`, used for the Corollary of Section 8 |
| [`LorentzToGLPos`](Papers/arxiv_math_ph_0106007/LorentzToGLPos.lean) | The inclusion `SO₀(1, 3) → GL⁺(4, ℝ)` is an isomorphism on `π₁` |
| [`MetricIndependence`](Papers/arxiv_math_ph_0106007/MetricIndependence.lean) | The Corollary of Section 8 |
| [`SpinorConnections`](Papers/arxiv_math_ph_0106007/SpinorConnections.lean) | Section 9: Propositions 9.1 to 9.4; Proposition 10.4; the Maurer-Cartan computation of Subsection 14.1 |
| [`BundleClassification`](Papers/arxiv_math_ph_0106007/BundleClassification.lean) | Section 10 and Subsection 10.1: the Corollary of Geroch, realisable homomorphisms, Proposition 10.3, the Conjecture |

**Part III: Implications for the Dirac Equation and Physics (Sections 11 to 14)**

| Module | Contents |
| :--- | :--- |
| [`LorentzCovering`](Papers/arxiv_math_ph_0106007/LorentzCovering.lean) | Section 11: Proposition 11.1, the covering homomorphism `ρ : SL(2, ℂ) → SO₀(1, 3)` |
| [`SpinorAlgebraAndDirac`](Papers/arxiv_math_ph_0106007/SpinorAlgebraAndDirac.lean) | Section 12: Propositions 12.1 to 12.3. Section 14: Proposition 14.1 and the example of Subsection 14.1 |
| [`SpinorCovariantDerivatives`](Papers/arxiv_math_ph_0106007/SpinorCovariantDerivatives.lean) | Section 13: Propositions 13.1 and 13.2 |

**Appendices A and B**

| Module | Contents |
| :--- | :--- |
| [`LieGroupTopology`](Papers/arxiv_math_ph_0106007/LieGroupTopology.lean) | Lemma A.1, the Corollaries of Appendix A.1, Appendix A.3; Proposition B.1 |

## Main Results

| Thesis | Statement | Lean declarations | Module |
| :--- | :--- | :--- | :--- |
| Definition 1.1, Lemma 1.2 | Principal bundles; local sections and local trivialisations | `localSectionEquivTrivialization`, `LocalSection.isEquivariant_toTrivialization` | `PrincipalBundleFoundations` |
| Subsection 1.3 | The frame bundle as a smooth principal bundle | `LinearFrame`, `linearFrameLocalSectionData` | `FrameAndMetricBundles`, `LinearFrameBundle` |
| Subsection 2.5 | Product of principal bundles over a common base | `prodPrincipalTriv`, `prodBundle_action_free`, `prodBundle_action_transitive` | `PrincipalBundleFoundations` |
| Section 3 | The groups `O(p, q)`, `SO(p, q)`, `SO₀(1, 3)` and the Lie algebra `𝔬(p, q)` | `IndefOrthogonalGroup`, `IndefSpecialOrthogonalGroup`, `LorentzSO0`, `indefOrthogonalGroupLieAlgebraEquiv` | `IndefiniteOrthogonalGroups`, `MatrixLieGroups` |
| Definition 4.1, Subsections 4.1 to 4.3 | Metrics and orientations as reductions of the frame bundle, in both directions | `PseudoRiemannianMetric`, `ManifoldOrientation`, `exists_localSmoothOrthonormalFrame`, `orthonormalFrameReduction`, `orientedOrthonormalFrameReduction`, `orthonormalFrameSmoothReduction`, `orientedOrthonormalFrameSmoothReduction`, `pseudoRiemannianMetricOfSmoothReduction`, `manifoldOrientationOfSmoothReduction` | `FrameAndMetricBundles`, `GramSchmidt`, `OrthonormalFrameBundles`, `SmoothFrameReductions` |
| Subsection 4.2, Proposition 4.2 | Reductions; the isomorphism of associated bundles | `PrincipalReduction`, `associatedBundleReductionEquiv`, `associatedBundleReductionLinearEquiv`, `associatedBundleReductionHomeomorph` | `PrincipalBundleFoundations` |
| Definition 5.1 | Connection forms | `PrincipalConnectionForm`, `PrincipalConnectionForm.apply_vertical` | `PrincipalConnections` |
| Proposition 5.2 and its Corollaries | Existence of connections, on principal bundles, frame bundles and their reductions | `exists_principalConnectionForm`, `exists_frameBundle_connectionForm`, `exists_reducedFrameBundle_connectionForm`, `exists_orthonormalFrame_connectionForm`, `exists_orientedOrthonormalFrame_connectionForm` | `PrincipalConnections` |
| Lemma 5.3 | The horizontal lifting map determines the connection form | `PrincipalConnectionForm.isCompl_vertical_horizontal`, `PrincipalConnectionForm.horizontalLift`, `PrincipalConnectionForm.eq_verticalLinearEquiv_symm_sub_horizontalLift` | `PrincipalConnections` |
| Proposition 5.5 | The connection form in a local trivialisation | `pullback_localTriv_connectionForm` | `PrincipalConnections` |
| Proposition 5.6 | The difference of two connections (corrected, see below) | `connectionForm_sub_vertical_eq_zero`, `connectionForm_sub_equivariant`, `connectionForm_sub_changeOfSection` | `PrincipalConnections` |
| Subsection 5.3, Equation (5.10) | Covariant derivatives on associated bundles | `covariantDeriv`, `covariantDeriv_eq_mk`, `covariantDeriv_localSection`, `parallelTransport_const_of_covariantDeriv_eq_zero` | `CovariantDerivatives` |
| Proposition 5.7 | Metric connections are the connections reducing to `O(p, q)` | `metric_connection_iff_so_valued`, `metric_connection_of_extendOfReduction`, `metric_connection_iff_exists_reductionConnection` | `MetricConnections` |
| Proposition 5.8 and its Corollary | Invariant tensors are parallel; `∇_a g_{bc} = 0` | `invariantAssociatedSection`, `covariantDeriv_invariantAssociatedSection`, `invariantAssociatedSection_parallelTransport`, `covariantDeriv_metricTensor_eq_zero`, `covariantDeriv_orientedMetricTensor_eq_zero`, `metricTensor_parallelTransport` | `CovariantDerivatives`, `MetricConnections` |
| Proposition 6.3, Definition 6.4 | Manifold structure on a covering space; equivalence of coverings | `CoveringEquiv`, `coveringManifold_isManifold`, `coveringManifold_isLocalDiffeomorph`, `coveringManifold_unique` | `CoveringSpaces` |
| Classification of Covering Spaces Theorem and its Corollary | Coverings correspond to subgroups of `π₁`; universal covers | `classificationOfCoveringSpaces_exists`, `classificationOfCoveringSpaces_equiv`, `universalCover_exists`, `universalCover_unique` | `CoveringSpaces` |
| Proposition 6.7 | The universal covering group of a Lie group | `universalCover_lieGroup_isCoveringMap`, `universalCover_mul_unique`, `universalCoverLieAlgebraEquiv` | `CoveringSpaces` |
| Definition of a spinor structure, Lemma 7.1, Proposition 7.2, Definition 7.3 | Spinor structures and their equivalence; `u` is a covering map | `SpinorStructure`, `SpinorStructure.Equiv`, `SpinorStructure.isCoveringMap_uTotal`, `SpinorStructure.not_nonempty_spinorStructure_of_simplyConnected` | `SpinorStructures` |
| Propositions 7.4, 7.5, 7.7, 7.8, Lemma 7.6 | Necessary conditions: `π₁(P) = K × I` | `SpinorStructure.piQMulEquivPiM`, `SpinorStructure.piPRestrictMulEquiv`, `fundamentalGroup_fibreInclusion_mem_center`, `SpinorStructure.fibreInclusion_injective`, `SpinorStructure.disjoint_and_sup_eq_top`, `SpinorStructure.piPMulEquivProd` | `SpinorStructures` |
| Proposition 7.9, Lemma 7.10 | Sufficient conditions: the spinor structure attached to a complement `K` | `coverAct`, `SpinorStructure.ofSplittingSubgroup`, `ofSplittingSubgroupTotalSpaceHomeomorph`, `ofSplittingSubgroup_range` | `SubgroupQuotientAction`, `SpinorConstruction` |
| Propositions 7.11, 7.12, Lemmas 7.13, 7.16 | Equivalent spinor structures have the same `K`; complements and homomorphisms; `H¹` | `SpinorStructure.equiv_iff_coveringEquiv`, `SpinorStructure.equiv_iff_range_eq`, `splittingSubgroupsEquivMonoidHom`, `homFundamentalGroupEquivCohomology` | `SpinorStructures`, `SplittingSubgroups` |
| **Existence Theorem** (Section 7) |  | `exists_spinorStructure_iff` | `SpinorClassification` |
| **Classification Theorem** (Section 7), Proposition 7.15 | Spinor structures correspond to `Hom(π₁(M), π₁(G))` and to `H¹(M; π₁(G))` | `spinorStructuresEquivSplittingSubgroups`, `spinorStructuresEquivHom`, `spinorStructuresEquivCohomology`, `spinorStructuresEquivCohomologyZMod2`, `lorentzSpinorStructuresEquivCohomologyZMod2`, `so3SpinorStructuresEquivCohomologyZMod2`, `s1Trivial_not_equiv_s1Twisted` | `SpinorClassification` |
| Lemmas 8.1, 8.2 | The exact sequence of a principal bundle; reductions and `π₁` | `principalBundle_exact_seq_pi2_to_pi1`, `reduction_commutes_boundary`, `reductionPi1MulEquiv` | `ReductionInvariance` |
| Propositions 8.3, 8.4 | Existence and classification are invariant under reduction | `reduction_exists_spinorStructure_iff`, `reductionSpinorStructuresEquiv`, `reductionSpinorStructureLift` | `ReductionInvariance` |
| **Corollary** (Section 8) | Metric independence | `blkSO3_SO4_pi1_bijective`, `lorentzToGLPos_pi1_bijective`, `GLPosCover4`, `rhoGLPos4_isCoveringMap`, `lorentz_spinorStructure_iff_orientedFrame`, `lorentz_spinorStructure_iff_orientedFrame_universalCover`, `lorentzSpinorStructuresEquivOrientedFrame`, `lorentzSpinorStructure_isReduction` | `LorentzToGLPos`, `MetricIndependence` |
| Proposition 9.1 | Lifting a connection to the spinor structure | `SpinorStructure.toSmoothSpinorMap`, `isConnectionForm_lift_iff`, `PrincipalConnectionForm.liftToSpinor` | `SpinorConnections` |
| Proposition 9.2 and its Corollary | `ker ρ` is central, and lies in `ker Ad` | `ker_le_center_of_isCoveringMap`, `ker_le_ker_adjoint` | `SpinorConnections` |
| Proposition 9.3 | Every spinor connection descends uniquely | `PrincipalConnectionForm.pushDown`, `PrincipalConnectionForm.liftToSpinor_pushDown`, `PrincipalConnectionForm.pushDown_unique` | `SpinorConnections` |
| Proposition 9.4 | Horizontal lifts of curves correspond | `spinor_horizontalLift_comp`, `spinor_horizontalCurve_comp` | `SpinorConnections` |
| Corollary of Geroch (Subsection 10.1) | Spinor structure if and only if parallelisable, given that `SL(2, ℂ)`-bundles are trivial | `isTrivialPrincipalBundle_iff_globalSection`, `geroch_trivial_of_spinorStructure`, `geroch_lorentz_iff_parallelisable` | `BundleClassification` |
| Realisable homomorphisms, Proposition 10.3 | Triviality of the spinor bundle of a twisted spinor structure | `IsRealisable`, `trivialBundle_spinorStructure_trivial_iff_realisable` | `BundleClassification` |
| Conjecture (Subsection 10.1) | Stated as a `Prop`, with the remark on the centre | `SpinorBundleTrivialityConjecture`, `realisable_center_bundleEquiv` | `BundleClassification` |
| Proposition 10.4 | The connection of a twisted spinor structure | `twistedTrivial_connectionForm_apply`, `twistedTrivial_flatConnection_apply`, `s1ExampleL_eq_sl2RotZ_maurerCartan` | `SpinorConnections` |
| Proposition 11.1 | The two to one covering homomorphism `SL(2, ℂ) → SO₀(1, 3)` | `rhoLorentz`, `rhoLorentz_surjective`, `rhoLorentz_ker`, `rhoLorentz_isCoveringMap`, `rhoLorentz_fiber_card`, `contMDiff_rhoLorentz`, `isLocalDiffeomorph_rhoLorentz` | `LorentzCovering`, `MatrixLieGroups` |
| Propositions 12.1, 12.2, 12.3 | World tensors as spin tensors; `η = ε ε̄` | `jmath_comp_iota_intertwines`, `worldTensorEmbeddingLinearEquiv`, `worldTensorEmbeddingHomeomorph`, `minkowskiEta_eq_eps_mul_ceps` | `SpinorAlgebraAndDirac` |
| Propositions 13.1, 13.2 | The spinor covariant derivative; `∇_a ε_{BC} = 0` | `worldTensor_spinor_covariantDeriv_compat`, `worldTensor_spinor_parallelTransport_deriv_compat`, `sl2_preserves_epsMat`, `covariantDeriv_spinorEps_eq_zero`, `spinorEps_parallelTransport` | `SpinorCovariantDerivatives` |
| Proposition 14.1, Subsection 14.1 | The Dirac equation in two-spinor form; the twisted Dirac equation over `ℝ³ × S¹` | `diracGamma_anticomm`, `dirac_gamma_iff_spinor`, `dirac_gamma_iff_spinor_fderiv`, `s1ExampleL`, `s1ExampleLSpinor`, `s1ExampleContractedD`, `s1Example_contractedD_vals`, `s1Example_twisted_dirac_iff_spinor` | `SpinorAlgebraAndDirac` |
| Lemma A.1, Corollaries of Appendix A.1, Appendix A.3 | `π₁(G)` is abelian; `π₁(SO(3)) ≃ ℤ₂`; `π₁(SO₀(1, 3)) ≃ ℤ₂` | `fundamentalGroup_topologicalGroup_comm`, `rhoSU2_isCoveringMap`, `fundamentalGroupSO3MulEquiv`, `fundamentalGroupLorentzSO0MulEquiv` | `LieGroupTopology` |
| Proposition B.1 | Polar decompositions of `SL(n, ℂ)`, `SL(n, ℝ)`, `GL⁺(n, ℝ)` | `slComplexCartanHomeomorph`, `slRealCartanHomeomorph`, `suHomotopyEquivSLComplex`, `soHomotopyEquivSLReal`, `slRealProdPosHomeomorphGLPos` | `LieGroupTopology` |
| Lemmas C.1, C.2, C.3, Proposition C.4 | Partitions of unity, a relatively compact cover, the elevator property, extending a connection from a reduction | `exists_smoothPartitionOfUnity`, `exists_locallyFinite_relativelyCompact_trivializing_cover`, `PrincipalConnectionForm.horizontalLift_op_smul`, `PrincipalConnectionForm.extendOfReduction`, `PrincipalConnectionForm.extendOfReduction_horizontalLift` | `PrincipalConnections`, `PrincipalBundleFoundations`, `ConnectionExtensions` |

The hypotheses of the results on metric connections and on the spinor covariant derivative are jointly satisfiable: `flat_metricTensor_covariantDeriv_witness`, `flat_minkowski_metricConnection_witness`, `flatMinkowski_worldTensor_spinor_covariantDeriv_witness`, `flatMinkowski_spinorEps_covariantDeriv_witness` check them on flat Minkowski space.

## Formalization Notes

### Topological and smooth categories

The thesis works throughout with smooth manifolds and Lie groups, but the arguments of Section 1, Subsections 2.5, 4.2 and 4.4, and Sections 7, 8 and 10 use only topology. The formalization follows the arguments:

- Section 1, Subsections 2.5, 4.2 and 4.4, and Sections 7, 8 and 10 are formalized for topological principal bundles and covering spaces. In particular `IsRealisable` in Section 10 asks for a continuous map `M → G`. The results hold in this generality, and apply to the smooth objects of the thesis.
- Subsections 1.3, 4.1 and 4.3, Section 5, Propositions 6.3 and 6.7, Section 9, Subsection 10.2, Section 13 and Appendix C are formalized for smooth manifolds, Lie groups and smooth principal connections (`PrincipalConnectionForm`). `SpinorStructure.toSmoothSpinorMap` passes from a spinor structure in the topological sense, on smooth bundles, to the smooth data these sections need.

A *connected* spinor structure (`ConnectedSpinorStructure`) is a spinor structure whose total space is path connected and locally path connected; the Existence and Classification Theorems are stated for these, as the thesis assumes its manifolds connected.

### Differences from the source

The following slips in the thesis were found during formalization. In each case the formal statement is the corrected one.

1. **Definition 4.1 (index range, and `p`, `q` zero).** The thesis describes the diagonal matrix `η` of signature `(p, q)` as having entries `-1` for `p + 1 ≤ i = j ≤ q`, where `p + 1 ≤ i = j ≤ p + q` is meant (as printed the range omits `i = 4` in signature `(1, 3)` and is empty in signature `(3, 1)`), and asks for "positive integers `p, q`" although the Riemannian signature `(n, 0)` is used immediately afterwards. We take `p q : ℕ`, with `+1` for `i < p` and `-1` for `p ≤ i < p + q` (`etaDiag`, `etaMatrix`, `PseudoRiemannianMetric`).
2. **Proposition 5.6 (change of local section).** The statement writes `σ₁^*(ω - ω)` and `σ₂^*(ω - ω)`, which vanish identically, where `σ₁^*(ω - ω')` and `σ₂^*(ω - ω')` are meant. It also gives the transformation under `σ₂(m) = σ₁(m) g(m)` as `A ↦ g(m) A g(m)⁻¹ = Ad(g(m)) A` where `A ↦ g(m)⁻¹ A g(m) = Ad(g(m)⁻¹) A` is correct. For non-abelian `G` these differ: with `g = [[1, 1], [0, 1]]` in `GL(2, ℝ)` and `A = [[1, 0], [0, 0]]` one has `g⁻¹ A g = [[1, 1], [0, 0]]` but `g A g⁻¹ = [[1, -1], [0, 0]]`. The thesis's own proof, through `(R_g)^*(ω - ω') = Ad(g⁻¹)(ω - ω')`, gives `Ad(g(m)⁻¹)`. We prove the corrected law as `connectionForm_sub_changeOfSection`.
3. **Equation (14.2) (normalisation).** The display before Equation (14.2) defines the Dirac matrices `γ^μ` with a prefactor `1/√2`, and Equation (14.2) states `(1/2)(γ^μ γ^ν + γ^ν γ^μ) = -η^{μν} I`. With the matrices as displayed one finds `γ^μ γ^ν + γ^ν γ^μ = -η^{μν} I`, without the factor `1/2` (`diracGamma_anticomm`). Proposition 14.1 itself uses the displayed matrices and the two-spinor equations (14.4a), (14.4b), and holds exactly as stated (`dirac_gamma_iff_spinor`, `dirac_gamma_iff_spinor_fderiv`).
4. **Subsection 14.1 (a sign from lowering spinor indices).** In the example on `ℝ³ × S¹`, from `L_4{}^0{}_0 = +i/2` and `L_4{}^1{}_1 = -i/2` (with the world index `4` covariant, so `L^4 = -L_4`), Equation (12.6) gives the contravariant spinor components `L^{00'} = -L_4/√2` and `L^{11'} = +L_4/√2`. The thesis writes these values with lowered indices, as `L_{00'}` and `L_{11'}`, without applying Equation (12.3) (`z_0 = -z^1`, `z_1 = z^0`), which exchanges `(00')` with `(11')` and so changes the sign. The contracted term is therefore `D_{1'}{}^0 = -D_{0'}{}^1 = -i/(2√2)`, where the thesis has `+i/(2√2)`. (An earlier display in the same subsection also leaves `1` in place of `0` on two diagonal entries when differentiating `g(x) g_t(x)⁻¹` at `t = 0`; the calculation that follows uses the correct traceless generator.) We define the lowered tensor `s1ExampleLSpinor`, prove the corrected values in `s1Example_contractedD_vals`, and check them against the gamma-matrix form of the Dirac equation in `s1Example_twisted_dirac_iff_spinor`.
5. **Proposition 12.3 (proof).** One line of the proof writes `1/√2` where `1/2` is meant. The statement is correct and is proved as printed (`minkowskiEta_eq_eps_mul_ceps`).

### Results of the thesis that are not formalized

Some results are quoted in the thesis from the literature without proof, and rest on theory not yet available in Mathlib or TauCeti. They are left out, and nothing here depends on them as an axiom.

- **Proposition 5.4** (existence and uniqueness of horizontal lifts of curves) needs an existence theorem for ordinary differential equations on manifolds. Everything the thesis derives from horizontal lifts is formalized for an arbitrary given `C¹` horizontal curve: the horizontal lifting map `σ_x`, its elevator property (Lemma C.3), the covariant derivative and its local formula (Equation (5.10)), and the statements about parallel transport in Propositions 5.7, 5.8, 9.4, 13.1 and 13.2.
- **Propositions 6.5 and 6.6** (smooth and continuous homotopy classes of paths agree) need smooth approximation of continuous maps.
- **Proposition 7.14** (the obstruction to a spinor structure is the second Stiefel-Whitney class) needs characteristic classes.
- **Propositions 10.1 and 10.2** (classification of bundles over a noncompact 4-manifold by obstruction theory) are used in the thesis to show that every principal `SL(2, ℂ)`-bundle over a noncompact 4-manifold is trivial. Geroch's Corollary is therefore stated with that triviality as a hypothesis (`geroch_trivial_of_spinorStructure`, `geroch_lorentz_iff_parallelisable`). The Conjecture of Subsection 10.1 is a `Prop`, `SpinorBundleTrivialityConjecture`, and is not assumed anywhere.
- **Appendix A.2** (the fundamental group of `SO₀(p, q)` in general, by induction on fibrations over spheres). The cases the thesis uses, `SO(3)`, `SO(4)`, `SO₀(1, 3)` and `GL⁺(4, ℝ)`, are proved directly.
