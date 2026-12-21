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

public import Papers.arxiv_math_ph_0106007.ConnectionExtensions
public import Papers.arxiv_math_ph_0106007.PrincipalConnections

/-!
# Metrics and orientations as smooth reductions of the frame bundle

Subsection 4.3 of `arXiv:math-ph/0106007v2` identifies a metric of signature `(p, q)` on a
manifold `M` with a reduction of the frame bundle `F(M)` to `O(p, q)`, and a metric together
with an orientation with a reduction to `SO(p, q)`. This module proves both directions in the
smooth category, for reductions in the sense of `SmoothPrincipalReduction`.

## Main declarations

* `orthonormalFrameSmoothReduction`, `orientedOrthonormalFrameSmoothReduction`: the bundles of
  orthonormal and of oriented orthonormal frames of a pseudo-Riemannian metric of signature
  `(p, q)` are smooth reductions of the frame bundle to `O(p, q)` and to `SO(p, q)`.
* `SmoothPrincipalReduction.toFiberFrame`: the frame of `T_m M` attached by a smooth reduction
  of the frame bundle to a point of the reduced bundle over `m`.
* `pseudoRiemannianMetricOfSmoothReduction`: conversely, a smooth reduction of the frame bundle
  to `O(p, q)` determines a metric of signature `(p, q)`, namely the one for which the frames
  of the reduction are orthonormal (`pseudoRiemannianMetricOfSmoothReduction_apply`).
* `manifoldOrientationOfSmoothReduction`: a smooth reduction to `SO(p, q)` determines an
  orientation, for which the frames of the reduction are positively oriented
  (`manifoldOrientationOfSmoothReduction_isPositivelyOriented`).

## Strategy for the converse

The pointwise constructions `metricBilinOfReduction` and `volumeFormOfReduction` of the module
`FrameAndMetricBundles` do not depend on the frame chosen in the fibre. Smoothness is checked
near a point `x` by choosing a smooth local section `σ` of the reduced bundle: in the tangent
bundle trivialization at `x`, the inverse of the frame `r (σ y)` is given by a matrix `A y`
depending smoothly on `y` (`exists_smooth_local_invFrameMatrix_of_reduction`), and the metric
and the volume form are the pullbacks of `η` and of the determinant along `A y`.
-/

public section

noncomputable section

open Bundle MulOpposite Set Topology
open TauCeti TauCeti.PrincipalBundle
open scoped ContDiff Manifold Matrix.Norms.Operator

namespace Papers.arxiv_math_ph_0106007

section SmoothFrameReductions

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

attribute [local instance] Matrix.linftyOpTopologicalSpace

/-! ### Subsection 4.3: the orthonormal frame bundles are smooth reductions -/

/-- **Subsection 4.3 (a metric gives a smooth `O(p, q)`-reduction)**: the inclusion of the
orthonormal frames of a metric `g` of signature `(p, q)` into all frames is a smooth reduction
of the frame bundle `LinearFrame I (p + q) M` to `O(p, q)`. -/
def orthonormalFrameSmoothReduction {p q : ℕ} [Fact (Module.finrank ℝ E = p + q)]
    (g : PseudoRiemannianMetric I p q M) :
    SmoothPrincipalReduction I 𝓘(ℝ, indefOrthogonalLieModel p q)
      𝓘(ℝ, Matrix (Fin (p + q)) (Fin (p + q)) ℝ)
      (indefOrthogonalInclHom p q).toMonoidHom
      (OrthonormalFrame I g) (LinearFrame I (p + q) M) where
  toFun z := ManifoldTotalSpace.homeomorph (Matrix.GeneralLinearGroup (Fin (p + q)) ℝ)
    (LinearFrame I (p + q) M)
    ⟨((ManifoldTotalSpace.homeomorph (IndefOrthogonalGroup p q)
        (OrthonormalFrame I g)).symm z).proj,
      ((ManifoldTotalSpace.homeomorph (IndefOrthogonalGroup p q)
        (OrthonormalFrame I g)).symm z).snd.val⟩
  contMDiff := contMDiff_orthonormalFrameReduction I g
  hom_contMDiff := contMDiff_indefOrthogonalGroup_subtypeVal p q
  proj_eq z := by simp only [manifoldProj, Homeomorph.symm_apply_apply]
  equivariant z h := by
    obtain ⟨⟨m, f⟩, rfl⟩ :=
      (ManifoldTotalSpace.homeomorph (IndefOrthogonalGroup p q) (OrthonormalFrame I g)).surjective z
    rw [ManifoldTotalSpace.smul_homeomorph, Homeomorph.symm_apply_apply,
      Homeomorph.symm_apply_apply]
    exact (ManifoldTotalSpace.smul_homeomorph (op h.val)
      (⟨m, f.val⟩ : TotalSpace (Matrix.GeneralLinearGroup (Fin (p + q)) ℝ)
        (LinearFrame I (p + q) M))).symm

/-- **Subsection 4.3 (a metric and an orientation give a smooth `SO(p, q)`-reduction)**: the
inclusion of the oriented orthonormal frames of a metric `g` and an orientation `ori` into all
frames is a smooth reduction of the frame bundle `LinearFrame I (p + q) M` to `SO(p, q)` (for
`p + q > 0`). -/
def orientedOrthonormalFrameSmoothReduction {p q : ℕ} [NeZero (p + q)]
    [Fact (Module.finrank ℝ E = p + q)]
    (g : PseudoRiemannianMetric I p q M) (ori : ManifoldOrientation I (p + q) M) :
    SmoothPrincipalReduction I 𝓘(ℝ, indefSpecialOrthogonalLieModel p q)
      𝓘(ℝ, Matrix (Fin (p + q)) (Fin (p + q)) ℝ)
      (indefSpecialOrthogonalInclHom p q).toMonoidHom
      (OrientedOrthonormalFrame I g ori) (LinearFrame I (p + q) M) where
  toFun z := ManifoldTotalSpace.homeomorph (Matrix.GeneralLinearGroup (Fin (p + q)) ℝ)
    (LinearFrame I (p + q) M)
    ⟨((ManifoldTotalSpace.homeomorph (IndefSpecialOrthogonalGroup p q)
        (OrientedOrthonormalFrame I g ori)).symm z).proj,
      ((ManifoldTotalSpace.homeomorph (IndefSpecialOrthogonalGroup p q)
        (OrientedOrthonormalFrame I g ori)).symm z).snd.val⟩
  contMDiff := contMDiff_orientedOrthonormalFrameReduction I g ori
  hom_contMDiff := contMDiff_indefSpecialOrthogonalGroup_toGL p q
  proj_eq z := by simp only [manifoldProj, Homeomorph.symm_apply_apply]
  equivariant z h := by
    obtain ⟨⟨m, f⟩, rfl⟩ :=
      (ManifoldTotalSpace.homeomorph (IndefSpecialOrthogonalGroup p q)
        (OrientedOrthonormalFrame I g ori)).surjective z
    rw [ManifoldTotalSpace.smul_homeomorph, Homeomorph.symm_apply_apply,
      Homeomorph.symm_apply_apply]
    exact (ManifoldTotalSpace.smul_homeomorph (op (Matrix.SpecialLinearGroup.toGL h.val))
      (⟨m, f.val⟩ : TotalSpace (Matrix.GeneralLinearGroup (Fin (p + q)) ℝ)
        (LinearFrame I (p + q) M))).symm

/-! ### The frames of a smooth reduction of the frame bundle -/

section ToFiberFrame

variable {n : ℕ} [Fact (Module.finrank ℝ E = n)]
  {EK HK K : Type*} [NormedAddCommGroup EK] [NormedSpace ℝ EK] [TopologicalSpace HK]
  {IK : ModelWithCorners ℝ EK HK} [Group K] [TopologicalSpace K] [ChartedSpace HK K]
  {OM : M → Type*} [TopologicalSpace (TotalSpace K OM)] [∀ m, TopologicalSpace (OM m)]
  [FiberBundle K OM] [∀ m, MulAction Kᵐᵒᵖ (OM m)] [PrincipalBundle K OM]
  {ι : K →* Matrix.GeneralLinearGroup (Fin n) ℝ}
  (r : SmoothPrincipalReduction I IK 𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ) ι OM (LinearFrame I n M))

/-- A smooth reduction maps the fibre over `m` to the fibre over `m`. -/
private lemma SmoothPrincipalReduction.proj_symm_toFun (m : M) (f : OM m) :
    ((ManifoldTotalSpace.homeomorph (Matrix.GeneralLinearGroup (Fin n) ℝ)
      (LinearFrame I n M)).symm
      (r.toFun (ManifoldTotalSpace.homeomorph K OM ⟨m, f⟩))).proj = m := by
  simpa only [manifoldProj, Homeomorph.symm_apply_apply] using
    r.proj_eq (ManifoldTotalSpace.homeomorph K OM ⟨m, f⟩)

/-- The fibrewise map `OM m → LinearFrame I n M m` underlying a smooth reduction of the frame
bundle `LinearFrame I n M`. -/
def SmoothPrincipalReduction.toFiberFrame (m : M) (f : OM m) : LinearFrame I n M m :=
  r.proj_symm_toFun I m f ▸ ((ManifoldTotalSpace.homeomorph (Matrix.GeneralLinearGroup (Fin n) ℝ)
    (LinearFrame I n M)).symm (r.toFun (ManifoldTotalSpace.homeomorph K OM ⟨m, f⟩))).snd

private lemma SmoothPrincipalReduction.homeomorph_symm_eq_toFiberFrame (m : M) (f : OM m) :
    (ManifoldTotalSpace.homeomorph (Matrix.GeneralLinearGroup (Fin n) ℝ)
        (LinearFrame I n M)).symm (r.toFun (ManifoldTotalSpace.homeomorph K OM ⟨m, f⟩)) =
      ⟨m, r.toFiberFrame I m f⟩ := by
  refine TotalSpace.ext (r.proj_symm_toFun I m f) ?_
  dsimp only [SmoothPrincipalReduction.toFiberFrame]
  exact (eqRec_heq (r.proj_symm_toFun I m f) _).symm

/-- The frames of a reduction are equivariant along the group homomorphism `ι`. -/
private lemma SmoothPrincipalReduction.toFiberFrame_equivariant (m : M) (f : OM m) (k : K) :
    r.toFiberFrame I m (op k • f) = op (ι k) • r.toFiberFrame I m f := by
  have h1 : (ManifoldTotalSpace.homeomorph (Matrix.GeneralLinearGroup (Fin n) ℝ)
      (LinearFrame I n M)).symm (r.toFun (ManifoldTotalSpace.homeomorph K OM ⟨m, op k • f⟩)) =
      ⟨m, op (ι k) • r.toFiberFrame I m f⟩ := by
    rw [← ManifoldTotalSpace.smul_homeomorph (op k) (⟨m, f⟩ : TotalSpace K OM), r.equivariant]
    have h2 : r.toFun (ManifoldTotalSpace.homeomorph K OM ⟨m, f⟩) =
        ManifoldTotalSpace.homeomorph (Matrix.GeneralLinearGroup (Fin n) ℝ)
          (LinearFrame I n M) ⟨m, r.toFiberFrame I m f⟩ := by
      rw [← r.homeomorph_symm_eq_toFiberFrame I m f, Homeomorph.apply_symm_apply]
    rw [h2, ManifoldTotalSpace.smul_homeomorph, Homeomorph.symm_apply_apply]
  rw [r.homeomorph_symm_eq_toFiberFrame I m (op k • f)] at h1
  exact eq_of_heq (TotalSpace.mk.inj h1).right

private lemma fiber_nonempty_of_principal {K : Type*} [Group K] [TopologicalSpace K]
    {OM : M → Type*} [TopologicalSpace (TotalSpace K OM)] [∀ m, TopologicalSpace (OM m)]
    [FiberBundle K OM] (m : M) : Nonempty (OM m) := by
  let e := FiberBundle.trivializationAt K OM m
  have hm : m ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt K OM m
  have hproj : (e.toOpenPartialHomeomorph.symm (m, (1 : K))).proj = m :=
    e.proj_symm_apply (by rw [e.target_eq]; exact ⟨hm, Set.mem_univ _⟩)
  exact ⟨hproj ▸ (e.toOpenPartialHomeomorph.symm (m, (1 : K))).snd⟩

/-- An arbitrarily chosen point in each fibre of a fibre bundle `OM` with fibre a group `K`. -/
private def fiberPoint (K : Type*) [Group K] [TopologicalSpace K]
    (OM : M → Type*) [TopologicalSpace (TotalSpace K OM)] [∀ m, TopologicalSpace (OM m)]
    [FiberBundle K OM] (m : M) : OM m :=
  Classical.choice (fiber_nonempty_of_principal (K := K) m)

/-- Near every point `x` a smooth reduction `r` of the frame bundle admits a local section `σ`
such that, in the tangent bundle trivialization at `x`, the inverse of the frame `r (σ y)` is
multiplication by a matrix `A y` which is smooth in `y` at `x`. -/
private lemma exists_smooth_local_invFrameMatrix_of_reduction (x : M) :
    ∃ (σ : ∀ y, OM y) (A : M → Matrix (Fin n) (Fin n) ℝ),
      ContMDiffAt I 𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ) ∞ A x ∧
      ∀ᶠ y in 𝓝 x, ∀ v : E,
        (r.toFiberFrame I y (σ y)).symm
            ((FiberBundle.trivializationAt E (TangentSpace I) x).symm y v) =
          (A y).mulVec ((modelFrameEquiv E n).symm v) := by
  have : ∀ m, Nonempty (OM m) := fun m ↦ fiber_nonempty_of_principal (K := K) (OM := OM) m
  -- The local section `σ` of `OM` from its trivialization at `x`, and its image under `r`.
  let σ : ∀ y, OM y := fun y ↦ (FiberBundle.trivializationAt K OM x).symm y 1
  have hσ_sm : ContMDiffAt I (I.prod IK) ∞
      (fun y ↦ ManifoldTotalSpace.homeomorph K OM ⟨y, σ y⟩) x :=
    ManifoldTotalSpace.contMDiffAt_totalSpaceMk_trivializationAt_symm (n := ∞) (IB := I)
      (IF := IK) x (1 : K)
  have hrσ : ContMDiffAt I (I.prod 𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ)) ∞
      (fun y ↦ ManifoldTotalSpace.homeomorph (Matrix.GeneralLinearGroup (Fin n) ℝ)
        (LinearFrame I n M) ⟨y, r.toFiberFrame I y (σ y)⟩) x := by
    refine ((r.contMDiff _).comp x hσ_sm).congr_of_eventuallyEq ?_
    filter_upwards with y
    simp only [Function.comp_apply, ← r.homeomorph_symm_eq_toFiberFrame I y (σ y),
      Homeomorph.apply_symm_apply]
  -- The matrix of the frame `r (σ y)` in the frame bundle trivialization at `x` is smooth,
  -- and `A y` is its inverse.
  have hg_sm : ContMDiffAt I 𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ) ∞
      (fun y ↦ (FiberBundle.trivializationAt (Matrix.GeneralLinearGroup (Fin n) ℝ)
        (LinearFrame I n M) x ⟨y, r.toFiberFrame I y (σ y)⟩).snd) x :=
    (ManifoldTotalSpace.contMDiffAt_iff.mp hrσ).right
  refine ⟨σ, fun y ↦ ((FiberBundle.trivializationAt (Matrix.GeneralLinearGroup (Fin n) ℝ)
      (LinearFrame I n M) x ⟨y, r.toFiberFrame I y (σ y)⟩).snd)⁻¹.val,
    (Units.contMDiff_val (𝕜 := ℝ) (R := Matrix (Fin n) (Fin n) ℝ) _).comp x hg_sm.inv, ?_⟩
  filter_upwards [(FiberBundle.trivializationAt E (TangentSpace I) x).open_baseSet.mem_nhds
    (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) x)] with y hy v
  exact linearFrame_trivializationAt_symm_apply I hy (r.toFiberFrame I y (σ y)) v

/-- The continuous linear map `E → ℝⁿ`, `v ↦ A (e⁻¹ v)`, where `e : ℝⁿ ≃ E` is the model frame.
It depends linearly, hence smoothly, on the matrix `A`. -/
private def coordMulVecCLM :
    Matrix (Fin n) (Fin n) ℝ →L[ℝ] E →L[ℝ] (Fin n → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A ↦ (Matrix.toLin' A).toContinuousLinearMap ∘L
        (modelFrameEquiv E n).symm.toContinuousLinearMap
      map_add' := fun A B ↦ by ext v; simp
      map_smul' := fun c A ↦ by ext v; simp }

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- The pullback `(v, w) ↦ B (L y v) (L y w)` of a continuous bilinear form along a smooth
family `L` of continuous linear maps is smooth. -/
private lemma contMDiffAt_bilinearComp {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (B : F →L[ℝ] F →L[ℝ] ℝ) {L : M → E →L[ℝ] F} {x : M}
    (hL : ContMDiffAt I 𝓘(ℝ, E →L[ℝ] F) ∞ L x) :
    ContMDiffAt I 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ) ∞ (fun y ↦ B.bilinearComp (L y) (L y)) x :=
  (((ContinuousLinearMap.compL ℝ E F ℝ).flip.contMDiff.contMDiffAt.comp x hL).clm_comp
    (contMDiffAt_const.clm_comp hL)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun y ↦ by ext u v; rfl)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [Fact (Module.finrank ℝ E = n)] in
/-- The determinant of a matrix with smooth entries is smooth. -/
private lemma contMDiffAt_det {A : M → Matrix (Fin n) (Fin n) ℝ} {x : M}
    (hA : ∀ i j, ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (fun y ↦ A y i j) x) :
    ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (fun y ↦ (A y).det) x := by
  simp only [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
  exact ContMDiffAt.sum fun τ _ ↦
    contMDiffAt_const.mul (contMDiffAt_finsetProd fun i _ ↦ hA (τ i) i)

end ToFiberFrame

/-! ### Subsection 4.3: a smooth reduction to `O(p, q)` determines a metric -/

section MetricOfReduction

variable {p q : ℕ} [Fact (Module.finrank ℝ E = p + q)]
  {OM : M → Type*}
  [TopologicalSpace (TotalSpace (IndefOrthogonalGroup p q) OM)]
  [∀ m, TopologicalSpace (OM m)]
  [FiberBundle (IndefOrthogonalGroup p q) OM]
  [∀ m, MulAction (IndefOrthogonalGroup p q)ᵐᵒᵖ (OM m)]
  [PrincipalBundle (IndefOrthogonalGroup p q) OM]

/-- The bilinear form determined by a frame of an `O(p, q)`-reduction does not depend on the
frame chosen in the fibre. -/
private lemma metricBilinOfReduction_toFiberFrame_eq
    (r : SmoothPrincipalReduction I 𝓘(ℝ, indefOrthogonalLieModel p q)
      𝓘(ℝ, Matrix (Fin (p + q)) (Fin (p + q)) ℝ)
      (indefOrthogonalInclHom p q).toMonoidHom OM (LinearFrame I (p + q) M))
    {m : M} (f f' : OM m) :
    metricBilinOfReduction I (r.toFiberFrame I) f =
      metricBilinOfReduction I (r.toFiberFrame I) f' := by
  have hdiv : op (division (IndefOrthogonalGroup p q) f' f) • f' = f := smul_division f' f
  rw [← hdiv,
    metricBilinOfReduction_op_smul I (r.toFiberFrame I) (r.toFiberFrame_equivariant I)]

/-- The bilinear forms determined by the frames of a smooth `O(p, q)`-reduction form a smooth
tensor field, for any (not necessarily continuous) choice `σ₀` of a frame in each fibre. -/
private lemma contMDiff_metricBilinOfReduction
    (r : SmoothPrincipalReduction I 𝓘(ℝ, indefOrthogonalLieModel p q)
      𝓘(ℝ, Matrix (Fin (p + q)) (Fin (p + q)) ℝ)
      (indefOrthogonalInclHom p q).toMonoidHom OM (LinearFrame I (p + q) M))
    (σ₀ : ∀ m, OM m) :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun m ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) m
        (metricBilinOfReduction I (r.toFiberFrame I) (σ₀ m))) := by
  intro x
  rw [Bundle.contMDiffAt_section_iff]
  obtain ⟨σ, A, hA_sm, hA_eq⟩ := exists_smooth_local_invFrameMatrix_of_reduction I r x
  -- The pullback of `η` along the matrix `A y` is smooth in `y`.
  have hpull := contMDiffAt_bilinearComp I (etaContinuousBilin p q)
    ((coordMulVecCLM (E := E) (n := p + q)).contMDiff.contMDiffAt.comp x hA_sm)
  refine hpull.congr_of_eventuallyEq ?_
  filter_upwards [hA_eq,
    (FiberBundle.trivializationAt E (TangentSpace I) x).open_baseSet.mem_nhds
      (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) x)] with y hy hyU
  ext v w
  have hcoord :
      (FiberBundle.trivializationAt (E →L[ℝ] E →L[ℝ] ℝ)
          (fun z : M ↦ TangentSpace I z →L[ℝ] TangentSpace I z →L[ℝ] ℝ) x
          ⟨y, metricBilinOfReduction I (r.toFiberFrame I) (σ₀ y)⟩).snd v w =
        TauCeti.Manifold.tangentBilinFormInCoordinates x y
          (metricBilinOfReduction I (r.toFiberFrame I) (σ₀ y)) v w := by
    rw [TauCeti.Manifold.tangentBilinFormInCoordinates_def]; rfl
  rw [hcoord, TauCeti.Manifold.tangentBilinFormInCoordinates_apply x hyU,
    metricBilinOfReduction_toFiberFrame_eq I r (σ₀ y) (σ y), metricBilinOfReduction_apply]
  -- Unfold the pullback of `η` along `A y`.
  change etaForm p q ((r.toFiberFrame I y (σ y)).symm _) ((r.toFiberFrame I y (σ y)).symm _) =
    etaContinuousBilin p q ((A y).mulVec _) ((A y).mulVec _)
  rw [hy v, hy w, etaContinuousBilin_apply]
  rfl

/-- **Subsection 4.3 (a smooth `O(p, q)`-reduction gives a metric)**: a smooth reduction `r` of
the frame bundle `LinearFrame I (p + q) M` to `O(p, q)` determines a pseudo-Riemannian metric of
signature `(p, q)` on `M`, the one for which every frame of the reduction is orthonormal: at
`m` it is `metricBilinOfReduction` of any frame of the reduction over `m`
(`pseudoRiemannianMetricOfSmoothReduction_apply`). -/
def pseudoRiemannianMetricOfSmoothReduction
    (r : SmoothPrincipalReduction I 𝓘(ℝ, indefOrthogonalLieModel p q)
      𝓘(ℝ, Matrix (Fin (p + q)) (Fin (p + q)) ℝ)
      (indefOrthogonalInclHom p q).toMonoidHom OM (LinearFrame I (p + q) M)) :
    PseudoRiemannianMetric I p q M where
  metric :=
    { toContMDiffSection :=
        ⟨fun m ↦ metricBilinOfReduction I (r.toFiberFrame I)
          (fiberPoint (IndefOrthogonalGroup p q) OM m), contMDiff_metricBilinOfReduction I r _⟩
      symm := fun m ↦ (metricBilinOfReduction_props I (r.toFiberFrame I)
        (fiberPoint (IndefOrthogonalGroup p q) OM m)).left
      nondegenerate := fun m ↦ (metricBilinOfReduction_props I (r.toFiberFrame I)
        (fiberPoint (IndefOrthogonalGroup p q) OM m)).right.left }
  exists_orthonormalFrame m :=
    ⟨r.toFiberFrame I m (fiberPoint (IndefOrthogonalGroup p q) OM m),
      (metricBilinOfReduction_props I (r.toFiberFrame I) _).right.right⟩

/-- The metric `pseudoRiemannianMetricOfSmoothReduction` of a smooth `O(p, q)`-reduction agrees
with `metricBilinOfReduction` on every frame `f : OM m` of the reduction. -/
theorem pseudoRiemannianMetricOfSmoothReduction_apply
    (r : SmoothPrincipalReduction I 𝓘(ℝ, indefOrthogonalLieModel p q)
      𝓘(ℝ, Matrix (Fin (p + q)) (Fin (p + q)) ℝ)
      (indefOrthogonalInclHom p q).toMonoidHom OM (LinearFrame I (p + q) M))
    (m : M) (f : OM m) :
    (pseudoRiemannianMetricOfSmoothReduction I r).metric m =
      metricBilinOfReduction I (r.toFiberFrame I) f :=
  metricBilinOfReduction_toFiberFrame_eq I r _ f

end MetricOfReduction

/-! ### Subsection 4.3: a smooth reduction to `SO(p, q)` determines an orientation -/

section OrientationOfReduction

variable {p q : ℕ} [Fact (Module.finrank ℝ E = p + q)]
  {OM : M → Type*}
  [TopologicalSpace (TotalSpace (IndefSpecialOrthogonalGroup p q) OM)]
  [∀ m, TopologicalSpace (OM m)]
  [FiberBundle (IndefSpecialOrthogonalGroup p q) OM]
  [∀ m, MulAction (IndefSpecialOrthogonalGroup p q)ᵐᵒᵖ (OM m)]
  [PrincipalBundle (IndefSpecialOrthogonalGroup p q) OM]

/-- The volume form determined by a frame of an `SO(p, q)`-reduction does not depend on the
frame chosen in the fibre. -/
private lemma volumeFormOfReduction_toFiberFrame_eq
    (r : SmoothPrincipalReduction I 𝓘(ℝ, indefSpecialOrthogonalLieModel p q)
      𝓘(ℝ, Matrix (Fin (p + q)) (Fin (p + q)) ℝ)
      (indefSpecialOrthogonalInclHom p q).toMonoidHom OM (LinearFrame I (p + q) M))
    {m : M} (f f' : OM m) :
    volumeFormOfReduction I (r.toFiberFrame I) f =
      volumeFormOfReduction I (r.toFiberFrame I) f' := by
  have hdiv : op (division (IndefSpecialOrthogonalGroup p q) f' f) • f' = f :=
    smul_division f' f
  rw [← hdiv,
    volumeFormOfReduction_op_smul I (r.toFiberFrame I) (r.toFiberFrame_equivariant I)]

/-- The volume forms determined by the frames of a smooth `SO(p, q)`-reduction form a smooth
differential form, for any (not necessarily continuous) choice `σ₀` of a frame in each fibre. -/
private lemma isSmoothForm_volumeFormOfReduction
    (r : SmoothPrincipalReduction I 𝓘(ℝ, indefSpecialOrthogonalLieModel p q)
      𝓘(ℝ, Matrix (Fin (p + q)) (Fin (p + q)) ℝ)
      (indefSpecialOrthogonalInclHom p q).toMonoidHom OM (LinearFrame I (p + q) M))
    (σ₀ : ∀ m, OM m) :
    TauCeti.IsSmoothForm I ∞ (fun m ↦ volumeFormOfReduction I (r.toFiberFrame I) (σ₀ m) :
      TauCeti.RoughForm I M ℝ (p + q)) := by
  rw [TauCeti.isSmoothForm_iff_forall_contMDiffAt_trivializationAt_apply]
  intro x v
  obtain ⟨σ, A, hA_sm, hA_eq⟩ := exists_smooth_local_invFrameMatrix_of_reduction I r x
  -- The determinant of the vectors `A y (e⁻¹ (v i))` is smooth in `y`.
  have hL : ContMDiffAt I 𝓘(ℝ, E →L[ℝ] (Fin (p + q) → ℝ)) ∞
      (fun y ↦ coordMulVecCLM (E := E) (A y)) x :=
    coordMulVecCLM.contMDiff.contMDiffAt.comp x hA_sm
  have hdet : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (fun y ↦ Matrix.det (Matrix.of fun i j ↦
      ((A y).mulVec ((modelFrameEquiv E (p + q)).symm (v i))) j)) x :=
    contMDiffAt_det I fun i j ↦
      contMDiffAt_pi_module_iff.mp (hL.clm_apply (contMDiffAt_const (c := v i))) j
  refine hdet.congr_of_eventuallyEq ?_
  filter_upwards [hA_eq,
    (FiberBundle.trivializationAt E (TangentSpace I) x).open_baseSet.mem_nhds
      (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) x)] with y hy hyU
  beta_reduce
  rw [volumeFormOfReduction_toFiberFrame_eq I r (σ₀ y) (σ y), volumeFormOfReduction_apply]
  congr 1
  ext i j
  -- Unfold `Function.comp` on the tangent trivialization frame `symmL`.
  change ((r.toFiberFrame I y (σ y)).symm
    ((FiberBundle.trivializationAt E (TangentSpace I) x).symmL ℝ y (v i))) j = _
  rw [Trivialization.symmL_apply _ hyU, hy (v i)]
  rfl

/-- **Subsection 4.3 (a smooth `SO(p, q)`-reduction gives an orientation)**: a smooth reduction
`r` of the frame bundle `LinearFrame I (p + q) M` to `SO(p, q)` determines an orientation of
`M`, the class of the nowhere vanishing smooth volume form `volumeFormOfReduction` which takes
the value `1` on every frame of the reduction. Together with
`pseudoRiemannianMetricOfSmoothReduction`, applied to the induced `O(p, q)`-reduction, this is
the converse direction of Subsection 4.3. -/
def manifoldOrientationOfSmoothReduction
    (r : SmoothPrincipalReduction I 𝓘(ℝ, indefSpecialOrthogonalLieModel p q)
      𝓘(ℝ, Matrix (Fin (p + q)) (Fin (p + q)) ℝ)
      (indefSpecialOrthogonalInclHom p q).toMonoidHom OM (LinearFrame I (p + q) M)) :
    ManifoldOrientation I (p + q) M :=
  ⟦⟨fun m ↦ volumeFormOfReduction I (r.toFiberFrame I)
      (fiberPoint (IndefSpecialOrthogonalGroup p q) OM m),
    isSmoothForm_volumeFormOfReduction I r _,
    fun _ ↦ volumeFormOfReduction_ne_zero I (r.toFiberFrame I) _⟩⟧

/-- Every frame of a smooth `SO(p, q)`-reduction is positively oriented for the orientation
`manifoldOrientationOfSmoothReduction`. -/
theorem manifoldOrientationOfSmoothReduction_isPositivelyOriented
    (r : SmoothPrincipalReduction I 𝓘(ℝ, indefSpecialOrthogonalLieModel p q)
      𝓘(ℝ, Matrix (Fin (p + q)) (Fin (p + q)) ℝ)
      (indefSpecialOrthogonalInclHom p q).toMonoidHom OM (LinearFrame I (p + q) M))
    (m : M) (f : OM m) :
    (manifoldOrientationOfSmoothReduction I r).IsPositivelyOriented I (r.toFiberFrame I m f) := by
  rw [manifoldOrientationOfSmoothReduction, ManifoldOrientation.isPositivelyOriented_mk]
  -- Unfold the representative volume form of `manifoldOrientationOfSmoothReduction` at `m`.
  change 0 < volumeFormOfReduction I (r.toFiberFrame I)
    (fiberPoint (IndefSpecialOrthogonalGroup p q) OM m)
    (fun i ↦ r.toFiberFrame I m f (Pi.single i 1))
  rw [volumeFormOfReduction_toFiberFrame_eq I r _ f, volumeFormOfReduction_apply_frame]
  exact zero_lt_one

end OrientationOfReduction

end SmoothFrameReductions

end Papers.arxiv_math_ph_0106007
