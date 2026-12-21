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

public import Papers.arxiv_math_ph_0106007.FrameAndMetricBundles
public import Papers.arxiv_math_ph_0106007.LocalSectionBundles
public import Papers.arxiv_math_ph_0106007.MatrixLieGroups

/-!
# The frame bundle `FM` as a smooth principal `GL(n, ℝ)`-bundle

Subsection 1.3 of `arXiv:math-ph/0106007v2` introduces the frame bundle `FM` of a smooth
`n`-manifold `M` as the basic example of a principal fibre bundle: the fibre over `m` is the set
of bases of `T_m M`, and `GL(n, ℝ)` acts on the right by change of basis. Section 4 then describes
metrics and orientations as reductions of `FM`.

The fibres `LinearFrame I n M m` and the free and transitive action of `GL(n, ℝ)` on them are
defined in `FrameAndMetricBundles`. This module supplies the topology and the smooth structure,
using `LocalSectionBundleData` (the construction behind Lemma 1.2): the local sections are the
coordinate frames coming from the trivialisations of the tangent bundle, and two of them differ
by the matrix of the coordinate change, which depends smoothly on the base point.

## Main definitions

* `modelFrameEquiv E n`: a fixed linear isomorphism `ℝⁿ ≃ E`, used to turn a trivialisation of
  the tangent bundle into a frame.
* `linearFrameLocalSectionData I n`: the coordinate frames, as `LocalSectionBundleData`.
* Scoped instances making `LinearFrame I n M` a smooth principal `GL(n, ℝ)`-bundle:
  `instTopologicalSpaceLinearFrameFiber`, `instTopologicalSpaceLinearFrameTotalSpace`,
  `instFiberBundleLinearFrame`, `instPrincipalBundleLinearFrame`,
  `instContMDiffFiberBundleLinearFrame`.

## Main results

* `linearFrame_trivializationAt_symm_apply`: the inverse of a frame, read in the trivialisations
  of `TM` and `FM` over the same point, is multiplication by the inverse of its fibre coordinate.
-/

public section

noncomputable section

open Bundle FiberBundle MulOpposite TauCeti
open scoped ContDiff Manifold Matrix.Norms.Operator

namespace Papers.arxiv_math_ph_0106007

section LinearFrameBundle

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

attribute [local instance] Matrix.linftyOpTopologicalSpace

/-! ### Transition matrices between frames -/

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- The element of `GL(n, ℝ)` taking a frame `f₁` to a frame `f₂` is unique. -/
private theorem eq_linearFrameTransition {n : ℕ} {m : M} {f₁ f₂ : LinearFrame I n M m}
    {g : Matrix.GeneralLinearGroup (Fin n) ℝ} (hg : op g • f₁ = f₂) :
    g = linearFrameTransition I f₁ f₂ := by
  have hk := linearFrame_smul_transition I f₁ f₂
  generalize linearFrameTransition I f₁ f₂ = k at hk ⊢
  subst hk
  -- `f₁ · k · (k⁻¹ g) = f₁ · g = f₁ · k`, so `k⁻¹ g = 1` by freeness.
  have h : op (k⁻¹ * g) • (op k • f₁) = op k • f₁ := by
    rw [← mul_smul, ← op_mul, mul_inv_cancel_left]
    exact hg
  exact (inv_mul_eq_one.mp (linearFrame_action_free I (op k • f₁) h)).symm

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- The same statement for a transition element obtained by choice, with the two frames given up
to propositional equality. This is the form in which transitions appear in
`LocalSectionBundleData.contMDiffOn_transition`. -/
private theorem choose_eq_linearFrameTransition {n : ℕ} {m : M}
    {f₁ f₂ s₁ s₂ : LinearFrame I n M m} (h₁ : f₁ = s₁) (h₂ : f₂ = s₂)
    (h : ∃ g : Matrix.GeneralLinearGroup (Fin n) ℝ, op g • f₁ = f₂) :
    h.choose = linearFrameTransition I s₁ s₂ := by
  subst h₁ h₂
  exact eq_linearFrameTransition I h.choose_spec

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- The entries of the transition matrix from `f₁` to `f₂`: its `j`-th column is `f₁⁻¹ (f₂ e_j)`. -/
private theorem linearFrameTransition_apply {n : ℕ} {m : M} (f₁ f₂ : LinearFrame I n M m)
    (i j : Fin n) :
    (linearFrameTransition I f₁ f₂).val i j = f₁.symm (f₂ (Pi.single j 1)) i := by
  rw [← linearFrame_smul_transition I f₁ f₂, linearFrame_op_smul_apply,
    ContinuousLinearEquiv.symm_apply_apply, linearFrame_smul_transition I f₁ f₂,
    Matrix.mulVec_single_one, Matrix.col_apply]

/-! ### Coordinate frames -/

/-- A fixed linear isomorphism `ℝⁿ ≃ E`, for a model space `E` of dimension `n`. -/
def modelFrameEquiv (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (n : ℕ) [hn : Fact (Module.finrank ℝ E = n)] : (Fin n → ℝ) ≃L[ℝ] E :=
  Classical.choice (FiniteDimensional.nonempty_continuousLinearEquiv_of_finrank_eq (by
    rw [Module.finrank_fin_fun, hn.out]))

/-- The matrix of an endomorphism of `E` in the basis `modelFrameEquiv E n`, as a continuous
linear map `(E →L[ℝ] E) →L[ℝ] Matrix (Fin n) (Fin n) ℝ`. -/
private def clmToMatrixCLM (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (n : ℕ) [Fact (Module.finrank ℝ E = n)] :
    (E →L[ℝ] E) →L[ℝ] Matrix (Fin n) (Fin n) ℝ :=
  let eE := modelFrameEquiv E n
  let lin : (E →L[ℝ] E) →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ :=
    { toFun := fun L ↦
        LinearMap.toMatrix' ((eE.symm.toContinuousLinearMap.comp (L.comp eE.toContinuousLinearMap))
          |>.toLinearMap)
      map_add' := fun L₁ L₂ ↦ by
        ext i j; simp [LinearMap.toMatrix'_apply]
      map_smul' := fun c L ↦ by
        ext i j; simp [LinearMap.toMatrix'_apply] }
  { toLinearMap := lin
    cont := LinearMap.continuous_of_finiteDimensional lin }

private theorem clmToMatrixCLM_apply (n : ℕ) [Fact (Module.finrank ℝ E = n)] (L : E →L[ℝ] E)
    (i j : Fin n) :
    clmToMatrixCLM E n L i j =
      (modelFrameEquiv E n).symm (L (modelFrameEquiv E n (Pi.single j 1))) i :=
  rfl

/-- **Subsection 1.3**: the coordinate frames of `M`, as the local sections from which the smooth
principal `GL(n, ℝ)`-bundle structure on `FM` is built. Over the base set of the trivialisation
of `TM` at `x`, the section sends `y` to the frame `ℝⁿ ≃ E ≃ T_y M` given by that trivialisation.
Two such sections differ by the matrix of the coordinate change of `TM`, which is smooth. -/
@[expose] def linearFrameLocalSectionData (n : ℕ) [Fact (Module.finrank ℝ E = n)] :
    LocalSectionBundleData (G := Matrix.GeneralLinearGroup (Fin n) ℝ)
      I 𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ) (LinearFrame I n M) where
  action_free _ f _ h := linearFrame_action_free I f h
  action_transitive _ f₁ f₂ := ⟨linearFrameTransition I f₁ f₂, linearFrame_smul_transition I f₁ f₂⟩
  baseSet x := (trivializationAt E (TangentSpace I) x).baseSet
  isOpen_baseSet x := (trivializationAt E (TangentSpace I) x).open_baseSet
  mem_baseSet x := mem_baseSet_trivializationAt E (TangentSpace I) x
  sectionAt x y :=
    let eE := modelFrameEquiv E n
    let _ := Classical.dec (y ∈ (trivializationAt E (TangentSpace I) x).baseSet)
    if hy : y ∈ (trivializationAt E (TangentSpace I) x).baseSet then
      eE.trans ((trivializationAt E (TangentSpace I) x).continuousLinearEquivAt ℝ y hy).symm
    else
      eE.trans ((trivializationAt E (TangentSpace I) y).continuousLinearEquivAt ℝ y
        (mem_baseSet_trivializationAt E (TangentSpace I) y)).symm
  contMDiffOn_transition x₁ x₂ := by
    let t₁ := trivializationAt E (TangentSpace I) x₁
    let t₂ := trivializationAt E (TangentSpace I) x₂
    refine contMDiffOn_generalLinearGroup_of_val (t₁.open_baseSet.inter t₂.open_baseSet) ?_
    -- The coordinate change of `TM` is smooth, and so is its matrix.
    have hcc : ContMDiffOn I 𝓘(ℝ, E →L[ℝ] E) ∞
        (fun y ↦ (t₂.coordChangeL ℝ t₁ y : E →L[ℝ] E)) (t₁.baseSet ∩ t₂.baseSet) := by
      have h := ContMDiffVectorBundle.contMDiffOn_coordChangeL (n := ∞) (𝕜 := ℝ) (F := E)
        (E := TangentSpace I) (IB := I) t₂ t₁
      rwa [Set.inter_comm] at h
    refine ((clmToMatrixCLM E n).contMDiff.comp_contMDiffOn hcc).congr fun y hy ↦ ?_
    -- On the overlap both sections are coordinate frames, and their transition matrix is the
    -- matrix of the coordinate change.
    rw [choose_eq_linearFrameTransition I (dite_eq_left hy.left) (dite_eq_left hy.right)]
    ext i j
    rw [linearFrameTransition_apply, Function.comp_apply, clmToMatrixCLM_apply]
    -- Unfold the two coordinate frames.
    change ((modelFrameEquiv E n).symm (t₁.continuousLinearEquivAt ℝ y hy.left
      ((t₂.continuousLinearEquivAt ℝ y hy.right).symm (modelFrameEquiv E n (Pi.single j 1))))) i =
      ((modelFrameEquiv E n).symm (t₂.coordChangeL ℝ t₁ y (modelFrameEquiv E n (Pi.single j 1)))) i
    rw [t₂.coordChangeL_apply t₁ ⟨hy.right, hy.left⟩,
      t₁.continuousLinearEquivAt_apply ℝ y hy.left,
      t₂.continuousLinearEquivAt_symm_apply ℝ y hy.right]

/-! ### The smooth principal bundle structure -/

/-- The topology on the set of frames at `m`, for which each `g ↦ f · g` is a homeomorphism. -/
scoped instance instTopologicalSpaceLinearFrameFiber (n : ℕ) [Fact (Module.finrank ℝ E = n)]
    (m : M) : TopologicalSpace (LinearFrame I n M m) :=
  (linearFrameLocalSectionData I n).fiberTopology m

/-- The topology on the total space of the frame bundle `FM`. -/
scoped instance instTopologicalSpaceLinearFrameTotalSpace (n : ℕ) [Fact (Module.finrank ℝ E = n)] :
    TopologicalSpace (TotalSpace (Matrix.GeneralLinearGroup (Fin n) ℝ) (LinearFrame I n M)) :=
  (linearFrameLocalSectionData I n).totalSpaceTopology

/-- The frame bundle `FM` is a fibre bundle with fibre `GL(n, ℝ)`. -/
scoped instance instFiberBundleLinearFrame (n : ℕ) [Fact (Module.finrank ℝ E = n)] :
    FiberBundle (Matrix.GeneralLinearGroup (Fin n) ℝ) (LinearFrame I n M) :=
  (linearFrameLocalSectionData I n).fiberBundle

/-- **Subsection 1.3**: the frame bundle `FM` is a principal `GL(n, ℝ)`-bundle. -/
scoped instance instPrincipalBundleLinearFrame (n : ℕ) [Fact (Module.finrank ℝ E = n)] :
    PrincipalBundle (Matrix.GeneralLinearGroup (Fin n) ℝ) (LinearFrame I n M) :=
  (linearFrameLocalSectionData I n).principalBundle

/-- The frame bundle `FM` is a smooth fibre bundle. -/
scoped instance instContMDiffFiberBundleLinearFrame (n : ℕ) [Fact (Module.finrank ℝ E = n)] :
    ContMDiffFiberBundle ∞ (Matrix.GeneralLinearGroup (Fin n) ℝ) (LinearFrame I n M)
      I 𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ) :=
  (linearFrameLocalSectionData I n).contMDiffFiberBundle

/-- Let `f` be a frame at `y`, with fibre coordinate `g ∈ GL(n, ℝ)` in the trivialisation of `FM`
at `x`, and let `v ∈ E` correspond to a tangent vector at `y` in the trivialisation of `TM` at
`x`. Then `f⁻¹` of that tangent vector is `g⁻¹ (e⁻¹ v)`, where `e = modelFrameEquiv E n`. -/
theorem linearFrame_trivializationAt_symm_apply {n : ℕ} [Fact (Module.finrank ℝ E = n)]
    {x y : M} (hy : y ∈ (trivializationAt E (TangentSpace I) x).baseSet)
    (f : LinearFrame I n M y) (v : E) :
    let g := (trivializationAt (Matrix.GeneralLinearGroup (Fin n) ℝ)
      (LinearFrame I n M) x ⟨y, f⟩).snd
    f.symm ((trivializationAt E (TangentSpace I) x).symm y v) =
      g⁻¹.val.mulVec ((modelFrameEquiv E n).symm v) := by
  intro g
  let t := trivializationAt E (TangentSpace I) x
  let d := linearFrameLocalSectionData (M := M) I n
  have hg : g = d.div y (d.sectionAt x y) f := d.trivializationAt_snd x ⟨y, f⟩
  have hdiv : op g • d.sectionAt x y = f := hg ▸ d.smul_div y (d.sectionAt x y) f
  have hsx : d.sectionAt x y =
      (modelFrameEquiv E n).trans (t.continuousLinearEquivAt ℝ y hy).symm :=
    dite_eq_left hy
  apply f.injective
  rw [ContinuousLinearEquiv.apply_symm_apply, ← hdiv, linearFrame_op_smul_apply,
    Matrix.mulVec_mulVec]
  have hmul1 : g.val * g⁻¹.val = 1 := g.val_inv
  rw [hmul1, Matrix.one_mulVec, hsx]
  simp only [ContinuousLinearEquiv.trans_apply, ContinuousLinearEquiv.apply_symm_apply,
    t.continuousLinearEquivAt_symm_apply ℝ y hy]
  rfl

end LinearFrameBundle

end Papers.arxiv_math_ph_0106007
