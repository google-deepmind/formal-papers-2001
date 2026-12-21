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

public import Papers.arxiv_math_ph_0106007.GramSchmidt
public import Papers.arxiv_math_ph_0106007.MatrixLieGroups

/-!
# The orthonormal frame bundles as smooth principal bundles

Subsection 4.3 of `arXiv:math-ph/0106007v2` identifies a metric of signature `(p, q)` on a
manifold `M` with a reduction of the frame bundle `F(M)` to `O(p, q)`, and a metric together
with an orientation with a reduction to `SO(p, q)`. This module supplies the bundles in the
forward direction: the orthonormal frames of a metric `g`, and the oriented orthonormal frames
of `g` and an orientation `ori`, form smooth principal bundles which reduce the frame bundle.

Both constructions follow the same pattern. The smooth local orthonormal frames produced by the
indefinite Gram-Schmidt process (module `GramSchmidt`) serve as local sections. Two orthonormal
frames `f₁`, `f₂` at a point differ by the matrix with entries `η i * g (f₁ eᵢ) (f₂ eⱼ)`, so the
transition functions between local sections are smooth
(`contMDiffOn_transition_of_orthonormal`), and `LocalSectionBundleData` then assembles the
topology, the fibre bundle structure, the principal bundle structure and the smooth structure.

## Main declarations

* `orthonormalFrameLocalSectionData`, `instFiberBundleOrthonormalFrame`,
  `instPrincipalBundleOrthonormalFrame`, `instContMDiffFiberBundleOrthonormalFrame`: the smooth
  principal `O(p, q)`-bundle `OrthonormalFrame I g`.
* `orthonormalFrameReduction`: the inclusion of `OrthonormalFrame I g` into `LinearFrame` is a
  reduction of the frame bundle along `indefOrthogonalInclHom : O(p, q) → GL(p + q, ℝ)`, and it
  is smooth (`contMDiff_orthonormalFrameReduction`).
* `orientedOrthonormalFrameLocalSectionData`, `instFiberBundleOrientedOrthonormalFrame`,
  `instPrincipalBundleOrientedOrthonormalFrame`,
  `instContMDiffFiberBundleOrientedOrthonormalFrame`: the smooth principal `SO(p, q)`-bundle
  `OrientedOrthonormalFrame I g ori`, for `0 < p + q`.
* `orientedOrthonormalFrameReduction`: the inclusion of `OrientedOrthonormalFrame I g ori` into
  `LinearFrame` is a reduction along `indefSpecialOrthogonalInclHom : SO(p, q) → GL(p + q, ℝ)`,
  and it is smooth (`contMDiff_orientedOrthonormalFrameReduction`).

The smooth reductions in the sense of `SmoothPrincipalReduction`, and the converse
constructions of Subsection 4.3, are in the module `SmoothFrameReductions`.
-/

public section

noncomputable section

open Bundle FiberBundle MulOpposite Set
open TauCeti TauCeti.PrincipalBundle
open scoped ContDiff Manifold Matrix.Norms.Operator

namespace Papers.arxiv_math_ph_0106007

section OrthonormalFrameBundles

attribute [local instance] Matrix.linftyOpTopologicalSpace

/-! ### Smoothness of transition matrices between local frames -/

section Transition

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M]

/-- A matrix-valued function with smooth entries is smooth. -/
private lemma contMDiffOn_matrix_of_entries {n : ℕ} {s : Set M}
    {A : M → Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ i j, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (fun y ↦ A y i j) s) :
    ContMDiffOn I 𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ) ∞ A s :=
  (Matrix.ofLinearEquiv ℝ).toLinearMap.toContinuousLinearMap.contMDiff.comp_contMDiffOn
    (contMDiffOn_pi_module_iff.mpr fun i ↦ contMDiffOn_pi_module_iff.mpr fun j ↦ hA i j)

variable [IsManifold I ∞ M] {p q : ℕ} (g : PseudoRiemannianMetric I p q M)

/-- If `f₁` is an orthonormal frame and `f₂ = f₁ · h`, then the entries of `h` are
`h i j = η i * g (f₁ eᵢ) (f₂ eⱼ)`. -/
private lemma orthonormal_transition_entry {m : M}
    {f₁ f₂ : LinearFrame I (p + q) M m} (hf₁ : IsOrthonormalFrame I g f₁)
    {h : Matrix.GeneralLinearGroup (Fin (p + q)) ℝ}
    (hh : op h • f₁ = f₂) (i j : Fin (p + q)) :
    h.val i j = etaDiag p q i * g.metric m (f₁ (Pi.single i 1)) (f₂ (Pi.single j 1)) := by
  have hf₂j : f₂ (Pi.single j 1) = ∑ k : Fin (p + q), h.val k j • f₁ (Pi.single k 1) := by
    rw [← hh, linearFrame_op_smul_apply]
    have hvec : h.val.mulVec (Pi.single j 1) =
        ∑ k : Fin (p + q), h.val k j • Pi.single k (1 : ℝ) := by
      ext r; simp [Matrix.mulVec_single, Finset.sum_apply, Pi.single_apply]
    rw [hvec, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ by rw [map_smul]
  rw [hf₂j, map_sum]
  have hsum : ∑ k : Fin (p + q), g.metric m (f₁ (Pi.single i 1))
      (h.val k j • f₁ (Pi.single k 1)) = h.val i j * etaDiag p q i := by
    rw [Finset.sum_eq_single i]
    · rw [map_smul, smul_eq_mul, hf₁ i i]; simp [etaMatrix, Matrix.diagonal_apply_eq]
    · intro k _ hki
      rw [map_smul, smul_eq_mul, hf₁ i k]; simp [etaMatrix, Ne.symm hki]
    · intro hmem; exact absurd (Finset.mem_univ i) hmem
  rw [hsum]
  calc h.val i j = (etaDiag p q i * etaDiag p q i) * h.val i j := by rw [etaDiag_mul_self, one_mul]
    _ = etaDiag p q i * (h.val i j * etaDiag p q i) := by ring

/-- The metric pairing `g (X, Y)` of two vector fields is smooth on a set `s` as soon as `X`
and `Y` are smooth on `s` in the tangent bundle trivializations at two (possibly different)
points `a₁` and `a₂` whose base sets contain `s`. -/
private lemma contMDiffOn_metric_apply {a₁ a₂ : M} {s : Set M}
    (hs₁ : s ⊆ (trivializationAt E (TangentSpace I) a₁).baseSet)
    (hs₂ : s ⊆ (trivializationAt E (TangentSpace I) a₂).baseSet)
    {X Y : ∀ y, TangentSpace I y}
    (hX : ContMDiffOn I 𝓘(ℝ, E) ∞
      (fun y ↦ (trivializationAt E (TangentSpace I) a₁ ⟨y, X y⟩).snd) s)
    (hY : ContMDiffOn I 𝓘(ℝ, E) ∞
      (fun y ↦ (trivializationAt E (TangentSpace I) a₂ ⟨y, Y y⟩).snd) s) :
    ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (fun y ↦ g.metric y (X y) (Y y)) s := by
  let t₁ := trivializationAt E (TangentSpace I) a₁
  let t₂ := trivializationAt E (TangentSpace I) a₂
  -- The metric in the coordinates of `t₁`, and the coordinate change from `t₂` to `t₁`.
  have hB : ContMDiffOn I 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ) ∞ (g.metric.inCoordinates a₁) s :=
    fun y hy ↦ (g.metric.contMDiffAt_inCoordinates a₁ (hs₁ hy)).contMDiffWithinAt
  have hcc : ContMDiffOn I 𝓘(ℝ, E →L[ℝ] E) ∞
      (fun y ↦ (t₂.coordChangeL ℝ t₁ y : E →L[ℝ] E)) s :=
    (ContMDiffVectorBundle.contMDiffOn_coordChangeL (n := ∞) (𝕜 := ℝ) (F := E)
      (E := TangentSpace I) (IB := I) t₂ t₁).mono fun y hy ↦ ⟨hs₂ hy, hs₁ hy⟩
  refine ((hB.clm_apply hX).clm_apply (hcc.clm_apply hY)).congr fun y hy ↦ ?_
  rw [g.metric.inCoordinates_apply a₁ (hs₁ hy), t₁.symm_apply_apply_mk (hs₁ hy)]
  congr 1
  -- Unfold `t₂.coordChangeL ℝ t₁` on the second vector.
  change Y y = t₁.symm y (t₂.coordChangeL ℝ t₁ y (t₂ ⟨y, Y y⟩).snd)
  rw [t₂.coordChangeL_apply t₁ ⟨hs₂ hy, hs₁ hy⟩]
  -- Unfold `t₂.coordChange t₁` as `t₁ ∘ t₂.symm`.
  change Y y = t₁.symm y (t₁ ⟨y, t₂.symm y (t₂ ⟨y, Y y⟩).snd⟩).snd
  rw [t₂.symm_apply_apply_mk (hs₂ hy), t₁.symm_apply_apply_mk (hs₁ hy)]

/-- Let `f₁` and `f₂` be local frames, smooth on `V₁` and `V₂` in the tangent bundle
trivializations at `a₁` and `a₂`, with `f₁` orthonormal. If `f₂ = f₁ · h` pointwise, then the
transition matrix `h` is smooth on `V₁ ∩ V₂`. This is the smoothness of the transition
functions of both the orthonormal and the oriented orthonormal frame bundle. -/
private lemma contMDiffOn_transition_of_orthonormal {a₁ a₂ : M} {V₁ V₂ : Set M}
    (hV₁U : V₁ ⊆ (trivializationAt E (TangentSpace I) a₁).baseSet)
    (hV₂U : V₂ ⊆ (trivializationAt E (TangentSpace I) a₂).baseSet)
    {f₁ f₂ : ∀ y, LinearFrame I (p + q) M y} (hf₁ : ∀ y, IsOrthonormalFrame I g (f₁ y))
    (hf₁_sm : ∀ i, ContMDiffOn I 𝓘(ℝ, E) ∞
      (fun y ↦ (trivializationAt E (TangentSpace I) a₁ ⟨y, f₁ y (Pi.single i 1)⟩).snd) V₁)
    (hf₂_sm : ∀ j, ContMDiffOn I 𝓘(ℝ, E) ∞
      (fun y ↦ (trivializationAt E (TangentSpace I) a₂ ⟨y, f₂ y (Pi.single j 1)⟩).snd) V₂)
    {h : M → Matrix.GeneralLinearGroup (Fin (p + q)) ℝ} (hh : ∀ y, op (h y) • f₁ y = f₂ y) :
    ContMDiffOn I 𝓘(ℝ, Matrix (Fin (p + q)) (Fin (p + q)) ℝ) ∞ (fun y ↦ (h y).val)
      (V₁ ∩ V₂) := by
  refine contMDiffOn_matrix_of_entries I fun i j ↦ ?_
  have hpair := contMDiffOn_metric_apply I g (inter_subset_left.trans hV₁U)
    (inter_subset_right.trans hV₂U) ((hf₁_sm i).mono inter_subset_left)
    ((hf₂_sm j).mono inter_subset_right)
  exact (contMDiffOn_const.mul hpair).congr fun y _ ↦
    orthonormal_transition_entry I g (hf₁ y) (hh y) i j

/-- A local frame `f` on an open set `V` which is smooth in the tangent bundle trivialization
at `a` has smooth coordinates with respect to the local section at `a` of the frame bundle
`LinearFrame`. -/
private lemma contMDiffOn_div_linearFrame [FiniteDimensional ℝ E] {n : ℕ}
    [Fact (Module.finrank ℝ E = n)]
    {a : M} {V : Set M} (hV : IsOpen V) (f : ∀ y, LinearFrame I n M y)
    (hf_sm : ∀ j : Fin n, ContMDiffOn I 𝓘(ℝ, E) ∞
      (fun y ↦ (trivializationAt E (TangentSpace I) a ⟨y, f y (Pi.single j 1)⟩).snd) V) :
    let d₂ := linearFrameLocalSectionData I n
    ContMDiffOn I 𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ) ∞
      (fun y ↦ d₂.div y (d₂.sectionAt a y) (f y)) (V ∩ d₂.baseSet a) := by
  intro d₂
  refine contMDiffOn_generalLinearGroup_of_val (hV.inter (d₂.isOpen_baseSet a)) ?_
  let eE := modelFrameEquiv E n
  let t := trivializationAt E (TangentSpace I) a
  refine contMDiffOn_matrix_of_entries I fun i j ↦ ?_
  -- The `(i, j)` entry is the `i`-th coordinate of the `j`-th frame vector.
  have hcoord : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (fun v : E ↦ (eE.symm v) i) :=
    ((ContinuousLinearMap.proj (R := ℝ) i).comp eE.symm.toContinuousLinearMap).contMDiff
  refine (hcoord.comp_contMDiffOn ((hf_sm j).mono inter_subset_left)).congr fun y hy ↦ ?_
  have hyU : y ∈ t.baseSet := hy.right
  have hmul := congrArg (fun (fr : LinearFrame I n M y) ↦
    ((d₂.sectionAt a y).symm (fr (Pi.single j 1))) i) (d₂.smul_div y (d₂.sectionAt a y) (f y))
  have hlhs : ((d₂.sectionAt a y).symm
      ((op (d₂.div y (d₂.sectionAt a y) (f y)) • d₂.sectionAt a y) (Pi.single j 1))) i =
      (d₂.div y (d₂.sectionAt a y) (f y)).val i j := by
    rw [linearFrame_op_smul_apply, ContinuousLinearEquiv.symm_apply_apply]
    simp [Matrix.mulVec_single]
  rw [hlhs] at hmul
  have hsx : d₂.sectionAt a y = eE.trans (t.continuousLinearEquivAt ℝ y hyU).symm :=
    dite_eq_left hyU
  rw [hmul, hsx]
  -- Unfold the composition on the right-hand side.
  change ((eE.trans (t.continuousLinearEquivAt ℝ y hyU).symm).symm (f y (Pi.single j 1))) i =
    (eE.symm (t ⟨y, f y (Pi.single j 1)⟩).snd) i
  simp only [ContinuousLinearEquiv.symm_trans_apply, ContinuousLinearEquiv.symm_symm,
    t.continuousLinearEquivAt_apply ℝ y hyU]

end Transition

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {p q : ℕ}

/-! ### The orthonormal frame bundle `OrthonormalFrame I g` -/

section Orthonormal

variable [Fact (Module.finrank ℝ E = p + q)] (g : PseudoRiemannianMetric I p q M)

/-- The domain of the chosen smooth local orthonormal frame around `a`. -/
private def localOrthonormalSet (a : M) : Set M :=
  (exists_localSmoothOrthonormalFrame I g a).choose

/-- The chosen smooth local orthonormal frame around `a`. -/
private def localOrthonormalSection (a : M) : ∀ y, OrthonormalFrame I g y :=
  (exists_localSmoothOrthonormalFrame I g a).choose_spec.choose

private lemma localOrthonormal_spec (a : M) :
    IsOpen (localOrthonormalSet I g a) ∧ a ∈ localOrthonormalSet I g a ∧
      localOrthonormalSet I g a ⊆ (trivializationAt E (TangentSpace I) a).baseSet ∧
      ∀ i : Fin (p + q), ContMDiffOn I 𝓘(ℝ, E) ∞
        (fun y ↦ (trivializationAt E (TangentSpace I) a
          ⟨y, (localOrthonormalSection I g a y).val (Pi.single i 1)⟩).snd)
        (localOrthonormalSet I g a) :=
  (exists_localSmoothOrthonormalFrame I g a).choose_spec.choose_spec

/-- Local-section data constructing the smooth principal `O(p, q)`-bundle on
`OrthonormalFrame I g`: the local sections are the smooth local orthonormal frames of
`exists_localSmoothOrthonormalFrame`. -/
def orthonormalFrameLocalSectionData :
    LocalSectionBundleData (G := IndefOrthogonalGroup p q)
      I 𝓘(ℝ, indefOrthogonalLieModel p q) (OrthonormalFrame I g) where
  action_free _ f _ h := orthonormalFrame_action_free I g f h
  action_transitive _ f₁ f₂ := orthonormalFrame_action_transitive I g f₁ f₂
  baseSet := localOrthonormalSet I g
  isOpen_baseSet a := (localOrthonormal_spec I g a).left
  mem_baseSet a := (localOrthonormal_spec I g a).right.left
  sectionAt := localOrthonormalSection I g
  contMDiffOn_transition a₁ a₂ := by
    have h1 := localOrthonormal_spec I g a₁
    have h2 := localOrthonormal_spec I g a₂
    refine contMDiffOn_indefOrthogonalGroup_of_val (h1.left.inter h2.left) ?_
    exact contMDiffOn_transition_of_orthonormal I g h1.right.right.left h2.right.right.left
      (fun y ↦ (localOrthonormalSection I g a₁ y).property)
      h1.right.right.right h2.right.right.right
      fun y ↦ congrArg Subtype.val (orthonormalFrame_action_transitive I g
        (localOrthonormalSection I g a₁ y) (localOrthonormalSection I g a₂ y)).choose_spec

/-- Fibre topology on `OrthonormalFrame I g m`. -/
scoped instance instTopologicalSpaceOrthonormalFrameFiber (m : M) :
    TopologicalSpace (OrthonormalFrame I g m) :=
  (orthonormalFrameLocalSectionData I g).fiberTopology m

/-- Total-space topology on `TotalSpace (O(p, q)) (OrthonormalFrame I g)`. -/
scoped instance instTopologicalSpaceOrthonormalFrameTotalSpace :
    TopologicalSpace (TotalSpace (IndefOrthogonalGroup p q) (OrthonormalFrame I g)) :=
  (orthonormalFrameLocalSectionData I g).totalSpaceTopology

/-- Fibre bundle structure on `OrthonormalFrame I g`, with fibre `O(p, q)`. -/
scoped instance instFiberBundleOrthonormalFrame :
    FiberBundle (IndefOrthogonalGroup p q) (OrthonormalFrame I g) :=
  (orthonormalFrameLocalSectionData I g).fiberBundle

/-- Principal `O(p, q)`-bundle structure on `OrthonormalFrame I g`. -/
scoped instance instPrincipalBundleOrthonormalFrame :
    PrincipalBundle (IndefOrthogonalGroup p q) (OrthonormalFrame I g) :=
  (orthonormalFrameLocalSectionData I g).principalBundle

/-- Smooth (`C^∞`) fibre bundle structure on `OrthonormalFrame I g`. -/
scoped instance instContMDiffFiberBundleOrthonormalFrame :
    ContMDiffFiberBundle ∞ (IndefOrthogonalGroup p q) (OrthonormalFrame I g)
      I 𝓘(ℝ, indefOrthogonalLieModel p q) :=
  (orthonormalFrameLocalSectionData I g).contMDiffFiberBundle

/-- The continuous subgroup inclusion `O(p, q) →ₜ* GL(p + q, ℝ)`. -/
@[expose] def indefOrthogonalInclHom (p q : ℕ) :
    IndefOrthogonalGroup p q →ₜ* Matrix.GeneralLinearGroup (Fin (p + q)) ℝ :=
  ContinuousMonoidHom.mk (IndefOrthogonalGroup p q).subtype continuous_subtype_val

/-- The inclusion `OrthonormalFrame I g → LinearFrame I (p + q) M` of the orthonormal frames
into all frames is smooth (`C^∞`) as a map of total spaces. -/
theorem contMDiff_orthonormalFrameReduction :
    ContMDiff (I.prod 𝓘(ℝ, indefOrthogonalLieModel p q))
      (I.prod 𝓘(ℝ, Matrix (Fin (p + q)) (Fin (p + q)) ℝ)) ∞
      (fun z : ManifoldTotalSpace (IndefOrthogonalGroup p q) (OrthonormalFrame I g) ↦
        ManifoldTotalSpace.homeomorph (Matrix.GeneralLinearGroup (Fin (p + q)) ℝ)
          (LinearFrame I (p + q) M)
          ⟨((ManifoldTotalSpace.homeomorph (IndefOrthogonalGroup p q)
              (OrthonormalFrame I g)).symm z).proj,
            ((ManifoldTotalSpace.homeomorph (IndefOrthogonalGroup p q)
              (OrthonormalFrame I g)).symm z).snd.val⟩) :=
  (orthonormalFrameLocalSectionData I g).contMDiff_fiberwiseMap_of_sections
    (linearFrameLocalSectionData I (p + q))
    (ι := (indefOrthogonalInclHom p q).toMonoidHom)
    (contMDiff_indefOrthogonalGroup_subtypeVal p q)
    (fun _ f ↦ f.val) (fun _ _ _ ↦ rfl) fun a ↦
      contMDiffOn_div_linearFrame I (localOrthonormal_spec I g a).left
        (fun y ↦ (localOrthonormalSection I g a y).val)
        (localOrthonormal_spec I g a).right.right.right

/-- **Subsection 4.3 (the `O(p, q)`-reduction of a metric)**: the bundle `OrthonormalFrame I g`
of orthonormal frames of a metric `g` of signature `(p, q)` is a reduction of the frame bundle
`LinearFrame I (p + q) M` along the inclusion `O(p, q) → GL(p + q, ℝ)`. -/
def orthonormalFrameReduction :
    PrincipalReduction (indefOrthogonalInclHom p q)
      (OrthonormalFrame I g) (LinearFrame I (p + q) M) where
  toFun _ f := f.val
  continuous_total :=
    continuous_totalSpace_of_contMDiff (r := fun _ (f : OrthonormalFrame I g _) ↦ f.val)
      (contMDiff_orthonormalFrameReduction I g)
  equivariant _ _ _ := rfl

end Orthonormal

/-! ### The oriented orthonormal frame bundle `OrientedOrthonormalFrame I g ori` -/

section Oriented

variable [NeZero (p + q)] [Fact (Module.finrank ℝ E = p + q)]
  (g : PseudoRiemannianMetric I p q M) (ori : ManifoldOrientation I (p + q) M)

/-- The domain of the chosen smooth local oriented orthonormal frame around `a`. -/
private def localOrientedOrthonormalSet (a : M) : Set M :=
  (exists_localSmoothOrientedOrthonormalFrame I g ori a).choose

/-- The chosen smooth local oriented orthonormal frame around `a`. -/
private def localOrientedOrthonormalSection (a : M) :
    ∀ y, OrientedOrthonormalFrame I g ori y :=
  (exists_localSmoothOrientedOrthonormalFrame I g ori a).choose_spec.choose

private lemma localOrientedOrthonormal_spec (a : M) :
    IsOpen (localOrientedOrthonormalSet I g ori a) ∧
      a ∈ localOrientedOrthonormalSet I g ori a ∧
      localOrientedOrthonormalSet I g ori a ⊆ (trivializationAt E (TangentSpace I) a).baseSet ∧
      ∀ i : Fin (p + q), ContMDiffOn I 𝓘(ℝ, E) ∞
        (fun y ↦ (trivializationAt E (TangentSpace I) a
          ⟨y, (localOrientedOrthonormalSection I g ori a y).val (Pi.single i 1)⟩).snd)
        (localOrientedOrthonormalSet I g ori a) :=
  (exists_localSmoothOrientedOrthonormalFrame I g ori a).choose_spec.choose_spec

/-- Local-section data constructing the smooth principal `SO(p, q)`-bundle on
`OrientedOrthonormalFrame I g ori` (for `p + q > 0`): the local sections are the smooth local
oriented orthonormal frames of `exists_localSmoothOrientedOrthonormalFrame`. -/
def orientedOrthonormalFrameLocalSectionData :
    LocalSectionBundleData (G := IndefSpecialOrthogonalGroup p q)
      I 𝓘(ℝ, indefSpecialOrthogonalLieModel p q)
      (OrientedOrthonormalFrame I g ori) where
  action_free _ f _ h := orientedOrthonormalFrame_action_free I g ori f h
  action_transitive _ f₁ f₂ := orientedOrthonormalFrame_action_transitive I g ori f₁ f₂
  baseSet := localOrientedOrthonormalSet I g ori
  isOpen_baseSet a := (localOrientedOrthonormal_spec I g ori a).left
  mem_baseSet a := (localOrientedOrthonormal_spec I g ori a).right.left
  sectionAt := localOrientedOrthonormalSection I g ori
  contMDiffOn_transition a₁ a₂ := by
    have h1 := localOrientedOrthonormal_spec I g ori a₁
    have h2 := localOrientedOrthonormal_spec I g ori a₂
    refine contMDiffOn_indefSpecialOrthogonalGroup_of_val (h1.left.inter h2.left) ?_
    exact contMDiffOn_transition_of_orthonormal I g h1.right.right.left h2.right.right.left
      (fun y ↦ (localOrientedOrthonormalSection I g ori a₁ y).property.left)
      h1.right.right.right h2.right.right.right
      fun y ↦ congrArg Subtype.val (orientedOrthonormalFrame_action_transitive I g ori
        (localOrientedOrthonormalSection I g ori a₁ y)
        (localOrientedOrthonormalSection I g ori a₂ y)).choose_spec

/-- Fibre topology on `OrientedOrthonormalFrame I g ori m`. -/
scoped instance instTopologicalSpaceOrientedOrthonormalFrameFiber (m : M) :
    TopologicalSpace (OrientedOrthonormalFrame I g ori m) :=
  (orientedOrthonormalFrameLocalSectionData I g ori).fiberTopology m

/-- Total-space topology on `TotalSpace (SO(p, q)) (OrientedOrthonormalFrame I g ori)`. -/
scoped instance instTopologicalSpaceOrientedOrthonormalFrameTotalSpace :
    TopologicalSpace (TotalSpace (IndefSpecialOrthogonalGroup p q)
      (OrientedOrthonormalFrame I g ori)) :=
  (orientedOrthonormalFrameLocalSectionData I g ori).totalSpaceTopology

/-- Fibre bundle structure on `OrientedOrthonormalFrame I g ori`, with fibre `SO(p, q)`. -/
scoped instance instFiberBundleOrientedOrthonormalFrame :
    FiberBundle (IndefSpecialOrthogonalGroup p q) (OrientedOrthonormalFrame I g ori) :=
  (orientedOrthonormalFrameLocalSectionData I g ori).fiberBundle

/-- Principal `SO(p, q)`-bundle structure on `OrientedOrthonormalFrame I g ori`. -/
scoped instance instPrincipalBundleOrientedOrthonormalFrame :
    PrincipalBundle (IndefSpecialOrthogonalGroup p q) (OrientedOrthonormalFrame I g ori) :=
  (orientedOrthonormalFrameLocalSectionData I g ori).principalBundle

/-- Smooth (`C^∞`) fibre bundle structure on `OrientedOrthonormalFrame I g ori`. -/
scoped instance instContMDiffFiberBundleOrientedOrthonormalFrame :
    ContMDiffFiberBundle ∞ (IndefSpecialOrthogonalGroup p q) (OrientedOrthonormalFrame I g ori)
      I 𝓘(ℝ, indefSpecialOrthogonalLieModel p q) :=
  (orientedOrthonormalFrameLocalSectionData I g ori).contMDiffFiberBundle

/-- The continuous subgroup inclusion `SO(p, q) →ₜ* GL(p + q, ℝ)`. -/
@[expose] def indefSpecialOrthogonalInclHom (p q : ℕ) :
    IndefSpecialOrthogonalGroup p q →ₜ* Matrix.GeneralLinearGroup (Fin (p + q)) ℝ :=
  ContinuousMonoidHom.mk
    { toFun := fun g ↦ Matrix.SpecialLinearGroup.toGL g.val
      map_one' := Units.ext rfl
      map_mul' := fun _ _ ↦ Units.ext rfl }
    (Matrix.SpecialLinearGroup.continuous_toGL.comp continuous_subtype_val)

/-- The inclusion `OrientedOrthonormalFrame I g ori → LinearFrame I (p + q) M` of the oriented
orthonormal frames into all frames is smooth (`C^∞`) as a map of total spaces. -/
theorem contMDiff_orientedOrthonormalFrameReduction :
    ContMDiff (I.prod 𝓘(ℝ, indefSpecialOrthogonalLieModel p q))
      (I.prod 𝓘(ℝ, Matrix (Fin (p + q)) (Fin (p + q)) ℝ)) ∞
      (fun z : ManifoldTotalSpace (IndefSpecialOrthogonalGroup p q)
          (OrientedOrthonormalFrame I g ori) ↦
        ManifoldTotalSpace.homeomorph (Matrix.GeneralLinearGroup (Fin (p + q)) ℝ)
          (LinearFrame I (p + q) M)
          ⟨((ManifoldTotalSpace.homeomorph (IndefSpecialOrthogonalGroup p q)
              (OrientedOrthonormalFrame I g ori)).symm z).proj,
            ((ManifoldTotalSpace.homeomorph (IndefSpecialOrthogonalGroup p q)
              (OrientedOrthonormalFrame I g ori)).symm z).snd.val⟩) :=
  (orientedOrthonormalFrameLocalSectionData I g ori).contMDiff_fiberwiseMap_of_sections
    (linearFrameLocalSectionData I (p + q))
    (ι := (indefSpecialOrthogonalInclHom p q).toMonoidHom)
    (contMDiff_indefSpecialOrthogonalGroup_toGL p q)
    (fun _ f ↦ f.val) (fun _ _ _ ↦ rfl) fun a ↦
      contMDiffOn_div_linearFrame I (localOrientedOrthonormal_spec I g ori a).left
        (fun y ↦ (localOrientedOrthonormalSection I g ori a y).val)
        (localOrientedOrthonormal_spec I g ori a).right.right.right

/-- **Subsection 4.3 (the `SO(p, q)`-reduction of a metric and an orientation)**: the bundle
`OrientedOrthonormalFrame I g ori` of oriented orthonormal frames is a reduction of the frame
bundle `LinearFrame I (p + q) M` along the inclusion `SO(p, q) → GL(p + q, ℝ)`. -/
def orientedOrthonormalFrameReduction :
    PrincipalReduction (indefSpecialOrthogonalInclHom p q)
      (OrientedOrthonormalFrame I g ori) (LinearFrame I (p + q) M) where
  toFun _ f := f.val
  continuous_total :=
    continuous_totalSpace_of_contMDiff
      (r := fun _ (f : OrientedOrthonormalFrame I g ori _) ↦ f.val)
      (contMDiff_orientedOrthonormalFrameReduction I g ori)
  equivariant _ _ _ := rfl

end Oriented

end OrthonormalFrameBundles

end Papers.arxiv_math_ph_0106007
