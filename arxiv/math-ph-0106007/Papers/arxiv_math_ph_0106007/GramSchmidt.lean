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

public import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
public import Papers.arxiv_math_ph_0106007.LinearFrameBundle
public import Papers.arxiv_math_ph_0106007.LocalSectionBundles
public import TauCeti.Geometry.Manifold.FiberBundle.Basic

/-!
# Smooth local orthonormal frames by indefinite Gram-Schmidt

Subsection 4.3 of `arXiv:math-ph/0106007v2` identifies a metric tensor of signature `(p, q)`
with a reduction of the frame bundle `FM` to `O(p, q)`: the reduced bundle consists of the
orthonormal frames. For that bundle to be a smooth principal bundle one needs smooth local
sections, that is, smooth local orthonormal frames. This module constructs them.

* `exists_localSmoothOrthonormalFrame`: a pseudo-Riemannian metric of signature `(p, q)` has a
  smooth `(p, q)`-orthonormal frame on a neighbourhood of every point.
* `exists_orientedOrthonormalFrame`: on an oriented manifold of positive dimension every point
  has a positively oriented orthonormal frame.
* `exists_localSmoothOrientedOrthonormalFrame`: on an oriented manifold of positive dimension
  the smooth local orthonormal frame can be chosen positively oriented.

The construction is the Gram-Schmidt process for an indefinite form. Working in a
trivialization of `TM`, the metric becomes a smooth family `B y` of symmetric bilinear forms on
the model space `E`. Starting from vectors `v₀ i` which are orthonormal for `B a`, we set
`u_k = v₀ k - ∑_{j < k} η_j B(v₀ k, e_j) e_j` and `e_k = u_k / √(η_k B(u_k, u_k))`, where
`η_j = ±1` are the diagonal entries of `η`. Since `η_k B(u_k, u_k) = 1` at `a`, this quantity
stays positive near `a`, which is all that is needed: no positivity of `B` is used.
-/

public section

noncomputable section

open Bundle FiberBundle MulOpposite Set Topology
open scoped ContDiff Manifold

namespace Papers.arxiv_math_ph_0106007

/-! ### The Gram-Schmidt process for a smooth family of indefinite forms -/

section GramSchmidt

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  [TopologicalSpace M] [ChartedSpace H M]

/-- The projection step: if the vectors `e i`, `i ∈ s`, are orthogonal for `B` with
`B (e i) (e i) = η i = ±1`, then `v - ∑ i ∈ s, η i * B v (e i) • e i` is `B`-orthogonal to each
of them. -/
private lemma sub_proj_orth {ι : Type*} [DecidableEq ι] (B : E →L[ℝ] E →L[ℝ] ℝ) {η : ι → ℝ}
    (hη : ∀ i, η i * η i = 1) (s : Finset ι) (v : E) (e : ι → E)
    (he : ∀ i ∈ s, ∀ j ∈ s, B (e i) (e j) = Matrix.diagonal η i j) {j : ι} (hj : j ∈ s) :
    B (v - ∑ i ∈ s, (η i * B v (e i)) • e i) (e j) = 0 := by
  have hsum : ∑ i ∈ s, η i * B v (e i) * B (e i) (e j) = B v (e j) := by
    rw [Finset.sum_eq_single_of_mem j hj]
    · rw [he j hj j hj, Matrix.diagonal_apply_eq]
      linear_combination B v (e j) * hη j
    · intro i hi hij
      rw [he i hi j hj, Matrix.diagonal_apply_ne _ hij, mul_zero]
  simp only [map_sub, sub_apply, map_sum, FunLike.coe_sum, Finset.sum_apply, map_smul,
    smul_apply, smul_eq_mul]
  rw [hsum, sub_self]

/-- The normalization step: if `η = ±1` and `η * B u u > 0`, then rescaling `u` by
`1 / √(η * B u u)` gives a vector of `B`-square `η`. -/
private lemma inv_sqrt_smul_apply_self (B : E →L[ℝ] E →L[ℝ] ℝ) {η : ℝ} (hη : η * η = 1)
    {u : E} (hu : 0 < η * B u u) :
    B ((Real.sqrt (η * B u u))⁻¹ • u) ((Real.sqrt (η * B u u))⁻¹ • u) = η := by
  have hBne : B u u ≠ 0 := fun h ↦ hu.ne' (by rw [h, mul_zero])
  have hsq : (Real.sqrt (η * B u u))⁻¹ * ((Real.sqrt (η * B u u))⁻¹ * B u u) =
      (η * B u u)⁻¹ * B u u := by
    rw [← mul_assoc, ← mul_inv, Real.mul_self_sqrt hu.le]
  simp only [map_smul, smul_apply, smul_eq_mul]
  rw [hsq, mul_inv, mul_assoc, inv_mul_cancel₀ hBne, mul_one, inv_eq_of_mul_eq_one_right hη]

/-- If `s` is smooth and positive on `V`, then so is `1 / √s`. -/
private lemma contMDiffOn_inv_sqrt {s : M → ℝ} {V : Set M}
    (hs : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ s V) (hpos : ∀ y ∈ V, 0 < s y) :
    ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (fun y ↦ (Real.sqrt (s y))⁻¹) V := fun y hy ↦
  have hsqrt : ContMDiffWithinAt I 𝓘(ℝ, ℝ) ∞ (fun z ↦ Real.sqrt (s z)) V y :=
    ((Real.contDiffAt_sqrt (hpos y hy).ne').contMDiffAt.of_le le_top).comp_contMDiffWithinAt y
      (hs y hy)
  ((contDiffAt_inv ℝ (Real.sqrt_pos.mpr (hpos y hy)).ne').contMDiffAt.of_le
    le_top).comp_contMDiffWithinAt y hsqrt

/-- The state of the Gram-Schmidt process after `k` steps, for a family `B y` of bilinear forms
on `E`, signs `η`, and initial vectors `v₀` at the point `a`: on the open neighbourhood `V` of
`a`, the first `k` of the vector fields `e i` are smooth, are orthogonal for `B y` with
`B y (e i y) (e i y) = η i`, and take the values `v₀ i` at `a`. -/
private structure IsGramSchmidtStage {n : ℕ} (B : M → E →L[ℝ] E →L[ℝ] ℝ) (η : Fin n → ℝ)
    (v₀ : Fin n → E) (a : M) (k : ℕ) (V : Set M) (e : Fin n → M → E) : Prop where
  /-- The domain is open. -/
  isOpen : IsOpen V
  /-- The domain contains the base point. -/
  mem : a ∈ V
  /-- The first `k` vector fields are smooth. -/
  contMDiffOn : ∀ i : Fin n, i.val < k → ContMDiffOn I 𝓘(ℝ, E) ∞ (e i) V
  /-- The first `k` vector fields are orthonormal with signs `η`. -/
  orth : ∀ y ∈ V, ∀ i j : Fin n, i.val < k → j.val < k →
    B y (e i y) (e j y) = Matrix.diagonal η i j
  /-- The first `k` vector fields extend the initial vectors. -/
  apply_base : ∀ i : Fin n, i.val < k → e i a = v₀ i

/-- **One step of the smooth indefinite Gram-Schmidt process.** Given the first `k` vector
fields on `V₀`, the next one exists on a possibly smaller neighbourhood of `a`. -/
private theorem IsGramSchmidtStage.succ {n k : ℕ} (hk : k < n) {η : Fin n → ℝ}
    (hη : ∀ i, η i * η i = 1) {U V₀ : Set M} {a : M} {B : M → E →L[ℝ] E →L[ℝ] ℝ}
    (hB_smooth : ContMDiffOn I 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ) ∞ B U)
    (hB_symm : ∀ y ∈ U, ∀ u v : E, B y u v = B y v u)
    {v₀ : Fin n → E} (hv₀ : ∀ i j : Fin n, B a (v₀ i) (v₀ j) = Matrix.diagonal η i j)
    {e : Fin n → M → E} (hV₀U : V₀ ⊆ U) (h : IsGramSchmidtStage I B η v₀ a k V₀ e) :
    ∃ (V : Set M) (e' : Fin n → M → E), V ⊆ V₀ ∧ IsGramSchmidtStage I B η v₀ a (k + 1) V e' := by
  classical
  let idx : Fin n := ⟨k, hk⟩
  let s₀ : Finset (Fin n) := Finset.univ.filter fun i ↦ i.val < k
  have hmem : ∀ {i : Fin n}, i ∈ s₀ ↔ i.val < k := by simp [s₀]
  have hne : ∀ {i : Fin n}, i.val < k → i ≠ idx := fun hi h ↦ hi.ne (congrArg Fin.val h)
  have hB_V₀ : ContMDiffOn I 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ) ∞ B V₀ := hB_smooth.mono hV₀U
  -- Subtract from `v₀ k` its components along the vector fields already constructed.
  let u : M → E := fun y ↦ v₀ idx - ∑ j ∈ s₀, (η j * B y (v₀ idx) (e j y)) • e j y
  have hu_sm : ContMDiffOn I 𝓘(ℝ, E) ∞ u V₀ := by
    refine contMDiffOn_const.sub (contMDiffOn_finsetSum fun j hj ↦ ?_)
    have hej := h.contMDiffOn j (hmem.mp hj)
    exact (contMDiffOn_const.mul ((hB_V₀.clm_apply contMDiffOn_const).clm_apply hej)).smul hej
  have hu_a : u a = v₀ idx := by
    have hsum : ∑ j ∈ s₀, (η j * B a (v₀ idx) (e j a)) • e j a = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        rw [h.apply_base j (hmem.mp hj), hv₀, Matrix.diagonal_apply_ne _ (hne (hmem.mp hj)).symm,
          mul_zero, zero_smul]
    simp only [u, hsum, sub_zero]
  have hu_orth : ∀ y ∈ V₀, ∀ j : Fin n, j.val < k → B y (u y) (e j y) = 0 := fun y hy j hj ↦
    sub_proj_orth (B y) hη s₀ (v₀ idx) (fun i ↦ e i y)
      (fun i hi j hj ↦ h.orth y hy i j (hmem.mp hi) (hmem.mp hj)) (hmem.mpr hj)
  -- The function `s = η_k B(u, u)` is `1` at `a`, hence positive on a neighbourhood `V` of `a`.
  let s : M → ℝ := fun y ↦ η idx * B y (u y) (u y)
  have hs_sm : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ s V₀ :=
    contMDiffOn_const.mul ((hB_V₀.clm_apply hu_sm).clm_apply hu_sm)
  have hs_a : s a = 1 := by simp only [s, hu_a, hv₀, Matrix.diagonal_apply_eq, hη]
  let V : Set M := V₀ ∩ s ⁻¹' Set.Ioi 0
  have hVV₀ : V ⊆ V₀ := Set.inter_subset_left
  -- Normalize `u` on `V` to obtain the new vector field.
  let enew : M → E := fun y ↦ (Real.sqrt (s y))⁻¹ • u y
  have henew_sm : ContMDiffOn I 𝓘(ℝ, E) ∞ enew V :=
    (contMDiffOn_inv_sqrt I (hs_sm.mono hVV₀) fun y hy ↦ hy.right).smul (hu_sm.mono hVV₀)
  have henew_a : enew a = v₀ idx := by
    simp only [enew, hs_a, Real.sqrt_one, inv_one, one_smul, hu_a]
  have henew_orth : ∀ y ∈ V, ∀ j : Fin n, j.val < k → B y (enew y) (e j y) = 0 := fun y hy j hj ↦ by
    simp only [enew, map_smul, smul_apply, smul_eq_mul, hu_orth y (hVV₀ hy) j hj, mul_zero]
  have henew_self : ∀ y ∈ V, B y (enew y) (enew y) = η idx := fun y hy ↦
    inv_sqrt_smul_apply_self (B y) (hη idx) hy.right
  -- The new family replaces the `k`-th vector field by `enew`.
  have hupd_lt : ∀ {i : Fin n}, i.val < k → Function.update e idx enew i = e i := fun hi ↦
    Function.update_of_ne (hne hi) enew e
  have hupd_idx : Function.update e idx enew idx = enew := Function.update_self idx enew e
  have hcases : ∀ {i : Fin n}, i.val < k + 1 → i.val < k ∨ i = idx := fun hi ↦
    (Nat.lt_succ_iff_lt_or_eq.mp hi).imp_right fun h ↦ Fin.ext h
  refine ⟨V, Function.update e idx enew, hVV₀,
    ⟨hs_sm.continuousOn.isOpen_inter_preimage h.isOpen isOpen_Ioi, ⟨h.mem, by simp [hs_a]⟩,
      fun i hi ↦ ?_, fun y hy i j hi hj ↦ ?_, fun i hi ↦ ?_⟩⟩
  · rcases hcases hi with hi | rfl
    · rw [hupd_lt hi]; exact (h.contMDiffOn i hi).mono hVV₀
    · rw [hupd_idx]; exact henew_sm
  · rcases hcases hi with hi | rfl <;> rcases hcases hj with hj | rfl
    · rw [hupd_lt hi, hupd_lt hj]; exact h.orth y (hVV₀ hy) i j hi hj
    · rw [hupd_lt hi, hupd_idx, hB_symm y (hV₀U (hVV₀ hy)), henew_orth y hy i hi,
        Matrix.diagonal_apply_ne _ (hne hi)]
    · rw [hupd_lt hj, hupd_idx, henew_orth y hy j hj, Matrix.diagonal_apply_ne _ (hne hj).symm]
    · rw [hupd_idx, henew_self y hy, Matrix.diagonal_apply_eq]
  · rcases hcases hi with hi | rfl
    · rw [hupd_lt hi]; exact h.apply_base i hi
    · rw [hupd_idx]; exact henew_a

/-- **Smooth indefinite Gram-Schmidt** in a fixed vector space `E`. Let `B y` be a smooth family
of symmetric bilinear forms on `E`, for `y` in an open set `U`, and let `v₀ i` be vectors with
`B a (v₀ i) (v₀ j) = η i δ_{ij}` at a point `a ∈ U`, where `η i = ±1`. Then on a neighbourhood
`V ⊆ U` of `a` there are smooth vector fields `e i` extending the `v₀ i`, with
`B y (e i y) (e j y) = η i δ_{ij}` for all `y ∈ V`. -/
private theorem exists_smooth_orthonormal_family {n : ℕ} {η : Fin n → ℝ}
    (hη : ∀ i, η i * η i = 1) {U : Set M} (hU : IsOpen U) {a : M} (ha : a ∈ U)
    {B : M → E →L[ℝ] E →L[ℝ] ℝ}
    (hB_smooth : ContMDiffOn I 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ) ∞ B U)
    (hB_symm : ∀ y ∈ U, ∀ u v : E, B y u v = B y v u)
    {v₀ : Fin n → E} (hv₀ : ∀ i j : Fin n, B a (v₀ i) (v₀ j) = Matrix.diagonal η i j) :
    ∃ (V : Set M) (e : Fin n → M → E),
      IsOpen V ∧ a ∈ V ∧ V ⊆ U ∧ (∀ i, ContMDiffOn I 𝓘(ℝ, E) ∞ (e i) V) ∧
      (∀ y ∈ V, ∀ i j, B y (e i y) (e j y) = Matrix.diagonal η i j) ∧ ∀ i, e i a = v₀ i := by
  have key : ∀ k ≤ n, ∃ (V : Set M) (e : Fin n → M → E),
      V ⊆ U ∧ IsGramSchmidtStage I B η v₀ a k V e := by
    intro k
    induction k with
    | zero =>
      exact fun _ ↦ ⟨U, fun i _ ↦ v₀ i, Subset.rfl, hU, ha,
        fun _ hi ↦ absurd hi (Nat.not_lt_zero _), fun _ _ _ _ hi ↦ absurd hi (Nat.not_lt_zero _),
        fun _ hi ↦ absurd hi (Nat.not_lt_zero _)⟩
    | succ k ih =>
      intro hk
      obtain ⟨V₀, e, hV₀U, h⟩ := ih (Nat.le_of_succ_le hk)
      obtain ⟨V, e', hVV₀, h'⟩ := h.succ I hk hη hB_smooth hB_symm hv₀ hV₀U
      exact ⟨V, e', hVV₀.trans hV₀U, h'⟩
  obtain ⟨V, e, hVU, h⟩ := key n le_rfl
  exact ⟨V, e, h.isOpen, h.mem, hVU, fun i ↦ h.contMDiffOn i i.isLt,
    fun y hy i j ↦ h.orth y hy i j i.isLt j.isLt, fun i ↦ h.apply_base i i.isLt⟩

end GramSchmidt

/-! ### Smooth local orthonormal frames -/

section LocalFrames

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [FiniteDimensional ℝ E] in
/-- Vectors `e i` with `B (e i) (e j) = η i δ_{ij}` and all `η i ≠ 0` are linearly
independent. -/
private lemma linearIndependent_of_apply_eq_diagonal {n : ℕ} (B : E →L[ℝ] E →L[ℝ] ℝ)
    {e : Fin n → E} {η : Fin n → ℝ} (hη : ∀ i, η i ≠ 0)
    (he : ∀ i j, B (e i) (e j) = Matrix.diagonal η i j) : LinearIndependent ℝ e := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have h0 := congrArg (fun v ↦ B v (e i)) hc
  simp only [map_zero, zero_apply, map_sum, FunLike.coe_sum, Finset.sum_apply, map_smul,
    smul_apply, smul_eq_mul] at h0
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i) fun j _ hji ↦ by
    rw [he j i, Matrix.diagonal_apply_ne _ hji, mul_zero], he i i, Matrix.diagonal_apply_eq] at h0
  exact (mul_eq_zero.mp h0).resolve_right (hη i)

private lemma etaDiag_ne_zero (p q : ℕ) (i : Fin (p + q)) : etaDiag p q i ≠ 0 := fun h ↦ by
  have h1 := etaDiag_mul_self p q i
  rw [h, mul_zero] at h1
  exact zero_ne_one h1

/-- The linear isomorphism `ℝ^{p+q} ≃ E` sending the standard basis to a family `e` of
`p + q = dim E` vectors which is `(p, q)`-orthonormal for a bilinear form `B`. -/
private def frameCLEOfOrthonormalVectors {p q : ℕ} [hn : Fact (Module.finrank ℝ E = p + q)]
    (B : E →L[ℝ] E →L[ℝ] ℝ) (e : Fin (p + q) → E)
    (he : ∀ i j : Fin (p + q), B (e i) (e j) = etaMatrix p q i j) :
    (Fin (p + q) → ℝ) ≃L[ℝ] E :=
  have hli : LinearIndependent ℝ e :=
    linearIndependent_of_apply_eq_diagonal B (etaDiag_ne_zero p q) he
  (Module.Basis.mk hli (hli.span_eq_top_of_card_eq_finrank'
    (by rw [Fintype.card_fin, hn.out])).ge).equivFun.symm.toContinuousLinearEquiv

private lemma frameCLEOfOrthonormalVectors_single {p q : ℕ}
    [Fact (Module.finrank ℝ E = p + q)]
    (B : E →L[ℝ] E →L[ℝ] ℝ) (e : Fin (p + q) → E)
    (he : ∀ i j : Fin (p + q), B (e i) (e j) = etaMatrix p q i j) (i : Fin (p + q)) :
    frameCLEOfOrthonormalVectors B e he (Pi.single i 1) = e i := by
  simp [frameCLEOfOrthonormalVectors, Module.Basis.equivFun_symm_apply, Pi.single_apply]

/-- The linear frame at `y` whose `i`-th vector has coordinates `e i` in the trivialization of
`TM` centred at `a`, for vectors `e i` which are `(p, q)`-orthonormal for the metric in those
coordinates. -/
private def frameOfCoordinates {p q : ℕ} [Fact (Module.finrank ℝ E = p + q)]
    (g : PseudoRiemannianMetric I p q M) (a : M) {y : M}
    (hy : y ∈ (trivializationAt E (TangentSpace I) a).baseSet) (e : Fin (p + q) → E)
    (he : ∀ i j, g.metric.inCoordinates a y (e i) (e j) = etaMatrix p q i j) :
    LinearFrame I (p + q) M y :=
  (frameCLEOfOrthonormalVectors (g.metric.inCoordinates a y) e he).trans
    ((trivializationAt E (TangentSpace I) a).continuousLinearEquivAt ℝ y hy).symm

private lemma frameOfCoordinates_single {p q : ℕ} [Fact (Module.finrank ℝ E = p + q)]
    (g : PseudoRiemannianMetric I p q M) (a : M) {y : M}
    (hy : y ∈ (trivializationAt E (TangentSpace I) a).baseSet) (e : Fin (p + q) → E)
    (he : ∀ i j, g.metric.inCoordinates a y (e i) (e j) = etaMatrix p q i j) (i : Fin (p + q)) :
    frameOfCoordinates I g a hy e he (Pi.single i 1) =
      (trivializationAt E (TangentSpace I) a).symm y (e i) := by
  -- Unfold the composition defining `frameOfCoordinates`.
  change ((trivializationAt E (TangentSpace I) a).continuousLinearEquivAt ℝ y hy).symm
    (frameCLEOfOrthonormalVectors (g.metric.inCoordinates a y) e he (Pi.single i 1)) = _
  rw [frameCLEOfOrthonormalVectors_single,
    (trivializationAt E (TangentSpace I) a).continuousLinearEquivAt_symm_apply ℝ y hy]

private lemma isOrthonormalFrame_frameOfCoordinates {p q : ℕ}
    [Fact (Module.finrank ℝ E = p + q)]
    (g : PseudoRiemannianMetric I p q M) (a : M) {y : M}
    (hy : y ∈ (trivializationAt E (TangentSpace I) a).baseSet) (e : Fin (p + q) → E)
    (he : ∀ i j, g.metric.inCoordinates a y (e i) (e j) = etaMatrix p q i j) :
    IsOrthonormalFrame I g (frameOfCoordinates I g a hy e he) := fun i j ↦ by
  rw [frameOfCoordinates_single, frameOfCoordinates_single, ← g.metric.inCoordinates_apply a hy]
  exact he i j

private lemma trivializationAt_frameOfCoordinates_single {p q : ℕ}
    [Fact (Module.finrank ℝ E = p + q)]
    (g : PseudoRiemannianMetric I p q M) (a : M) {y : M}
    (hy : y ∈ (trivializationAt E (TangentSpace I) a).baseSet) (e : Fin (p + q) → E)
    (he : ∀ i j, g.metric.inCoordinates a y (e i) (e j) = etaMatrix p q i j) (i : Fin (p + q)) :
    (trivializationAt E (TangentSpace I) a
      ⟨y, frameOfCoordinates I g a hy e he (Pi.single i 1)⟩).snd = e i := by
  rw [frameOfCoordinates_single, (trivializationAt E (TangentSpace I) a).apply_mk_symm hy]

omit [FiniteDimensional ℝ E] in
/-- Gram-Schmidt for the metric `g` in the trivialization of `TM` centred at `a`: starting from
an orthonormal frame `f₀` at `a`, there are smooth `E`-valued functions `e i` near `a` which
are `(p, q)`-orthonormal for `g` in coordinates and which are the coordinates of `f₀` at `a`. -/
private lemma exists_smooth_orthonormal_coordinates {p q : ℕ}
    (g : PseudoRiemannianMetric I p q M) (a : M) {f₀ : LinearFrame I (p + q) M a}
    (hf₀ : IsOrthonormalFrame I g f₀) :
    ∃ (V : Set M) (e : Fin (p + q) → M → E),
      IsOpen V ∧ a ∈ V ∧ V ⊆ (trivializationAt E (TangentSpace I) a).baseSet ∧
      (∀ i, ContMDiffOn I 𝓘(ℝ, E) ∞ (e i) V) ∧
      (∀ y ∈ V, ∀ i j, g.metric.inCoordinates a y (e i y) (e j y) = etaMatrix p q i j) ∧
      ∀ i, e i a = (trivializationAt E (TangentSpace I) a ⟨a, f₀ (Pi.single i 1)⟩).snd := by
  let t := trivializationAt E (TangentSpace I) a
  have haU : a ∈ t.baseSet := mem_baseSet_trivializationAt E (TangentSpace I) a
  refine exists_smooth_orthonormal_family I (etaDiag_mul_self p q) t.open_baseSet haU
    (fun x hx ↦ (g.metric.contMDiffAt_inCoordinates a hx).contMDiffWithinAt)
    (fun y hy u v ↦ (g.metric.isSymm_inCoordinates a hy).eq u v) fun i j ↦ ?_
  rw [g.metric.inCoordinates_apply a haU, t.symm_apply_apply_mk haU, t.symm_apply_apply_mk haU]
  exact hf₀ i j

/-- **Local smooth `(p, q)`-orthonormal frames** (Subsection 4.3): every point `a : M` has an
open neighbourhood `V`, inside the domain of the trivialization of `TM` centred at `a`, and a
field `f` of `(p, q)`-orthonormal frames whose vectors are smooth on `V` in that
trivialization. -/
theorem exists_localSmoothOrthonormalFrame {p q : ℕ} [Fact (Module.finrank ℝ E = p + q)]
    (g : PseudoRiemannianMetric I p q M) (a : M) :
    ∃ (V : Set M) (f : ∀ y, OrthonormalFrame I g y),
      IsOpen V ∧ a ∈ V ∧ V ⊆ (trivializationAt E (TangentSpace I) a).baseSet ∧
      ∀ i : Fin (p + q),
        ContMDiffOn I 𝓘(ℝ, E) ∞
          (fun y ↦
            (trivializationAt E (TangentSpace I) a ⟨y, (f y).val (Pi.single i 1)⟩).snd) V := by
  classical
  obtain ⟨f₀, hf₀⟩ := g.exists_orthonormalFrame a
  obtain ⟨V, e, hV_open, haV, hVU, he_sm, he_orth, -⟩ :=
    exists_smooth_orthonormal_coordinates I g a hf₀
  -- On `V` use the Gram-Schmidt frame; elsewhere any orthonormal frame will do.
  let f : ∀ y, OrthonormalFrame I g y := fun y ↦
    if hy : y ∈ V then
      ⟨frameOfCoordinates I g a (hVU hy) (fun i ↦ e i y) (he_orth y hy),
        isOrthonormalFrame_frameOfCoordinates I g a (hVU hy) _ (he_orth y hy)⟩
    else ⟨(g.exists_orthonormalFrame y).choose, (g.exists_orthonormalFrame y).choose_spec⟩
  refine ⟨V, f, hV_open, haV, hVU, fun i ↦ (he_sm i).congr fun y hy ↦ ?_⟩
  simp only [f, hy, ↓reduceDIte]
  exact trivializationAt_frameOfCoordinates_single I g a (hVU hy) _ (he_orth y hy) i

/-! ### Oriented orthonormal frames -/

/-- The reflection `diag(-1, 1, ..., 1)` in the first coordinate, an element of `O(p, q)` of
determinant `-1`. -/
private def flipFirstGL (p q : ℕ) [NeZero (p + q)] :
    Matrix.GeneralLinearGroup (Fin (p + q)) ℝ :=
  let flipMat : Matrix (Fin (p + q)) (Fin (p + q)) ℝ :=
    Matrix.diagonal fun i ↦ if i = 0 then (-1 : ℝ) else 1
  have hsq : flipMat * flipMat = 1 := by
    ext i j
    simp only [flipMat, Matrix.diagonal_mul_diagonal, Matrix.one_apply, Matrix.diagonal_apply]
    split_ifs <;> norm_num
  ⟨flipMat, flipMat, hsq, hsq⟩

private lemma flipFirstGL_det (p q : ℕ) [NeZero (p + q)] :
    (flipFirstGL p q).val.det = -1 := by
  -- Unfold the underlying diagonal matrix of `flipFirstGL`.
  change (Matrix.diagonal fun i : Fin (p + q) ↦ if i = 0 then (-1 : ℝ) else 1).det = -1
  rw [Matrix.det_diagonal, Finset.prod_eq_single (0 : Fin (p + q))]
  · simp
  · intro i _ hi; simp [hi]
  · intro h; exact absurd (Finset.mem_univ 0) h

private lemma flipFirstGL_mem_indefOrthogonal (p q : ℕ) [NeZero (p + q)] :
    flipFirstGL p q ∈ IndefOrthogonalGroup p q := by
  rw [mem_indefOrthogonalGroup_iff]
  ext i j
  simp only [flipFirstGL, etaMatrix, Matrix.diagonal_transpose,
    Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
  split_ifs <;> ring

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- A nonzero alternating `n`-form on an `n`-dimensional tangent space does not vanish on the
vectors of a frame. -/
private lemma volumeForm_apply_frame_ne_zero {n : ℕ} {m : M}
    {vol : ContinuousAlternatingMap ℝ (TangentSpace I m) ℝ (Fin n)} (hvol : vol ≠ 0)
    (f : LinearFrame I n M m) : vol (fun i ↦ f (Pi.single i 1)) ≠ 0 := by
  let b : Module.Basis (Fin n) ℝ (TangentSpace I m) := (Pi.basisFun ℝ (Fin n)).map f.toLinearEquiv
  have hb : (fun i ↦ f (Pi.single i 1)) = b := funext fun i ↦ by simp [b]
  rw [hb]
  exact (vol.toAlternatingMap.map_basis_ne_zero_iff b).mpr fun h ↦
    hvol (ContinuousAlternatingMap.toAlternatingMap_injective h)

omit [FiniteDimensional ℝ E] in
/-- Every point of an oriented pseudo-Riemannian manifold of positive dimension `p + q > 0`
admits a positively oriented `(p, q)`-orthonormal frame: if an orthonormal frame is negatively
oriented, reflect its first vector. -/
theorem exists_orientedOrthonormalFrame {p q : ℕ} [NeZero (p + q)]
    (g : PseudoRiemannianMetric I p q M) (ori : ManifoldOrientation I (p + q) M) (m : M) :
    Nonempty (OrientedOrthonormalFrame I g ori m) := by
  obtain ⟨f, hf⟩ := g.exists_orthonormalFrame m
  refine Quotient.inductionOn ori (fun vol ↦ ?_)
  rcases lt_or_gt_of_ne (volumeForm_apply_frame_ne_zero I (vol.property.right m) f) with
    hneg | hpos
  · refine ⟨⟨op (flipFirstGL p q) • f,
      isOrthonormalFrame_op_smul I g hf ⟨flipFirstGL p q, flipFirstGL_mem_indefOrthogonal p q⟩,
      ?_⟩⟩
    rw [ManifoldOrientation.isPositivelyOriented_mk, volumeForm_comp_mulVec, flipFirstGL_det]
    linarith
  · exact ⟨⟨f, hf, (ManifoldOrientation.isPositivelyOriented_mk I vol f).mpr hpos⟩⟩

/-- Expansion of a multilinear form on vectors given by their coordinates `c i k` with respect
to a finite family `w k`. -/
private lemma alternating_apply_sum_smul {n : ℕ} {F κ : Type*} [AddCommGroup F] [Module ℝ F]
    [TopologicalSpace F] [Fintype κ] (φ : ContinuousAlternatingMap ℝ F ℝ (Fin n))
    (c : Fin n → κ → ℝ) (w : κ → F) :
    φ (fun i ↦ ∑ k, c i k • w k) =
      ∑ r : Fin n → κ, (∏ i, c i (r i)) * φ (fun i ↦ w (r i)) := by
  classical
  -- View `φ` as a multilinear map.
  change φ.toContinuousMultilinearMap.toMultilinearMap (fun i ↦ ∑ k, c i k • w k) = _
  rw [MultilinearMap.map_sum]
  exact Finset.sum_congr rfl fun r _ ↦ by
    rw [MultilinearMap.map_smul_univ, smul_eq_mul]
    rfl

/-- A smooth `n`-form evaluated on `n` vector fields which are smooth in the trivialization of
`TM` centred at `a` is continuous at `a`. -/
private lemma continuousAt_smoothForm_eval_smooth_frames {p q : ℕ}
    {V₀ : Set M} {a : M} (hV₀_open : IsOpen V₀) (haV₀ : a ∈ V₀)
    (vol : {vol : TauCeti.RoughForm I M ℝ (p + q) //
      TauCeti.IsSmoothForm I ∞ vol ∧ ∀ m, vol m ≠ 0})
    (e : Fin (p + q) → M → E)
    (he_sm : ∀ i : Fin (p + q), ContMDiffOn I 𝓘(ℝ, E) ∞ (e i) V₀) :
    ContinuousAt
      (fun y ↦ vol.val y (fun i ↦
        (trivializationAt E (TangentSpace I) a).symmL ℝ y (e i y))) a := by
  let t := trivializationAt E (TangentSpace I) a
  let bE := Module.finBasis ℝ E
  -- Expand in a basis of `E`: the coefficients are continuous since the `e i` are, and the form
  -- evaluated on the constant basis vector fields is smooth by definition of a smooth form.
  have hφ_eq : (fun y ↦ vol.val y (fun i ↦ t.symmL ℝ y (e i y))) =
      fun y ↦ ∑ r : Fin (p + q) → Fin (Module.finrank ℝ E),
        (∏ i : Fin (p + q), bE.repr (e i y) (r i)) *
          vol.val y (fun i ↦ t.symmL ℝ y (bE (r i))) := funext fun y ↦ by
    have hexp : (fun i ↦ t.symmL ℝ y (e i y)) =
        fun i ↦ ∑ k, bE.repr (e i y) k • t.symmL ℝ y (bE k) := funext fun i ↦ by
      conv_lhs => rw [← bE.sum_repr (e i y)]
      simp only [map_sum, map_smul]
    rw [hexp]
    exact alternating_apply_sum_smul (vol.val y) _ _
  have hcoord : ∀ (i : Fin (p + q)) (k : Fin (Module.finrank ℝ E)),
      ContinuousAt (fun y ↦ bE.repr (e i y) k) a := fun i k ↦
    (bE.coord k).continuous_of_finiteDimensional.continuousAt.comp
      ((he_sm i a haV₀).contMDiffAt (hV₀_open.mem_nhds haV₀)).continuousAt
  have hbasis : ∀ r : Fin (p + q) → Fin (Module.finrank ℝ E),
      ContinuousAt (fun y ↦ vol.val y (fun i ↦ t.symmL ℝ y (bE (r i)))) a := fun r ↦
    ((TauCeti.isSmoothForm_iff_forall_contMDiffAt_trivializationAt_apply.mp
      vol.property.left) a fun i ↦ bE (r i)).continuousAt
  rw [hφ_eq]
  exact tendsto_finsetSum _ fun r _ ↦
    ContinuousAt.mul (tendsto_finsetProd _ fun i _ ↦ hcoord i (r i)) (hbasis r)

/-- **Local smooth oriented `(p, q)`-orthonormal frames** (Subsection 4.3): on an oriented
manifold of positive dimension, the smooth local orthonormal frame of
`exists_localSmoothOrthonormalFrame` can be chosen positively oriented. -/
theorem exists_localSmoothOrientedOrthonormalFrame {p q : ℕ} [NeZero (p + q)]
    [Fact (Module.finrank ℝ E = p + q)]
    (g : PseudoRiemannianMetric I p q M) (ori : ManifoldOrientation I (p + q) M) (a : M) :
    ∃ (V : Set M) (f : ∀ y, OrientedOrthonormalFrame I g ori y),
      IsOpen V ∧ a ∈ V ∧ V ⊆ (trivializationAt E (TangentSpace I) a).baseSet ∧
      ∀ i : Fin (p + q),
        ContMDiffOn I 𝓘(ℝ, E) ∞
          (fun y ↦
            (trivializationAt E (TangentSpace I) a ⟨y, (f y).val (Pi.single i 1)⟩).snd) V := by
  classical
  let t := trivializationAt E (TangentSpace I) a
  have haU : a ∈ t.baseSet := mem_baseSet_trivializationAt E (TangentSpace I) a
  -- Run Gram-Schmidt starting from a positively oriented orthonormal frame `f₀` at `a`.
  obtain ⟨⟨f₀, hf₀, hf₀_pos⟩⟩ := exists_orientedOrthonormalFrame I g ori a
  obtain ⟨V₀, e, hV₀_open, haV₀, hV₀U, he_sm, he_orth, he_a⟩ :=
    exists_smooth_orthonormal_coordinates I g a hf₀
  -- The volume form `φ` of the resulting frame is continuous and positive at `a`, hence
  -- positive on a neighbourhood `W` of `a`.
  obtain ⟨vol, hvol_eq⟩ := Quotient.exists_rep ori
  let φ : M → ℝ := fun y ↦ vol.val y (fun i ↦ t.symmL ℝ y (e i y))
  have hφ_cont : ContinuousAt φ a :=
    continuousAt_smoothForm_eval_smooth_frames I hV₀_open haV₀ vol e he_sm
  have hφ_a : 0 < φ a := by
    have hval : (fun i ↦ t.symmL ℝ a (e i a)) = fun i ↦ f₀ (Pi.single i 1) := funext fun i ↦ by
      rw [he_a i, t.symmL_apply haU]
      exact t.symm_apply_apply_mk haU (f₀ (Pi.single i 1))
    rw [← hvol_eq, ManifoldOrientation.isPositivelyOriented_mk, ← hval] at hf₀_pos
    exact hf₀_pos
  obtain ⟨W, hW_sub, hW_open, haW⟩ := mem_nhds_iff.mp (hφ_cont.eventually (lt_mem_nhds hφ_a))
  have hVU : V₀ ∩ W ⊆ t.baseSet := Set.inter_subset_left.trans hV₀U
  -- On `V₀ ∩ W` use the Gram-Schmidt frame; elsewhere any oriented orthonormal frame will do.
  let f : ∀ y, OrientedOrthonormalFrame I g ori y := fun y ↦
    if hy : y ∈ V₀ ∩ W then
      ⟨frameOfCoordinates I g a (hVU hy) (fun i ↦ e i y) (he_orth y hy.left),
        isOrthonormalFrame_frameOfCoordinates I g a (hVU hy) _ (he_orth y hy.left), by
          have hfr : (fun i ↦ frameOfCoordinates I g a (hVU hy) (fun i ↦ e i y)
              (he_orth y hy.left) (Pi.single i 1)) = fun i ↦ t.symmL ℝ y (e i y) :=
            funext fun i ↦ by rw [frameOfCoordinates_single, t.symmL_apply (hVU hy)]
          rw [← hvol_eq, ManifoldOrientation.isPositivelyOriented_mk, hfr]
          exact hW_sub hy.right⟩
    else Classical.choice (exists_orientedOrthonormalFrame I g ori y)
  refine ⟨V₀ ∩ W, f, hV₀_open.inter hW_open, ⟨haV₀, haW⟩, hVU,
    fun i ↦ ((he_sm i).mono Set.inter_subset_left).congr fun y hy ↦ ?_⟩
  simp only [f, hy, ↓reduceDIte]
  exact trivializationAt_frameOfCoordinates_single I g a (hVU hy) _ (he_orth y hy.left) i

end LocalFrames

end Papers.arxiv_math_ph_0106007
