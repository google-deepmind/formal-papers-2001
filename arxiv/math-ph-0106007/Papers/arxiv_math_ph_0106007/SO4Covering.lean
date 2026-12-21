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

public import Papers.arxiv_math_ph_0106007.LieGroupTopology

/-!
# The double cover `SU(2) × SU(2) → SO(4)`

The Corollary of Section 8 of `arXiv:math-ph/0106007v2` needs the inclusion
`SO₀(1, 3) → GL⁺(4, ℝ)` to induce an isomorphism of fundamental groups, and Appendix A reduces
this to the statement that `π₁(SO(3)) → π₁(SO(4))` is an isomorphism. This module supplies the
covering space input for that statement: the universal cover of `SO(4)` and its relation to the
universal cover `rhoSU2 : SU(2) → SO(3)`.

Identify `ℝ⁴` with the quaternions, realised as the complex matrices
`q(v) = !![v₀ + i v₃, i v₁ - v₂; i v₁ + v₂, v₀ - i v₃]`, so that `SU(2)` is the group of unit
quaternions. A pair `(a, b) ∈ SU(2) × SU(2)` acts on `ℝ⁴` by `q(v) ↦ a q(v) b⁻¹`, and this action
is by rotations.

## Main declarations

* `rhoSU2Prod`: the homomorphism `SU(2) × SU(2) → SO(4)`, `(a, b) ↦ (q(v) ↦ a q(v) b⁻¹)`.
* `blkSO3ToSO4`: the block inclusion `SO(3) → SO(4)`, `R ↦ diag(1, R)`.
* `rhoSU2Prod_diag`: on the diagonal, `rhoSU2Prod (u, u) = blkSO3ToSO4 (rhoSU2 u)`, so the
  diagonal `SU(2) → SU(2) × SU(2)` covers the block inclusion.
* `rhoSU2Prod_surjective`, `rhoSU2Prod_ker`, `rhoSU2Prod_isCoveringMap`: the homomorphism
  `rhoSU2Prod` is a surjective covering map with kernel `{(1, 1), (-1, -1)}`.
* `rhoMatrix_su2_eq_blkSO3`: the Lorentz transformation of an element `u ∈ SU(2) ⊆ SL(2, ℂ)` is
  the block matrix `diag(1, rhoSU2 u)`.
-/

public section

noncomputable section

open Matrix Topology

namespace Papers.arxiv_math_ph_0106007

/-- Quaternionic 2x2 matrix model `q(v) = !![v₀ + i v₃, i v₁ - v₂; i v₁ + v₂, v₀ - i v₃]` for
`v ∈ ℝ⁴`, satisfying `det(q(v)) = ∑ i, v_i²` and `SU(2) = {q(v) | ‖v‖ = 1}`. -/
private def quatMat (v : Fin 4 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(v 0 : ℂ) + (v 3 : ℂ) * Complex.I, (v 1 : ℂ) * Complex.I - (v 2 : ℂ);
     (v 1 : ℂ) * Complex.I + (v 2 : ℂ), (v 0 : ℂ) - (v 3 : ℂ) * Complex.I]

/-- The inverse of `quatMat` on its image: the coordinates `v ∈ ℝ⁴` read off from the first row of
a matrix `q(v)`. -/
private def quatMatInv (M : Matrix (Fin 2) (Fin 2) ℂ) : Fin 4 → ℝ :=
  ![(M 0 0).re, (M 0 1).im, -(M 0 1).re, (M 0 0).im]

private lemma quatMat_det (v : Fin 4 → ℝ) :
    (quatMat v).det = ((v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 : ℝ) : ℂ) := by
  simp only [quatMat, Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Complex.ofReal_add, Complex.ofReal_pow]
  ring_nf
  simp only [Complex.I_sq]
  ring

/-- The first basis vector of `ℝ⁴` is the quaternion `1`. -/
private lemma quatMat_single_zero : quatMat (Pi.single 0 1) = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [quatMat]

private lemma quatMatInv_quatMat (v : Fin 4 → ℝ) : quatMatInv (quatMat v) = v := by
  ext i
  fin_cases i <;> simp [quatMat, quatMatInv]

private lemma quatMat_quatMatInv {M : Matrix (Fin 2) (Fin 2) ℂ}
    (h11 : M 1 1 = star (M 0 0)) (h10 : M 1 0 = -star (M 0 1)) :
    quatMat (quatMatInv M) = M := by
  ext i j
  fin_cases i <;> fin_cases j
  · apply Complex.ext <;> simp [quatMat, quatMatInv]
  · apply Complex.ext <;> simp [quatMat, quatMatInv]
  · -- Expose entry `(1, 0)` of `quatMat (quatMatInv M)`.
    change quatMat (quatMatInv M) 1 0 = M 1 0
    rw [h10]; apply Complex.ext <;> simp [quatMat, quatMatInv]
  · -- Expose entry `(1, 1)` of `quatMat (quatMatInv M)`.
    change quatMat (quatMatInv M) 1 1 = M 1 1
    rw [h11]; apply Complex.ext <;> simp [quatMat, quatMatInv]

/-- Every element of `SU(2)` has the form `!![a, b; -b̄, ā]`, that is, lies in the image of
`quatMat`. -/
private lemma su2_quat_entries (u : Matrix.specialUnitaryGroup (Fin 2) ℂ) :
    u.val 1 1 = star (u.val 0 0) ∧ u.val 1 0 = -star (u.val 0 1) := by
  have hu : u.valᴴ * u.val = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp (Matrix.mem_specialUnitaryGroup_iff.mp u.property).left
  have hdet : u.val 0 0 * u.val 1 1 - u.val 0 1 * u.val 1 0 = 1 := by
    simpa [Matrix.det_fin_two] using (Matrix.mem_specialUnitaryGroup_iff.mp u.property).right
  have hinv : u.valᴴ = !![u.val 1 1, -u.val 0 1; -u.val 1 0, u.val 0 0] := by
    have hmul : u.val * !![u.val 1 1, -u.val 0 1; -u.val 1 0, u.val 0 0] = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two]
      · linear_combination hdet
      · ring
      · ring
      · linear_combination hdet
    have hleft : u.valᴴ * (u.val * !![u.val 1 1, -u.val 0 1; -u.val 1 0, u.val 0 0]) = u.valᴴ := by
      rw [hmul, Matrix.mul_one]
    rw [← Matrix.mul_assoc, hu, Matrix.one_mul] at hleft
    exact hleft.symm
  constructor
  · have h := congrFun (congrFun hinv 0) 0
    simpa [Matrix.conjTranspose_apply] using h.symm
  · have h := congrFun (congrFun hinv 0) 1
    simp only [Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one] at h
    have h' := congrArg (fun z ↦ star z) h
    simp only [star_star, star_neg] at h'
    exact h'

/-- Matrices of the form `!![a, b; -b̄, ā]` are closed under multiplication. -/
private lemma quat_mul_closed {A B : Matrix (Fin 2) (Fin 2) ℂ}
    (hA : A 1 1 = star (A 0 0) ∧ A 1 0 = -star (A 0 1))
    (hB : B 1 1 = star (B 0 0) ∧ B 1 0 = -star (B 0 1)) :
    (A * B) 1 1 = star ((A * B) 0 0) ∧ (A * B) 1 0 = -star ((A * B) 0 1) := by
  constructor <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, hA.left, hA.right, hB.left, hB.right, star_add,
      star_mul', star_neg, star_star] <;> ring

private lemma su2_conjTranspose_quat (u : Matrix.specialUnitaryGroup (Fin 2) ℂ) :
    u.valᴴ 1 1 = star (u.valᴴ 0 0) ∧ u.valᴴ 1 0 = -star (u.valᴴ 0 1) := by
  obtain ⟨h11, h10⟩ := su2_quat_entries u
  constructor
  · simp [Matrix.conjTranspose_apply, h11]
  · simp [Matrix.conjTranspose_apply, h10]

/-- For `u, v ∈ SU(2)` the matrix `u q(x) v⁻¹` is again of the form `q(y)`. -/
private lemma quatMat_mul_action (u v : Matrix.specialUnitaryGroup (Fin 2) ℂ) (x : Fin 4 → ℝ) :
    quatMat (quatMatInv (u.val * quatMat x * v.valᴴ)) = u.val * quatMat x * v.valᴴ := by
  have hx : (quatMat x) 1 1 = star ((quatMat x) 0 0) ∧
      (quatMat x) 1 0 = -star ((quatMat x) 0 1) := by
    constructor <;> apply Complex.ext <;> simp [quatMat]
  have h1 := quat_mul_closed (su2_quat_entries u) hx
  have h2 := quat_mul_closed h1 (su2_conjTranspose_quat v)
  exact quatMat_quatMatInv h2.left h2.right

/-- Linear action `(u, v) ↦ (x ↦ u · q(x) · vᴴ)` on `ℝ⁴`. -/
private def su2ProdLin (uv : Matrix.specialUnitaryGroup (Fin 2) ℂ ×
    Matrix.specialUnitaryGroup (Fin 2) ℂ) : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) where
  toFun x := quatMatInv (uv.fst.val * quatMat x * uv.snd.valᴴ)
  map_add' x y := by
    have hadd : quatMat (x + y) = quatMat x + quatMat y := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [quatMat, Pi.add_apply] <;> ring
    rw [hadd, Matrix.mul_add, Matrix.add_mul]
    ext k; fin_cases k <;>
      simp [quatMatInv, Matrix.add_apply, Complex.add_re, Complex.add_im, Pi.add_apply]
    ring
  map_smul' c x := by
    have hsmul : quatMat (c • x) = (c : ℂ) • quatMat x := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [quatMat, Pi.smul_apply] <;> ring
    rw [hsmul, Matrix.mul_smul, Matrix.smul_mul]
    ext k; fin_cases k <;> simp [quatMatInv]

/-- The matrix of `su2ProdLin (u, v)` in the standard basis of `ℝ⁴`. -/
private def su2ProdMat (uv : Matrix.specialUnitaryGroup (Fin 2) ℂ ×
    Matrix.specialUnitaryGroup (Fin 2) ℂ) : Matrix (Fin 4) (Fin 4) ℝ :=
  LinearMap.toMatrix' (su2ProdLin uv)

private lemma su2ProdMat_mulVec (uv : Matrix.specialUnitaryGroup (Fin 2) ℂ ×
    Matrix.specialUnitaryGroup (Fin 2) ℂ) (x : Fin 4 → ℝ) :
    (su2ProdMat uv).mulVec x = su2ProdLin uv x := by
  simp [su2ProdMat]

private lemma su2ProdMat_one : su2ProdMat (1, 1) = 1 := by
  ext i j
  -- Unfold entry `(i, j)` of `su2ProdMat (1, 1)`.
  change quatMatInv ((1 : Matrix (Fin 2) (Fin 2) ℂ) * quatMat (Pi.single j 1) *
    (1 : Matrix (Fin 2) (Fin 2) ℂ)ᴴ) i = (1 : Matrix (Fin 4) (Fin 4) ℝ) i j
  simp [quatMatInv_quatMat, Pi.single_apply, Matrix.one_apply]

/-- The action of `(u, v)` preserves the quaternion norm `det q(x) = |x|²`, hence is
orthogonal. -/
private lemma su2ProdMat_orth (uv : Matrix.specialUnitaryGroup (Fin 2) ℂ ×
    Matrix.specialUnitaryGroup (Fin 2) ℂ) :
    (su2ProdMat uv)ᵀ * su2ProdMat uv = 1 := by
  have hnorm : ∀ x : Fin 4 → ℝ,
      ∑ i : Fin 4, (su2ProdLin uv x i) ^ 2 = ∑ i : Fin 4, (x i) ^ 2 := by
    intro x
    have hdet : (quatMat (su2ProdLin uv x)).det = (quatMat x).det := by
      -- Unfold `su2ProdLin` in the determinant identity.
      change (quatMat (quatMatInv (uv.fst.val * quatMat x * uv.snd.valᴴ))).det = (quatMat x).det
      rw [quatMat_mul_action, Matrix.det_mul, Matrix.det_mul,
        (Matrix.mem_specialUnitaryGroup_iff.mp uv.fst.property).right, Matrix.det_conjTranspose,
        (Matrix.mem_specialUnitaryGroup_iff.mp uv.snd.property).right]
      simp
    rw [quatMat_det, quatMat_det] at hdet
    simpa [Fin.sum_univ_four] using Complex.ofReal_injective hdet
  have hdot : ∀ x y : Fin 4 → ℝ,
      dotProduct (su2ProdLin uv x) (su2ProdLin uv y) = dotProduct x y := by
    intro x y
    have hsum := hnorm (x + y)
    rw [map_add] at hsum
    have hx := hnorm x
    have hy := hnorm y
    have hpol : ∀ a b : Fin 4 → ℝ,
        ∑ i : Fin 4, ((a + b) i) ^ 2 =
          (∑ i : Fin 4, (a i) ^ 2) + 2 * dotProduct a b + (∑ i : Fin 4, (b i) ^ 2) := by
      intro a b
      simp only [dotProduct, Fin.sum_univ_four, Pi.add_apply]
      ring
    rw [hpol, hpol] at hsum
    linarith
  ext i j
  have hij := hdot (Pi.single i 1) (Pi.single j 1)
  rw [← su2ProdMat_mulVec, ← su2ProdMat_mulVec] at hij
  simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.mulVec_single, dotProduct,
    Pi.single_apply, Matrix.one_apply, eq_comm] using hij

private lemma continuous_su2ProdMat :
    Continuous (su2ProdMat : Matrix.specialUnitaryGroup (Fin 2) ℂ ×
      Matrix.specialUnitaryGroup (Fin 2) ℂ → Matrix (Fin 4) (Fin 4) ℝ) := by
  have hcoe : Continuous fun A : Matrix.specialUnitaryGroup (Fin 2) ℂ ↦
      (A.val : Matrix (Fin 2) (Fin 2) ℂ) := continuous_induced_dom
  refine continuous_matrix fun i j ↦ ?_
  have hmul_cont : Continuous fun p : Matrix.specialUnitaryGroup (Fin 2) ℂ ×
      Matrix.specialUnitaryGroup (Fin 2) ℂ ↦
      p.fst.val * quatMat (Pi.single j 1) * p.snd.valᴴ :=
    ((hcoe.comp continuous_fst).mul continuous_const).mul
      (Continuous.matrix_conjTranspose (hcoe.comp continuous_snd))
  -- Unfold entry `(i, j)` of `su2ProdMat` via `quatMatInv`.
  change Continuous fun p : Matrix.specialUnitaryGroup (Fin 2) ℂ ×
      Matrix.specialUnitaryGroup (Fin 2) ℂ ↦
    quatMatInv (p.fst.val * quatMat (Pi.single j 1) * p.snd.valᴴ) i
  fin_cases i
  · exact Complex.continuous_re.comp ((continuous_apply_apply 0 0).comp hmul_cont)
  · exact Complex.continuous_im.comp ((continuous_apply_apply 0 1).comp hmul_cont)
  · exact (Complex.continuous_re.comp ((continuous_apply_apply 0 1).comp hmul_cont)).neg
  · exact Complex.continuous_im.comp ((continuous_apply_apply 0 0).comp hmul_cont)

/-- The action of `(u, v)` is a rotation: its determinant is `±1`, depends continuously on
`(u, v)`, and equals `1` at `(1, 1)`, so it is `1` on the connected space `SU(2) × SU(2)`. -/
private lemma su2ProdMat_mem_SO4 (uv : Matrix.specialUnitaryGroup (Fin 2) ℂ ×
    Matrix.specialUnitaryGroup (Fin 2) ℂ) :
    su2ProdMat uv ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ := by
  have hdet_cont : Continuous fun p : Matrix.specialUnitaryGroup (Fin 2) ℂ ×
      Matrix.specialUnitaryGroup (Fin 2) ℂ ↦ (su2ProdMat p).det :=
    Continuous.matrix_det continuous_su2ProdMat
  have hval : ∀ p, (su2ProdMat p).det = 1 ∨ (su2ProdMat p).det = -1 := fun p ↦ by
    have h := congrArg Matrix.det (su2ProdMat_orth p)
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h
    exact sq_eq_one_iff.mp (by linarith [sq (su2ProdMat p).det])
  -- The locus `det = 1` is closed, and so is its complement `det = -1`.
  have hcompl : {p | (su2ProdMat p).det = 1}ᶜ = {p | (su2ProdMat p).det = -1} := by
    ext p
    rcases hval p with h | h <;> simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, h] <;> norm_num
  have hclopen : IsClopen {p | (su2ProdMat p).det = 1} :=
    ⟨isClosed_eq hdet_cont continuous_const,
      isClosed_compl_iff.mp (hcompl ▸ isClosed_eq hdet_cont continuous_const)⟩
  have hdet : (su2ProdMat uv).det = 1 :=
    (hclopen.eq_univ ⟨(1, 1), by simp [su2ProdMat_one]⟩).ge (Set.mem_univ uv)
  rw [Matrix.mem_specialOrthogonalGroup_iff]
  exact ⟨Matrix.mem_unitaryGroup_iff'.mpr
    (by simpa [Matrix.star_eq_conjTranspose] using su2ProdMat_orth uv), hdet⟩

/-- The homomorphism `SU(2) × SU(2) →ₜ* SO(4)` sending `(a, b)` to the rotation
`q(v) ↦ a q(v) b⁻¹` of the quaternions `ℝ⁴`. It is a two-to-one covering map
(`rhoSU2Prod_isCoveringMap`, `rhoSU2Prod_ker`). -/
def rhoSU2Prod :
    Matrix.specialUnitaryGroup (Fin 2) ℂ × Matrix.specialUnitaryGroup (Fin 2) ℂ →ₜ*
      Matrix.specialOrthogonalGroup (Fin 4) ℝ where
  toFun uv := ⟨su2ProdMat uv, su2ProdMat_mem_SO4 uv⟩
  map_one' := Subtype.ext su2ProdMat_one
  map_mul' a b := by
    apply Subtype.ext
    apply Matrix.ext_of_mulVec_single
    intro j
    -- Unfold matrix action on basis vector `Pi.single j 1`.
    change su2ProdMat (a * b) *ᵥ Pi.single j 1 =
      (su2ProdMat a * su2ProdMat b) *ᵥ Pi.single j 1
    rw [← Matrix.mulVec_mulVec, su2ProdMat_mulVec, su2ProdMat_mulVec, su2ProdMat_mulVec]
    ext k
    -- Unfold `su2ProdLin` via `quatMatInv`.
    change quatMatInv ((a.fst.val * b.fst.val) * quatMat (Pi.single j 1) *
        (a.snd.val * b.snd.val)ᴴ) k =
      quatMatInv (a.fst.val * quatMat (quatMatInv (b.fst.val * quatMat (Pi.single j 1) *
        b.snd.valᴴ)) * a.snd.valᴴ) k
    rw [quatMat_mul_action, Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  continuous_toFun := Continuous.subtype_mk continuous_su2ProdMat _

/-- The block matrix `diag(1, R)` of a rotation `R ∈ SO(3)` is a rotation of `ℝ⁴`. -/
private lemma blkSO3_mem_specialOrthogonalGroup (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    blkSO3 R.val ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ := by
  rw [Matrix.mem_specialOrthogonalGroup_iff]
  have h0 : ∀ j : Fin 4, blkSO3 R.val 0 j = if j = 0 then 1 else 0 := fun j ↦ by
    fin_cases j <;> simp [blkSO3]
  have hc0 : ∀ i : Fin 4, blkSO3 R.val i 0 = if i = 0 then 1 else 0 := fun i ↦ by
    fin_cases i <;> simp [blkSO3]
  have hss : ∀ i j : Fin 3, blkSO3 R.val i.succ j.succ = R.val i j := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> rfl
  refine ⟨Matrix.mem_unitaryGroup_iff'.mpr ?_, ?_⟩
  · have hR : R.valᵀ * R.val = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using
        Matrix.mem_unitaryGroup_iff'.mp (Matrix.mem_specialOrthogonalGroup_iff.mp R.property).left
    ext i j
    simp only [Matrix.star_eq_conjTranspose, Matrix.mul_apply, Matrix.conjTranspose_apply,
      star_trivial, Fin.sum_univ_succ (n := 3), h0, Matrix.one_apply]
    refine Fin.cases ?_ (fun i ↦ ?_) i
    · refine Fin.cases ?_ (fun j ↦ ?_) j
      · simp [hc0]
      · simp [hc0, (Fin.succ_ne_zero j).symm, Fin.succ_ne_zero]
    · refine Fin.cases ?_ (fun j ↦ ?_) j
      · simp [hc0, Fin.succ_ne_zero]
      · simp only [Fin.succ_ne_zero, ↓reduceIte, mul_zero, zero_add, hss, Fin.succ_inj]
        have hij := congrFun (congrFun hR i) j
        simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using hij
  · have hdetR : R.val.det = 1 := (Matrix.mem_specialOrthogonalGroup_iff.mp R.property).right
    have hsub : (blkSO3 R.val).submatrix Fin.succ (Fin.succAbove 0) = R.val := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [blkSO3]
    rw [Matrix.det_succ_row_zero]
    simp only [Fin.sum_univ_four, h0, Fin.isValue, Fin.val_zero, pow_zero, one_mul, hsub, hdetR]
    norm_num

/-- The block inclusion `SO(3) →ₜ* SO(4)`, `R ↦ diag(1, R)`, as a continuous group
homomorphism. -/
def blkSO3ToSO4 :
    Matrix.specialOrthogonalGroup (Fin 3) ℝ →ₜ* Matrix.specialOrthogonalGroup (Fin 4) ℝ where
  toFun R := ⟨blkSO3 R.val, blkSO3_mem_specialOrthogonalGroup R⟩
  map_one' := by
    apply Subtype.ext; ext i j
    fin_cases i <;> fin_cases j <;> simp [blkSO3]
  map_mul' A B := by
    apply Subtype.ext; ext i j
    fin_cases i <;> fin_cases j <;>
      simp [blkSO3, Matrix.mul_apply, Fin.sum_univ_three] <;> ring
  continuous_toFun := by
    have hcoe : Continuous fun A : Matrix.specialOrthogonalGroup (Fin 3) ℝ ↦
        (A.val : Matrix (Fin 3) (Fin 3) ℝ) := continuous_induced_dom
    refine Continuous.subtype_mk (continuous_matrix fun i j ↦ ?_) _
    fin_cases i <;> fin_cases j <;>
      first
      | exact continuous_const
      | ( -- Expose matrix entry projection on `SO(3)`.
          change Continuous fun A : Matrix.specialOrthogonalGroup (Fin 3) ℝ ↦ A.val _ _;
          exact (continuous_apply_apply _ _).comp hcoe)

/-- The underlying matrix of `blkSO3ToSO4 R` is `diag(1, R)`. -/
@[simp]
theorem blkSO3ToSO4_val (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    (blkSO3ToSO4 R).val = blkSO3 R.val := by
  rfl

/-- For `u ∈ SU(2) ⊆ SL(2, ℂ)` the Lorentz transformation `rhoMatrix u` fixes the time axis and
is the block matrix `diag(1, rhoSU2 u)`. Hence the inclusion `SU(2) → SL(2, ℂ)` covers the block
inclusion `SO(3) → SO₀(1, 3)`. -/
lemma rhoMatrix_su2_eq_blkSO3 (u : Matrix.specialUnitaryGroup (Fin 2) ℂ) :
    rhoMatrix (su2ToSL2 u) = blkSO3 (rhoSU2 u).val := by
  have hunit : u.val * u.valᴴ = 1 :=
    Matrix.mem_unitaryGroup_iff.mp (Matrix.mem_specialUnitaryGroup_iff.mp u.property).left
  have hcol : ∀ k : Fin 4, rhoMatrix (su2ToSL2 u) k 0 = if k = 0 then 1 else 0 := by
    intro k
    have hact0 : (rhoMatrix (su2ToSL2 u)).mulVec (Pi.single 0 1) = Pi.single 0 1 := by
      rw [rhoMatrix_mulVec]
      apply iota.injective; ext p q
      have h1 : (iota (rhoLin (su2ToSL2 u) (Pi.single 0 1))).val =
          u.val * (iota (Pi.single 0 1)).val * u.valᴴ :=
        congrArg Subtype.val
          (iota.apply_symm_apply (sl2ActionHerm2 (su2ToSL2 u) (iota (Pi.single 0 1))))
      have hi0 : (iota (Pi.single 0 1)).val =
          (Real.sqrt 2 : ℂ)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
        ext p' q'; fin_cases p' <;> fin_cases q' <;> simp [iota, iotaFun]
      rw [h1, hi0, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hunit]
    simpa [Matrix.mulVec_single, Pi.single_apply] using congrFun hact0 k
  have hrow : ∀ k : Fin 4, rhoMatrix (su2ToSL2 u) 0 k = if k = 0 then 1 else 0 := by
    intro k
    by_cases hk : k = 0
    · subst hk; exact hcol 0
    · have h0k := congrFun (congrFun (rhoMatrix_mem_eta (su2ToSL2 u)) 0) k
      simp only [Matrix.mul_apply, Matrix.transpose_apply, etaMatrix, Matrix.diagonal_apply,
        Fin.sum_univ_succ, Fin.sum_univ_zero, etaDiag, hcol] at h0k
      fin_cases k
      · exact (hk rfl).elim
      · norm_num at h0k; simpa using h0k
      · norm_num at h0k; simpa using h0k
      · norm_num at h0k; simpa using h0k
  ext r s
  fin_cases r <;> fin_cases s <;>
    simp [blkSO3, rhoSU2_apply, hcol, hrow]

/-- On the diagonal, `rhoSU2Prod (u, u) = blkSO3ToSO4 (rhoSU2 u)`: conjugation of quaternions by
a unit quaternion `u` fixes the real axis and rotates the imaginary quaternions by `rhoSU2 u`.
Hence the diagonal `SU(2) → SU(2) × SU(2)` covers the block inclusion `SO(3) → SO(4)`. -/
lemma rhoSU2Prod_diag (u : Matrix.specialUnitaryGroup (Fin 2) ℂ) :
    rhoSU2Prod (u, u) = blkSO3ToSO4 (rhoSU2 u) := by
  apply Subtype.ext
  apply Matrix.ext_of_mulVec_single
  intro j
  have hmat : (rhoSU2Prod (u, u)).val = su2ProdMat (u, u) := rfl
  rw [hmat, su2ProdMat_mulVec]
  have hrel : ∀ x : Fin 4 → ℝ,
      quatMat x = (x 0 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
        (Complex.I * (Real.sqrt 2 : ℂ)) • iotaFun ![0, x 1, x 2, x 3] := by
    intro x
    have hsq : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ)⁻¹ = 1 :=
      mul_inv_cancel₀ (by exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne')
    simp only [iotaFun, smul_smul]
    rw [mul_assoc, hsq, mul_one]
    ext r s
    fin_cases r <;> fin_cases s <;>
      simp [quatMat]
    · ring
    · linear_combination -(x 2 : ℂ) * Complex.I_sq
    · linear_combination (x 2 : ℂ) * Complex.I_sq
    · ring
  have hunit : u.val * u.valᴴ = 1 :=
    Matrix.mem_unitaryGroup_iff.mp (Matrix.mem_specialUnitaryGroup_iff.mp u.property).left
  have hact : ∀ x : Fin 4 → ℝ,
      u.val * quatMat x * u.valᴴ = quatMat ((blkSO3 (rhoSU2 u).val).mulVec x) := by
    intro x
    have h0 : ((blkSO3 (rhoSU2 u).val).mulVec x) 0 = x 0 := by
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, blkSO3]
    have htail : ![0, ((blkSO3 (rhoSU2 u).val).mulVec x) 1,
        ((blkSO3 (rhoSU2 u).val).mulVec x) 2, ((blkSO3 (rhoSU2 u).val).mulVec x) 3] =
        (rhoMatrix (su2ToSL2 u)).mulVec ![0, x 1, x 2, x 3] := by
      rw [rhoMatrix_su2_eq_blkSO3]
      ext k
      fin_cases k <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, blkSO3]
    rw [hrel x, hrel ((blkSO3 (rhoSU2 u).val).mulVec x), h0, htail,
      Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hunit,
      Matrix.mul_smul, Matrix.smul_mul]
    congr 2
    rw [rhoMatrix_mulVec]
    have h := congrArg Subtype.val (iota.apply_symm_apply
      (sl2ActionHerm2 (su2ToSL2 u) (iota ![0, x 1, x 2, x 3])))
    exact h.symm
  -- Unfold `su2ProdLin (u, u)` via `quatMatInv`.
  change quatMatInv (u.val * quatMat (Pi.single j 1) * u.valᴴ) =
    (blkSO3 (rhoSU2 u).val).mulVec (Pi.single j 1)
  rw [hact, quatMatInv_quatMat]

/-- A unit vector `v ∈ ℝ⁴` gives an element `q(v)` of `SU(2)`. -/
private lemma quatMat_mem_specialUnitaryGroup {v : Fin 4 → ℝ}
    (hv : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 = 1) :
    quatMat v ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  have h1 : ((v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 : ℝ) : ℂ) = 1 := by
    rw [hv]; norm_num
  push_cast at h1
  rw [Matrix.mem_specialUnitaryGroup_iff]
  refine ⟨Matrix.mem_unitaryGroup_iff.mpr ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [quatMat, Matrix.mul_apply, Fin.sum_univ_two]
    · linear_combination h1 - ((v 1 : ℂ) ^ 2 + (v 3 : ℂ) ^ 2) * Complex.I_sq
    · ring
    · ring
    · linear_combination h1 - ((v 1 : ℂ) ^ 2 + (v 3 : ℂ) ^ 2) * Complex.I_sq
  · rw [quatMat_det, hv]; norm_num

/-- Left multiplication by a unit quaternion `u` moves the first basis vector of `ℝ⁴` to `u`. -/
private lemma su2ProdMat_mulVec_single_zero (u : Matrix.specialUnitaryGroup (Fin 2) ℂ) :
    (su2ProdMat (u, 1)).mulVec (Pi.single 0 1) = quatMatInv u.val := by
  rw [su2ProdMat_mulVec]
  -- Unfold `su2ProdLin (u, 1)` on the first basis vector.
  change quatMatInv (u.val * quatMat (Pi.single 0 1) * (1 : Matrix (Fin 2) (Fin 2) ℂ)ᴴ) = _
  rw [quatMat_single_zero, Matrix.mul_one, Matrix.conjTranspose_one, Matrix.mul_one]

/-- A rotation of `ℝ⁴` fixing the first basis vector is a block matrix `diag(1, B)` with
`B ∈ SO(3)`. -/
private lemma exists_blkSO3ToSO4_eq (A : Matrix.specialOrthogonalGroup (Fin 4) ℝ)
    (hA : A.val.mulVec (Pi.single 0 1) = Pi.single 0 1) :
    ∃ B : Matrix.specialOrthogonalGroup (Fin 3) ℝ, A = blkSO3ToSO4 B := by
  have horth : A.valᵀ * A.val = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using
      Matrix.mem_unitaryGroup_iff'.mp (Matrix.mem_specialOrthogonalGroup_iff.mp A.property).left
  -- The first column of `A` is `e₀`, and by orthogonality so is the first row.
  have hcol : ∀ k : Fin 4, A.val k 0 = if k = 0 then 1 else 0 := fun k ↦ by
    simpa [Matrix.mulVec_single, Pi.single_apply] using congrFun hA k
  have hrow : ∀ j : Fin 4, A.val 0 j = if j = 0 then 1 else 0 := by
    intro j
    have h0j := congrFun (congrFun horth 0) j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_succ, hcol, ↓reduceIte,
      Fin.succ_ne_zero, zero_mul, Finset.sum_const_zero, add_zero, one_mul, Matrix.one_apply,
      eq_comm] at h0j
    exact h0j.symm
  -- The remaining `3 × 3` block is a rotation.
  refine ⟨⟨Matrix.of fun i j ↦ A.val i.succ j.succ, ?_⟩, ?_⟩
  · rw [Matrix.mem_specialOrthogonalGroup_iff]
    refine ⟨Matrix.mem_unitaryGroup_iff'.mpr ?_, ?_⟩
    · ext i j
      have hij := congrFun (congrFun horth i.succ) j.succ
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_succ (n := 3), hrow,
        Fin.succ_ne_zero, ↓reduceIte, mul_zero, zero_add, Matrix.one_apply, Fin.succ_inj] at hij
      simpa [Matrix.star_eq_conjTranspose, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Matrix.of_apply, Matrix.one_apply] using hij
    · have hdetA : A.val.det = 1 := (Matrix.mem_specialOrthogonalGroup_iff.mp A.property).right
      rw [Matrix.det_succ_row_zero] at hdetA
      simp only [Fin.sum_univ_four, hrow, Fin.isValue, ↓reduceIte, Fin.val_zero, pow_zero,
        one_mul] at hdetA
      norm_num at hdetA
      convert hdetA using 2
      ext i j; fin_cases i <;> fin_cases j <;> rfl
  · apply Subtype.ext
    rw [blkSO3ToSO4_val]
    ext i j
    fin_cases i <;> fin_cases j <;> first | rfl | simp [blkSO3, hrow, hcol]

/-- The homomorphism `SU(2) × SU(2) → SO(4)` is surjective.

Given `A ∈ SO(4)`, the vector `v = A e₀` is a unit quaternion, and `rhoSU2Prod (v, 1)⁻¹ * A` fixes
`e₀`. It is therefore `diag(1, B)` for some `B ∈ SO(3)`, and `B = rhoSU2 u` for some
`u ∈ SU(2)` because `rhoSU2` is surjective. Then `A = rhoSU2Prod (v u, u)`. -/
lemma rhoSU2Prod_surjective : Function.Surjective rhoSU2Prod := by
  intro A
  let v : Fin 4 → ℝ := A.val.mulVec (Pi.single 0 1)
  have hv_norm : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 = 1 := by
    have hA : A.valᵀ * A.val = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using
        Matrix.mem_unitaryGroup_iff'.mp (Matrix.mem_specialOrthogonalGroup_iff.mp A.property).left
    have h00 := congrFun (congrFun hA 0) 0
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, ↓reduceIte,
      Fin.sum_univ_four] at h00
    have hv_eq : ∀ i, v i = A.val i 0 := fun i ↦ by simp [v, Matrix.mulVec_single]
    simp only [hv_eq]
    nlinarith
  let u₁ : Matrix.specialUnitaryGroup (Fin 2) ℂ :=
    ⟨quatMat v, quatMat_mem_specialUnitaryGroup hv_norm⟩
  have hu₁ : (rhoSU2Prod (u₁, 1)).val.mulVec (Pi.single 0 1) = v :=
    (su2ProdMat_mulVec_single_zero u₁).trans (quatMatInv_quatMat v)
  have hfix : ((rhoSU2Prod (u₁, 1))⁻¹ * A).val.mulVec (Pi.single 0 1) = Pi.single 0 1 := by
    have h1 : ((rhoSU2Prod (u₁, 1))⁻¹ * A).val = (rhoSU2Prod (u₁, 1))⁻¹.val * A.val := rfl
    rw [h1, ← Matrix.mulVec_mulVec]
    -- Replace `A.val *ᵥ e₀` by `v`.
    change (rhoSU2Prod (u₁, 1))⁻¹.val.mulVec v = Pi.single 0 1
    rw [← hu₁, Matrix.mulVec_mulVec]
    have hinv : (rhoSU2Prod (u₁, 1))⁻¹.val * (rhoSU2Prod (u₁, 1)).val = 1 :=
      congrArg Subtype.val (inv_mul_cancel (rhoSU2Prod (u₁, 1)))
    rw [hinv, Matrix.one_mulVec]
  obtain ⟨B, hB⟩ := exists_blkSO3ToSO4_eq _ hfix
  obtain ⟨u₂, hu₂⟩ := rhoSU2_surjective B
  refine ⟨(u₁ * u₂, u₂), ?_⟩
  have hmul : (u₁ * u₂, u₂) = (u₁, 1) * (u₂, u₂) := by ext <;> simp
  rw [hmul, map_mul, rhoSU2Prod_diag, hu₂, ← hB, mul_inv_cancel_left]

/-- The kernel of `SU(2) × SU(2) → SO(4)` is `{(1, 1), (-1, -1)}`: an element of the kernel fixes
the quaternion `1`, so it lies on the diagonal, where the kernel is that of `rhoSU2`. -/
lemma rhoSU2Prod_ker (uv : Matrix.specialUnitaryGroup (Fin 2) ℂ ×
    Matrix.specialUnitaryGroup (Fin 2) ℂ) :
    rhoSU2Prod uv = 1 ↔ uv = (1, 1) ∨ uv = (negOneSU2, negOneSU2) := by
  constructor
  · intro h
    have hcol0 : su2ProdLin uv (Pi.single 0 1) = Pi.single 0 1 := by
      rw [← su2ProdMat_mulVec]
      have h1 : su2ProdMat uv = 1 := congrArg Subtype.val h
      rw [h1, Matrix.one_mulVec]
    have huv : uv.fst = uv.snd := by
      apply Subtype.ext
      have hq : quatMat (su2ProdLin uv (Pi.single 0 1)) = quatMat (Pi.single 0 1) :=
        congrArg quatMat hcol0
      -- Unfold `su2ProdLin uv` on the first basis vector.
      change quatMat (quatMatInv (uv.fst.val * quatMat (Pi.single 0 1) * uv.snd.valᴴ)) = _ at hq
      rw [quatMat_mul_action, quatMat_single_zero, Matrix.mul_one] at hq
      have hu2 : uv.snd.valᴴ * uv.snd.val = 1 :=
        Matrix.mem_unitaryGroup_iff'.mp (Matrix.mem_specialUnitaryGroup_iff.mp uv.snd.property).left
      calc
        uv.fst.val = uv.fst.val * (uv.snd.valᴴ * uv.snd.val) := by rw [hu2, Matrix.mul_one]
        _ = (uv.fst.val * uv.snd.valᴴ) * uv.snd.val := by rw [Matrix.mul_assoc]
        _ = 1 * uv.snd.val := by rw [hq]
        _ = uv.snd.val := Matrix.one_mul _
    rcases uv with ⟨u, v⟩
    dsimp only at huv
    subst huv
    rw [rhoSU2Prod_diag] at h
    have hsu : rhoSU2 u = 1 := by
      apply Subtype.ext; ext i j
      have hij := congrFun (congrFun (congrArg Subtype.val h) i.succ) j.succ
      fin_cases i <;> fin_cases j <;> simpa [blkSO3ToSO4, blkSO3] using hij
    rcases (rhoSU2_ker u).mp hsu with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact map_one rhoSU2Prod
    · rw [rhoSU2Prod_diag, (rhoSU2_ker negOneSU2).mpr (Or.inr rfl), map_one]

/-- The homomorphism `SU(2) × SU(2) → SO(4)` is a covering map: it is a surjective closed map,
hence a quotient map, with finite kernel. Since `SU(2) × SU(2)` is simply connected, this is the
universal cover of `SO(4)`. -/
lemma rhoSU2Prod_isCoveringMap : IsCoveringMap rhoSU2Prod := by
  have : CompactSpace (Matrix.specialUnitaryGroup (Fin 2) ℂ) :=
    su2HomeomorphSphere.symm.compactSpace
  have hclosed : IsClosedMap rhoSU2Prod := rhoSU2Prod.continuous.isClosedMap
  have hquot : IsQuotientMap rhoSU2Prod :=
    hclosed.isQuotientMap rhoSU2Prod.continuous rhoSU2Prod_surjective
  have hfin : (rhoSU2Prod.toMonoidHom.ker : Set (Matrix.specialUnitaryGroup (Fin 2) ℂ ×
      Matrix.specialUnitaryGroup (Fin 2) ℂ)).Finite := by
    have hsub : (rhoSU2Prod.toMonoidHom.ker : Set (Matrix.specialUnitaryGroup (Fin 2) ℂ ×
        Matrix.specialUnitaryGroup (Fin 2) ℂ)) = {(1, 1), (negOneSU2, negOneSU2)} := by
      ext uv
      simp [MonoidHom.mem_ker, rhoSU2Prod_ker]
    rw [hsub]
    exact Set.toFinite _
  have hdisc : DiscreteTopology rhoSU2Prod.toMonoidHom.ker := by
    have : Finite rhoSU2Prod.toMonoidHom.ker := hfin.to_subtype
    infer_instance
  exact (IsQuotientMap.isQuotientCoveringMap_of_isDiscrete_ker_monoidHom
    (f := rhoSU2Prod.toMonoidHom) hquot (isDiscrete_iff_discreteTopology.mpr hdisc)).isCoveringMap

end Papers.arxiv_math_ph_0106007
