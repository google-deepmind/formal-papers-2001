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

public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import PaperLib.LinearAlgebra.CliffordAlgebra.DiracGamma

/-!
# The groups `O(p, q)`, `SO(p, q)` and `SO₀(1, 3)`

This module formalizes Section 3 of `arXiv:math-ph/0106007v2`, "The special orthogonal groups".

* Subsection 3.1: the indefinite inner product `η` of signature `(p, q)` on `ℝ^{p+q}` of
  Equation (3.1) (`etaForm`, with matrix `etaMatrix`), and the group `O(p, q) ≤ GL(p + q, ℝ)`
  of matrices preserving it, Equation (3.2) (`IndefOrthogonalGroup`).
* Subsection 3.3: the subgroup `SO(p, q)` of determinant one (`IndefSpecialOrthogonalGroup`),
  and the group `SO₀(1, 3)` singled out by the thesis (`LorentzSO0`).

The thesis defines `SO₀(p, q)` as the identity component of `SO(p, q)`. For signature `(1, 3)`
we use the equivalent explicit description as the proper orthochronous Lorentz group: the
matrices `Λ ∈ SO(1, 3)` with `Λ₀₀ > 0`. That this group is connected follows from
Proposition 11.1, which exhibits it as a continuous image of `SL(2, ℂ)`.

The three groups are not exposed: use `mem_indefOrthogonalGroup_iff`,
`mem_indefSpecialOrthogonalGroup_iff` and `mem_lorentzSO0_iff` to unfold membership.
-/

public section

noncomputable section

open Matrix

namespace Papers.arxiv_math_ph_0106007

/-! ### The indefinite inner product (Subsection 3.1) -/

/-- Diagonal entries of the inner product `η` of signature `(p, q)`: `+1` for the first `p`
indices and `-1` for the remaining `q`. -/
@[expose] def etaDiag (p q : ℕ) (i : Fin (p + q)) : ℝ :=
  if i.val < p then 1 else -1

theorem etaDiag_mul_self (p q : ℕ) (i : Fin (p + q)) : etaDiag p q i * etaDiag p q i = 1 := by
  dsimp only [etaDiag]; split_ifs <;> norm_num

/-- The diagonal matrix `η_{ab}` of signature `(p, q)`. -/
@[expose] def etaMatrix (p q : ℕ) : Matrix (Fin (p + q)) (Fin (p + q)) ℝ :=
  Matrix.diagonal (etaDiag p q)

/-- The indefinite inner product `η_{ab} xᵃ yᵇ = ∑_{i ≤ p} xⁱ yⁱ - ∑_{j > p} xʲ yʲ` of
Equation (3.1). -/
@[expose] def etaForm (p q : ℕ) (x y : Fin (p + q) → ℝ) : ℝ :=
  ∑ i : Fin (p + q), etaDiag p q i * x i * y i

/-- `η` is its own inverse: `η^{ac} η_{cb} = δ^a_b`. -/
theorem etaMatrix_sq (p q : ℕ) : etaMatrix p q * etaMatrix p q = 1 := by
  simp only [etaMatrix, Matrix.diagonal_mul_diagonal, etaDiag_mul_self, Matrix.diagonal_one]

theorem etaForm_eq_dotProduct (p q : ℕ) (x y : Fin (p + q) → ℝ) :
    etaForm p q x y = dotProduct x ((etaMatrix p q).mulVec y) := by
  simp only [etaForm, etaMatrix, dotProduct, Matrix.mulVec_diagonal]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- The matrices preserving `η` are closed under multiplication. -/
private lemma eta_preserved_mul {p q : ℕ} {A B : Matrix (Fin (p + q)) (Fin (p + q)) ℝ}
    (hA : Aᵀ * etaMatrix p q * A = etaMatrix p q) (hB : Bᵀ * etaMatrix p q * B = etaMatrix p q) :
    (A * B)ᵀ * etaMatrix p q * (A * B) = etaMatrix p q :=
  calc
    (A * B)ᵀ * etaMatrix p q * (A * B)
      = Bᵀ * (Aᵀ * etaMatrix p q * A) * B := by
        rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
    _ = etaMatrix p q := by rw [hA, hB]

/-- If `A` preserves `η` then so does any right inverse of `A`. -/
private lemma eta_preserved_of_mul_eq_one {p q : ℕ}
    {A B : Matrix (Fin (p + q)) (Fin (p + q)) ℝ}
    (hA : Aᵀ * etaMatrix p q * A = etaMatrix p q) (hAB : A * B = 1) :
    Bᵀ * etaMatrix p q * B = etaMatrix p q := by
  have hT : Bᵀ * Aᵀ = 1 := by rw [← Matrix.transpose_mul, hAB, Matrix.transpose_one]
  calc
    Bᵀ * etaMatrix p q * B = Bᵀ * (Aᵀ * etaMatrix p q * A) * B := by rw [hA]
    _ = (Bᵀ * Aᵀ) * etaMatrix p q * (A * B) := by simp only [Matrix.mul_assoc]
    _ = etaMatrix p q := by rw [hT, hAB, Matrix.one_mul, Matrix.mul_one]

/-- If `A` preserves `η` then `η Aᵀ η` is a left inverse of `A`. -/
private lemma eta_transpose_eta_mul {p q : ℕ} {A : Matrix (Fin (p + q)) (Fin (p + q)) ℝ}
    (hA : Aᵀ * etaMatrix p q * A = etaMatrix p q) :
    etaMatrix p q * Aᵀ * etaMatrix p q * A = 1 := by
  rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc Aᵀ, hA, etaMatrix_sq]

/-- If `A` preserves `η` then any right inverse of `A` equals `η Aᵀ η`. -/
private lemma eq_eta_transpose_eta_of_mul_eq_one {p q : ℕ}
    {A B : Matrix (Fin (p + q)) (Fin (p + q)) ℝ}
    (hA : Aᵀ * etaMatrix p q * A = etaMatrix p q) (hAB : A * B = 1) :
    B = etaMatrix p q * Aᵀ * etaMatrix p q := by
  rw [← Matrix.one_mul B, ← eta_transpose_eta_mul hA, Matrix.mul_assoc _ A B, hAB,
    Matrix.mul_one]

/-- If `A` preserves `η` then so does `Aᵀ`. -/
private lemma eta_preserved_transpose {p q : ℕ} {A : Matrix (Fin (p + q)) (Fin (p + q)) ℝ}
    (hA : Aᵀ * etaMatrix p q * A = etaMatrix p q) :
    A * etaMatrix p q * Aᵀ = etaMatrix p q := by
  have hright : A * (etaMatrix p q * Aᵀ * etaMatrix p q) = 1 :=
    mul_eq_one_comm.mp (eta_transpose_eta_mul hA)
  calc
    A * etaMatrix p q * Aᵀ
      = A * (etaMatrix p q * Aᵀ * etaMatrix p q) * etaMatrix p q := by
        simp only [Matrix.mul_assoc, etaMatrix_sq, Matrix.mul_one]
    _ = etaMatrix p q := by rw [hright, Matrix.one_mul]

/-! ### The groups `O(p, q)` and `SO(p, q)` (Subsections 3.1 and 3.3) -/

/-- The orthogonal group `O(p, q) ≤ GL(p + q, ℝ)`: the matrices `k` preserving `η`, that is,
satisfying Equation (3.2), `η_{ab} = kᶜ_a kᵈ_b η_{cd}`. -/
def IndefOrthogonalGroup (p q : ℕ) : Subgroup (Matrix.GeneralLinearGroup (Fin (p + q)) ℝ) where
  carrier := {g | g.valᵀ * etaMatrix p q * g.val = etaMatrix p q}
  one_mem' := by simp
  mul_mem' ha hb := eta_preserved_mul ha hb
  inv_mem' {a} ha := eta_preserved_of_mul_eq_one ha a.val_inv

@[simp]
theorem mem_indefOrthogonalGroup_iff {p q : ℕ}
    {g : Matrix.GeneralLinearGroup (Fin (p + q)) ℝ} :
    g ∈ IndefOrthogonalGroup p q ↔ g.valᵀ * etaMatrix p q * g.val = etaMatrix p q :=
  Iff.rfl

/-- The special orthogonal group `SO(p, q)`: the elements of `O(p, q)` of determinant one,
as a subgroup of `SL(p + q, ℝ)`. -/
def IndefSpecialOrthogonalGroup (p q : ℕ) :
    Subgroup (Matrix.SpecialLinearGroup (Fin (p + q)) ℝ) :=
  (IndefOrthogonalGroup p q).comap Matrix.SpecialLinearGroup.toGL

theorem mem_indefSpecialOrthogonalGroup_iff {p q : ℕ}
    {g : Matrix.SpecialLinearGroup (Fin (p + q)) ℝ} :
    g ∈ IndefSpecialOrthogonalGroup p q ↔
      g.valᵀ * etaMatrix p q * g.val = etaMatrix p q :=
  Iff.rfl

/-! ### The Minkowski form on `ℝ⁴` -/

/-- The Minkowski quadratic form `t² - x² - y² - z²` on `ℝ⁴`, the quadratic form of `η` in
signature `(1, 3)`. This is PaperLib's `Dirac.minkowskiSqReal`. -/
abbrev minkowskiSq : (Fin 4 → ℝ) → ℝ := Dirac.minkowskiSqReal

theorem minkowskiSq_eq (v : Fin 4 → ℝ) :
    minkowskiSq v = v 0 ^ 2 - v 1 ^ 2 - v 2 ^ 2 - v 3 ^ 2 := by
  simp only [minkowskiSq, Dirac.minkowskiSqReal_def, Dirac.minkowskiInnerReal_def]
  ring

theorem etaForm_one_three_eq_dirac (x y : Fin 4 → ℝ) :
    etaForm 1 3 x y = Dirac.minkowskiInnerReal x y := by
  simp only [etaForm, Dirac.minkowskiInnerReal_def, Fin.sum_univ_succ,
    Fin.sum_univ_zero, etaDiag]
  norm_num
  ring

theorem etaForm_one_three_self (v : Fin 4 → ℝ) :
    etaForm 1 3 v v = minkowskiSq v := by
  rw [etaForm_one_three_eq_dirac, minkowskiSq, Dirac.minkowskiSqReal_def]

/-- `η(Au, Av) = uᵀ (Aᵀ η A) v`. -/
private lemma etaForm_mulVec {p q : ℕ} (A : Matrix (Fin (p + q)) (Fin (p + q)) ℝ)
    (u v : Fin (p + q) → ℝ) :
    etaForm p q (A.mulVec u) (A.mulVec v) =
      dotProduct u ((Aᵀ * etaMatrix p q * A).mulVec v) := by
  rw [etaForm_eq_dotProduct, ← Matrix.vecMul_transpose, ← Matrix.dotProduct_mulVec]
  simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]

/-- Polarization: `η(x + y, x + y) = η(x, x) + 2 η(x, y) + η(y, y)`. -/
private lemma etaForm_add_self {p q : ℕ} (x y : Fin (p + q) → ℝ) :
    etaForm p q (x + y) (x + y) =
      etaForm p q x x + 2 * etaForm p q x y + etaForm p q y y := by
  simp only [etaForm, Pi.add_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- A `4 × 4` matrix preserves `η` in the sense of Equation (3.2) if and only if it preserves
the Minkowski quadratic form. -/
theorem etaForm_one_three_preserved_iff (A : Matrix (Fin 4) (Fin 4) ℝ) :
    Aᵀ * etaMatrix 1 3 * A = etaMatrix 1 3 ↔
      ∀ v : Fin 4 → ℝ, minkowskiSq (A.mulVec v) = minkowskiSq v := by
  constructor
  · intro hA v
    rw [← etaForm_one_three_self, ← etaForm_one_three_self, etaForm_mulVec, hA,
      etaForm_eq_dotProduct]
  · intro h
    -- By polarization, `A` preserves the bilinear form `η`.
    have hpol : ∀ x y : Fin 4 → ℝ,
        etaForm 1 3 (A.mulVec x) (A.mulVec y) = etaForm 1 3 x y := by
      intro x y
      have hsum := h (x + y)
      have hx := h x
      have hy := h y
      simp only [← etaForm_one_three_self, Matrix.mulVec_add] at hsum hx hy
      rw [etaForm_add_self, etaForm_add_self] at hsum
      linarith
    -- Evaluate on basis vectors to compare matrix entries.
    ext i j
    have hij := hpol (Pi.single i 1) (Pi.single j 1)
    rw [etaForm_mulVec, etaForm_eq_dotProduct] at hij
    simpa [single_dotProduct, Matrix.mulVec_single_one] using hij

/-! ### The Lorentz group `SO₀(1, 3)` (Subsection 3.3) -/

/-- The first column of a matrix preserving `η` in signature `(1, 3)` is a unit timelike
vector. -/
theorem lorentz_col_zero_sq {A : Matrix (Fin 4) (Fin 4) ℝ}
    (hA : Aᵀ * etaMatrix 1 3 * A = etaMatrix 1 3) :
    A 0 0 ^ 2 - A 1 0 ^ 2 - A 2 0 ^ 2 - A 3 0 ^ 2 = 1 := by
  have h00 := congrFun (congrFun hA 0) 0
  simp only [Matrix.mul_apply, Matrix.transpose_apply, etaMatrix, Matrix.diagonal_apply,
    Fin.sum_univ_succ, Fin.sum_univ_zero, etaDiag] at h00
  norm_num at h00
  linarith

/-- The first row of a matrix preserving `η` in signature `(1, 3)` is a unit timelike
vector. -/
theorem lorentz_row_zero_sq {A : Matrix (Fin 4) (Fin 4) ℝ}
    (hA : Aᵀ * etaMatrix 1 3 * A = etaMatrix 1 3) :
    A 0 0 ^ 2 - A 0 1 ^ 2 - A 0 2 ^ 2 - A 0 3 ^ 2 = 1 := by
  have hT : Aᵀᵀ * etaMatrix 1 3 * Aᵀ = etaMatrix 1 3 := by
    rw [Matrix.transpose_transpose]
    exact eta_preserved_transpose (p := 1) (q := 3) hA
  simpa using lorentz_col_zero_sq hT

/-- The product of two orthochronous Lorentz matrices is orthochronous: if `A₀₀ > 0` and
`B₀₀ > 0` then `(AB)₀₀ > 0`. This is the Cauchy-Schwarz inequality applied to the spatial
parts of the first row of `A` and the first column of `B`. -/
private lemma lorentz_mul_pos {A B : Matrix (Fin 4) (Fin 4) ℝ}
    (hA : Aᵀ * etaMatrix 1 3 * A = etaMatrix 1 3)
    (hB : Bᵀ * etaMatrix 1 3 * B = etaMatrix 1 3)
    (hA0 : 0 < A 0 0) (hB0 : 0 < B 0 0) :
    0 < (A * B) 0 0 := by
  have hrowA := lorentz_row_zero_sq hA
  have hcolB := lorentz_col_zero_sq hB
  -- Cauchy-Schwarz for the spatial parts `a = (A₀₁, A₀₂, A₀₃)` and `b = (B₁₀, B₂₀, B₃₀)`.
  have hcs : (A 0 1 * B 1 0 + A 0 2 * B 2 0 + A 0 3 * B 3 0) ^ 2 ≤
      (A 0 1 ^ 2 + A 0 2 ^ 2 + A 0 3 ^ 2) * (B 1 0 ^ 2 + B 2 0 ^ 2 + B 3 0 ^ 2) := by
    nlinarith [sq_nonneg (A 0 1 * B 2 0 - A 0 2 * B 1 0),
      sq_nonneg (A 0 1 * B 3 0 - A 0 3 * B 1 0),
      sq_nonneg (A 0 2 * B 3 0 - A 0 3 * B 2 0)]
  -- Since `|a|² = A₀₀² - 1` and `|b|² = B₀₀² - 1`, we get `(a · b)² < (A₀₀ B₀₀)²`.
  have hlt : (A 0 1 * B 1 0 + A 0 2 * B 2 0 + A 0 3 * B 3 0) ^ 2 < (A 0 0 * B 0 0) ^ 2 := by
    have hA1 : 1 ≤ A 0 0 ^ 2 := by
      nlinarith [sq_nonneg (A 0 1), sq_nonneg (A 0 2), sq_nonneg (A 0 3)]
    have hB1 : 1 ≤ B 0 0 ^ 2 := by
      nlinarith [sq_nonneg (B 1 0), sq_nonneg (B 2 0), sq_nonneg (B 3 0)]
    nlinarith
  have hpos_prod : 0 < A 0 0 * B 0 0 := mul_pos hA0 hB0
  have hgt : -(A 0 0 * B 0 0) < A 0 1 * B 1 0 + A 0 2 * B 2 0 + A 0 3 * B 3 0 := by
    nlinarith
  simp only [Matrix.mul_apply, Fin.sum_univ_four]
  linarith

/-- The Lorentz group `SO₀(1, 3)`, written `𝓛` in the thesis: the proper orthochronous Lorentz
transformations, that is, the `Λ ∈ SO(1, 3)` preserving the direction of time, `Λ₀₀ > 0`. -/
def LorentzSO0 : Subgroup (Matrix.SpecialLinearGroup (Fin 4) ℝ) where
  carrier := {g | g ∈ IndefSpecialOrthogonalGroup 1 3 ∧ 0 < g.val 0 0}
  one_mem' := ⟨(IndefSpecialOrthogonalGroup 1 3).one_mem, by simp⟩
  mul_mem' {a b} ha hb :=
    ⟨(IndefSpecialOrthogonalGroup 1 3).mul_mem ha.left hb.left,
      lorentz_mul_pos (mem_indefSpecialOrthogonalGroup_iff.mp ha.left)
        (mem_indefSpecialOrthogonalGroup_iff.mp hb.left) ha.right hb.right⟩
  inv_mem' {a} ha := by
    refine ⟨(IndefSpecialOrthogonalGroup 1 3).inv_mem ha.left, ?_⟩
    -- The inverse of `a` is `η aᵀ η`, whose `(0, 0)` entry is `a₀₀`.
    have hinv : (a⁻¹ : Matrix.SpecialLinearGroup (Fin 4) ℝ).val =
        etaMatrix 1 3 * a.valᵀ * etaMatrix 1 3 :=
      eq_eta_transpose_eta_of_mul_eq_one (p := 1) (q := 3)
        (mem_indefSpecialOrthogonalGroup_iff.mp ha.left)
        (congrArg Subtype.val (mul_inv_cancel a))
    -- Unfold the matrix entry of the inverse in `SL(4, ℝ)`.
    change 0 < (a⁻¹ : Matrix.SpecialLinearGroup (Fin 4) ℝ).val 0 0
    rw [hinv]
    simpa [etaMatrix, etaDiag] using ha.right

theorem mem_lorentzSO0_iff {g : Matrix.SpecialLinearGroup (Fin 4) ℝ} :
    g ∈ LorentzSO0 ↔
      g.valᵀ * etaMatrix 1 3 * g.val = etaMatrix 1 3 ∧ 0 < g.val 0 0 :=
  Iff.rfl

end Papers.arxiv_math_ph_0106007
