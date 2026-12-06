module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sundaram Thangavelu, "An analogue of
   Hardy's theorem for the Heisenberg group", Colloquium Mathematicum 87 (2001), no. 1,
   137-145, https://doi.org/10.4064/cm87-1-9 (thangavelu-hardys-theorem-heisenberg-group-2001).
   Original paper copyright (c) 2001 Sundaram Thangavelu / Institute of Mathematics, Polish
   Academy of Sciences, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: adapted toward Lean 4 formalization; no endorsement by the original author is
   implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.thangavelu_hardys_theorem_heisenberg_group_2001.Defs

import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.Tactic.Linter.Style
import Papers.thangavelu_hardys_theorem_heisenberg_group_2001.ClassicalHardy
import Papers.thangavelu_hardys_theorem_heisenberg_group_2001.HeatKernel
import Papers.thangavelu_hardys_theorem_heisenberg_group_2001.HermiteFunctions
import Papers.thangavelu_hardys_theorem_heisenberg_group_2001.SchrodingerRep

/-!
# Central Fourier Transform and Weyl Transform of the Heat Kernel

This module establishes the spectral and convolution properties linking the heat kernel $p_t$
with the Schrödinger representations $\pi_\lambda$ and the Hermite semigroup $e^{-t H(\lambda)}$:

* **Central Fourier transform (`centralFourier_heatKernel`, `main.tex:199`)**:
  $p_t^\lambda(z) = (4\pi)^{-n} (\lambda / \sinh(t\lambda))^n
  \exp(-\frac{1}{4}\lambda\coth(t\lambda)|z|^2)$, and positivity `heatKernel_one_pos`.
* **Heat semigroup (`expNegTHarmite`, `weylTransform_heatKernelCentral`, `main.tex:263`)**:
  $\pi_\lambda(p_t^\lambda) = e^{-t H(\lambda)}$ for all $\lambda \neq 0$ and $t > 0$.
* **Haar invariance, convolution, and group Fourier transform**:
  inversion and translation invariance on $H^n$, $L^1$ and $L^2$ convolution bounds
  (`heisenbergConv_integrable`, `heisenbergConv_memLp_two`),
  `groupFourierTransform_eq_weylTransform_centralFourier`, and
  `groupFourierTransform_heisenbergConv`.
-/

public section

noncomputable section

open MeasureTheory Complex Real Set Filter Topology
open scoped ENNReal FourierTransform InnerProductSpace ComplexInnerProductSpace

namespace Papers.thangavelu_hardys_theorem_heisenberg_group_2001

private lemma heisenbergNormSq_eq {n : ℕ} (z : Fin n → ℂ) :
    heisenbergNormSq z = ∑ j : Fin n, ‖z j‖ ^ 2 := rfl

private lemma heisenbergSymplectic_eq {n : ℕ} (z w : Fin n → ℂ) :
    heisenbergSymplectic z w = ∑ j : Fin n, (z j * starRingEnd ℂ (w j)).im := rfl

private lemma heatKernelIntegrand_eq (n : ℕ) (t : ℝ) (z : Fin n → ℂ) (s : ℝ) (lam : ℂ) :
    heatKernelIntegrand n t z s lam =
      (2 * Real.pi : ℂ)⁻¹ * Complex.exp (-Complex.I * (s : ℂ) * lam) *
        ((4 * Real.pi : ℂ)⁻¹) ^ n *
        (if lam = 0 then (t : ℂ)⁻¹ else lam / Complex.sinh ((t : ℂ) * lam)) ^ n *
        Complex.exp (-(1 / 4 : ℂ) *
          (if lam = 0 then (t : ℂ)⁻¹ else
            lam * Complex.cosh ((t : ℂ) * lam) / Complex.sinh ((t : ℂ) * lam)) *
          (heisenbergNormSq z : ℂ)) := rfl

private lemma centralFourier_eq {n : ℕ} (g : HeisenbergGroup n → ℂ) (lam : ℂ) (z : Fin n → ℂ) :
    centralFourier g lam z = ∫ s : ℝ, g ⟨z, s⟩ * Complex.exp (Complex.I * (s : ℂ) * lam) := rfl

private lemma heisenbergConv_eq {n : ℕ} (f g : HeisenbergGroup n → ℂ) (p : HeisenbergGroup n) :
    heisenbergConv f g p = ∫ q : HeisenbergGroup n, f (p * q⁻¹) * g q := rfl

private lemma multiIndexLen_eq {n : ℕ} (α : Fin n → ℕ) :
    multiIndexLen α = ∑ j : Fin n, α j := rfl

private lemma schrodingerApply_eq {n : ℕ} (lam : ℝ) (p : HeisenbergGroup n)
    (φ : (Fin n → ℝ) → ℂ) (x : Fin n → ℝ) :
    schrodingerApply lam p φ x =
      Complex.exp (Complex.I * (lam : ℂ) *
        ((p.s + (∑ j : Fin n, (p.z j).re * x j) +
          (∑ j : Fin n, (p.z j).re * (p.z j).im) / 2 : ℝ) : ℂ)) *
        φ (x + fun j => (p.z j).im) := rfl

/-! ### 1. Central Fourier Transform $p_t^\lambda(z)$ and Positivity -/

/-- The explicit central Fourier transform $p_t^\lambda(z)$ of the sublaplacian heat kernel
(`main.tex:199`). -/
@[expose, nolint defsWithUnderscore]
def heatKernelCentral (n : ℕ) (t lam : ℝ) (z : Fin n → ℂ) : ℂ :=
  ((4 * Real.pi : ℂ)⁻¹) ^ n *
    (if lam = 0 then (t : ℂ)⁻¹ else (lam : ℂ) / Complex.sinh ((t : ℂ) * (lam : ℂ))) ^ n *
    Complex.exp (-(1 / 4 : ℂ) *
      (if lam = 0 then (t : ℂ)⁻¹ else
        (lam : ℂ) * Complex.cosh ((t : ℂ) * (lam : ℂ)) / Complex.sinh ((t : ℂ) * (lam : ℂ))) *
      (heisenbergNormSq z : ℂ))

theorem heatKernelCentral_def (n : ℕ) (t lam : ℝ) (z : Fin n → ℂ) :
    heatKernelCentral n t lam z =
      ((4 * Real.pi : ℂ)⁻¹) ^ n *
        (if lam = 0 then (t : ℂ)⁻¹ else (lam : ℂ) / Complex.sinh ((t : ℂ) * (lam : ℂ))) ^ n *
        Complex.exp (-(1 / 4 : ℂ) *
          (if lam = 0 then (t : ℂ)⁻¹ else
            (lam : ℂ) * Complex.cosh ((t : ℂ) * (lam : ℂ)) / Complex.sinh ((t : ℂ) * (lam : ℂ))) *
          (heisenbergNormSq z : ℂ)) := rfl

private lemma heatKernelIntegrand_eq_central (n : ℕ) (t : ℝ) (z : Fin n → ℂ) (s lam : ℝ) :
    heatKernelIntegrand n t z s (lam : ℂ) =
      (2 * Real.pi : ℂ)⁻¹ * Complex.exp (-Complex.I * (s : ℂ) * (lam : ℂ)) *
        heatKernelCentral n t lam z := by
  rw [heatKernelIntegrand_eq, heatKernelCentral_def]
  simp only [Complex.ofReal_eq_zero]
  ring

theorem heatKernelCentral_neg_lam (n : ℕ) (t lam : ℝ) (z : Fin n → ℂ) :
    heatKernelCentral n t (-lam) z = heatKernelCentral n t lam z := by
  rw [heatKernelCentral_def, heatKernelCentral_def]
  by_cases h0 : lam = 0
  · subst h0; simp
  · have h0' : -lam ≠ 0 := neg_ne_zero.mpr h0
    simp only [h0, h0', ↓reduceIte, Complex.ofReal_neg, mul_neg, Complex.sinh_neg,
      Complex.cosh_neg, neg_div_neg_eq]
    have hsimp : -(lam : ℂ) * Complex.cosh ((t : ℂ) * (lam : ℂ)) /
        -Complex.sinh ((t : ℂ) * (lam : ℂ)) =
        (lam : ℂ) * Complex.cosh ((t : ℂ) * (lam : ℂ)) / Complex.sinh ((t : ℂ) * (lam : ℂ)) := by
      rw [neg_mul, neg_div_neg_eq]
    rw [hsimp]

theorem heatKernelCentral_neg_z (n : ℕ) (t lam : ℝ) (z : Fin n → ℂ) :
    heatKernelCentral n t lam (-z) = heatKernelCentral n t lam z := by
  rw [heatKernelCentral_def, heatKernelCentral_def]
  have hnorm : heisenbergNormSq (-z) = heisenbergNormSq z := by
    simp [heisenbergNormSq_eq]
  rw [hnorm]

private lemma real_mul_sinh_pos {x : ℝ} (hx : x ≠ 0) : 0 < x * Real.sinh x := by
  rcases lt_or_gt_of_ne hx with hlt | hgt
  · exact mul_pos_of_neg_of_neg hlt (Real.sinh_neg_iff.mpr hlt)
  · exact mul_pos hgt (Real.sinh_pos_iff.mpr hgt)

private lemma real_div_sinh_pos {t lam : ℝ} (ht : 0 < t) (hlam : lam ≠ 0) :
    0 < lam / Real.sinh (t * lam) := by
  have hmul : 0 < (t * lam) * Real.sinh (t * lam) := real_mul_sinh_pos (mul_ne_zero ht.ne' hlam)
  have hsh0 : Real.sinh (t * lam) ≠ 0 :=
    mt (fun h => Real.sinh_inj.mp (h.trans Real.sinh_zero.symm)) (mul_ne_zero ht.ne' hlam)
  have heq : lam / Real.sinh (t * lam) =
      ((t * lam) * Real.sinh (t * lam)) / (t * Real.sinh (t * lam) ^ 2) := by
    field_simp [ht.ne', hsh0]
  rw [heq]
  exact div_pos hmul (mul_pos ht (sq_pos_of_ne_zero hsh0))

private lemma real_mul_coth_pos {t lam : ℝ} (ht : 0 < t) (hlam : lam ≠ 0) :
    0 < lam * Real.cosh (t * lam) / Real.sinh (t * lam) := by
  rw [mul_div_right_comm]
  exact mul_pos (real_div_sinh_pos ht hlam) (Real.cosh_pos _)

private lemma heatKernelCentral_ofReal_eq (n : ℕ) {t : ℝ} (_ht : 0 < t) (lam : ℝ)
    (z : Fin n → ℂ) :
    let q1 : ℝ := if lam = 0 then t⁻¹ else lam / Real.sinh (t * lam)
    let q2 : ℝ := if lam = 0 then t⁻¹ else lam * Real.cosh (t * lam) / Real.sinh (t * lam)
    heatKernelCentral n t lam z =
      (((4 * Real.pi)⁻¹ ^ n * q1 ^ n * Real.exp (-(1 / 4 : ℝ) * q2 * heisenbergNormSq z) : ℝ) :
        ℂ) := by
  intro q1 q2
  rw [heatKernelCentral_def]
  by_cases h0 : lam = 0
  · subst h0
    simp only [q1, q2, ↓reduceIte]
    push_cast
    rfl
  · simp only [q1, q2, h0, ↓reduceIte]
    push_cast
    rfl

private lemma heatKernelCentral_conj (n : ℕ) (t lam : ℝ) (z : Fin n → ℂ) :
    starRingEnd ℂ (heatKernelCentral n t lam z) = heatKernelCentral n t lam z := by
  rw [heatKernelCentral_def]
  have h14 : -(1 / 4 : ℂ) = (((-(1 / 4 : ℝ)) : ℝ) : ℂ) := by push_cast; rfl
  have h4pi : (4 * Real.pi : ℂ)⁻¹ = (((4 * Real.pi)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
  rw [h14, h4pi]
  by_cases h0 : lam = 0
  · subst h0
    simp only [↓reduceIte]
    rw [← Complex.ofReal_inv, ← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
      ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_exp, ← Complex.ofReal_mul,
      Complex.conj_ofReal]
  · simp only [h0, ↓reduceIte]
    rw [← Complex.ofReal_mul, ← Complex.ofReal_sinh, ← Complex.ofReal_cosh,
      ← Complex.ofReal_div, ← Complex.ofReal_mul, ← Complex.ofReal_div,
      ← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
      ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_exp,
      ← Complex.ofReal_mul, Complex.conj_ofReal]

lemma continuous_heatKernelCentral_lam (n : ℕ) {t : ℝ} (ht : 0 < t) (z : Fin n → ℂ) :
    Continuous (fun lam : ℝ => heatKernelCentral n t lam z) := by
  have hcont_int : Continuous (fun lam : ℝ => heatKernelIntegrand n t z 0 (lam : ℂ)) := by
    refine (continuousOn_heatKernelIntegrand n ht z 0).comp_continuous
      Complex.continuous_ofReal fun lam => ?_
    simp only [Set.mem_ofPred_eq, Complex.ofReal_im, abs_zero]
    positivity
  have heq : (fun lam : ℝ => heatKernelCentral n t lam z) =
      fun lam : ℝ => (2 * Real.pi : ℂ) * heatKernelIntegrand n t z 0 (lam : ℂ) := by
    ext lam
    rw [heatKernelIntegrand_eq_central]
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one]
    have hpi : (2 * (Real.pi : ℂ)) ≠ 0 := by
      exact_mod_cast (mul_pos two_pos Real.pi_pos).ne'
    field_simp [hpi]
  rw [heq]
  exact continuous_const.mul hcont_int

lemma continuous_heatKernelCentral_z (n : ℕ) (t lam : ℝ) :
    Continuous (heatKernelCentral n t lam) := by
  have hnorm : Continuous (fun z : Fin n → ℂ => heisenbergNormSq z) := by
    have h : (fun z : Fin n → ℂ => heisenbergNormSq z) = fun z => ∑ j : Fin n, ‖z j‖ ^ 2 := rfl
    rw [h]
    fun_prop
  have heq : heatKernelCentral n t lam = fun z =>
      ((4 * Real.pi : ℂ)⁻¹) ^ n *
        (if lam = 0 then (t : ℂ)⁻¹ else (lam : ℂ) / Complex.sinh ((t : ℂ) * (lam : ℂ))) ^ n *
        Complex.exp (-(1 / 4 : ℂ) *
          (if lam = 0 then (t : ℂ)⁻¹ else
            (lam : ℂ) * Complex.cosh ((t : ℂ) * (lam : ℂ)) / Complex.sinh ((t : ℂ) * (lam : ℂ))) *
          (heisenbergNormSq z : ℂ)) := by
    ext z; exact heatKernelCentral_def n t lam z
  rw [heq]
  exact continuous_const.mul (Complex.continuous_exp.comp
    (continuous_const.mul (Complex.continuous_ofReal.comp hnorm)))

private lemma integrable_rexp_neg_heisenbergNormSq (n : ℕ) {α : ℝ} (hα : 0 < α) :
    Integrable (fun z : Fin n → ℂ => Real.exp (-α * heisenbergNormSq z)) volume := by
  have hcomp : (fun z : Fin n → ℂ => Real.exp (-α * heisenbergNormSq z)) =
      fun z => ∏ j : Fin n, Real.exp (-α * (z j).re ^ 2) * Real.exp (-α * (z j).im ^ 2) := by
    ext z
    rw [heisenbergNormSq_eq, Finset.mul_sum, Real.exp_sum]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [← Real.exp_add, Complex.sq_norm, Complex.normSq_apply, sq, sq]
    congr 1; ring
  rw [hcomp]
  refine Integrable.fintype_prod (𝕜 := ℝ)
    (μ := fun _ : Fin n => (volume : Measure ℂ))
    (f := fun _ (w : ℂ) => Real.exp (-α * w.re ^ 2) * Real.exp (-α * w.im ^ 2))
    fun _ => ?_
  have hmp := Complex.volume_preserving_equiv_real_prod
  rw [← hmp.symm.integrable_comp_emb Complex.measurableEquivRealProd.symm.measurableEmbedding]
  have hp : Integrable (fun z : ℝ × ℝ => Real.exp (-α * z.1 ^ 2) * Real.exp (-α * z.2 ^ 2))
      (volume : Measure (ℝ × ℝ)) :=
    (integrable_exp_neg_mul_sq hα).mul_prod (integrable_exp_neg_mul_sq hα)
  simpa [Function.comp_def] using hp

lemma integrable_heatKernelCentral (n : ℕ) {t : ℝ} (ht : 0 < t) (lam : ℝ) :
    Integrable (heatKernelCentral n t lam) (volume : Measure (Fin n → ℂ)) := by
  let q1 : ℝ := if lam = 0 then t⁻¹ else lam / Real.sinh (t * lam)
  let q2 : ℝ := if lam = 0 then t⁻¹ else lam * Real.cosh (t * lam) / Real.sinh (t * lam)
  have hq2 : 0 < q2 := by
    dsimp only [q2]
    split_ifs with h0
    · exact inv_pos.mpr ht
    · exact real_mul_coth_pos ht h0
  have hC : 0 ≤ (4 * Real.pi)⁻¹ ^ n * q1 ^ n := by
    have hq1 : 0 ≤ q1 := by
      dsimp only [q1]
      split_ifs with h0
      · exact (inv_pos.mpr ht).le
      · exact (real_div_sinh_pos ht h0).le
    positivity
  refine ((integrable_rexp_neg_heisenbergNormSq n (by positivity : 0 < (1 / 4 : ℝ) * q2)).const_mul
    ((4 * Real.pi)⁻¹ ^ n * q1 ^ n)).mono'
    (continuous_heatKernelCentral_z n t lam).aestronglyMeasurable
    (.of_forall fun z => ?_)
  have heq_real : heatKernelCentral n t lam z =
      (((4 * Real.pi)⁻¹ ^ n * q1 ^ n * Real.exp (-(1 / 4 : ℝ) * q2 * heisenbergNormSq z) : ℝ) :
        ℂ) := heatKernelCentral_ofReal_eq n ht lam z
  rw [heq_real, Complex.norm_real, Real.norm_of_nonneg]
  · rw [neg_mul]
  · exact mul_nonneg hC (Real.exp_pos _).le

/-- Central Fourier inversion identity for the heat kernel (`main.tex:199`):
$\int_{\mathbb{R}} p_t(z, s) e^{i s \lambda}\,ds = p_t^\lambda(z)$. -/
theorem centralFourier_heatKernel {n : ℕ} (hn : 0 < n) {t : ℝ} (ht : 0 < t) (lam : ℝ)
    (z : Fin n → ℂ) :
    centralFourier (fun p => (heatKernel n t p : ℂ)) (lam : ℂ) z =
      heatKernelCentral n t lam z := by
  let G : ℝ → ℂ := fun μ => heatKernelCentral n t μ z
  have hG_cont : Continuous G := continuous_heatKernelCentral_lam n ht z
  have hG_int : Integrable G volume := by
    have hint0 := (heatKernelIntegrand_real_integrable hn ht z 0).const_mul (2 * Real.pi : ℂ)
    refine hint0.congr (.of_forall fun μ => ?_)
    dsimp only [G]
    rw [heatKernelIntegrand_eq_central]
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one]
    have hpi : (2 * (Real.pi : ℂ)) ≠ 0 := by
      exact_mod_cast (mul_pos two_pos Real.pi_pos).ne'
    field_simp [hpi]
  have hF_eq (s : ℝ) : 𝓕 G (s / (2 * Real.pi)) =
      (2 * Real.pi : ℂ) * ((heatKernel n t ⟨z, s⟩ : ℝ) : ℂ) := by
    rw [Real.fourier_eq', ofReal_heatKernel_eq_integral hn ht z s]
    have hcongr : (fun μ : ℝ =>
        Complex.exp ((↑(-2 * Real.pi * ⟪μ, s / (2 * Real.pi)⟫_ℝ) * Complex.I)) • G μ) =
        fun μ : ℝ => (2 * Real.pi : ℂ) * heatKernelIntegrand n t z s (μ : ℂ) := by
      ext μ
      dsimp only [G]
      rw [smul_eq_mul, heatKernelIntegrand_eq_central]
      have harg : (↑(-2 * Real.pi * ⟪μ, s / (2 * Real.pi)⟫_ℝ) * Complex.I) =
          -Complex.I * (s : ℂ) * (μ : ℂ) := by
        rw [RCLike.inner_apply, conj_trivial]
        have hpi : (2 * Real.pi) ≠ 0 := (mul_pos two_pos Real.pi_pos).ne'
        push_cast
        field_simp [hpi]
      rw [harg]
      have hpi : (2 * (Real.pi : ℂ)) ≠ 0 := by
        exact_mod_cast (mul_pos two_pos Real.pi_pos).ne'
      field_simp [hpi]
    rw [integral_congr_ae (.of_forall fun μ => congrFun hcongr μ), integral_const_mul]
  have hFG_int : Integrable (𝓕 G) volume := by
    obtain ⟨C, _, hC⟩ := heatKernel_bound n hn
    have hbound : Integrable (fun s : ℝ =>
        (2 * Real.pi) * (C * t ^ (-(n + 1 : ℤ))) *
          Real.exp (-((Real.pi / 96) / t) * |s|)) volume := by
      have hc : 0 < (Real.pi / 96) / t := by positivity
      have h1 : Integrable (fun s : ℝ => Real.exp (-((Real.pi / 96) / t) * |s|)) volume := by
        have hIoi : IntegrableOn (fun x : ℝ => Real.exp (-((Real.pi / 96) / t) * x)) (Ioi 0)
            volume := integrableOn_exp_mul_Ioi (by linarith) 0
        have hIic : IntegrableOn (fun x : ℝ => Real.exp (((Real.pi / 96) / t) * x)) (Iic 0)
            volume := integrableOn_exp_mul_Iic hc 0
        rw [← integrableOn_univ, (Iic_union_Ioi (a := (0 : ℝ))).symm]
        refine IntegrableOn.union ?_ ?_
        · refine hIic.congr_fun (fun x hx => ?_) measurableSet_Iic
          rw [abs_of_nonpos hx]; ring_nf
        · refine hIoi.congr_fun (fun x hx => ?_) measurableSet_Ioi
          rw [abs_of_pos hx]
      exact h1.const_mul _
    have hcomp_int : Integrable (fun s : ℝ => 𝓕 G (s / (2 * Real.pi))) volume := by
      have hmeas : AEStronglyMeasurable (fun s : ℝ => 𝓕 G (s / (2 * Real.pi))) volume := by
        have hc : Continuous (fun s : ℝ => 𝓕 G (s / (2 * Real.pi))) :=
          (VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
            continuous_inner hG_int).comp (continuous_id.div_const _)
        exact hc.aestronglyMeasurable
      refine hbound.mono' hmeas (.of_forall fun s => ?_)
      have hpi_c : (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) := by push_cast; rfl
      rw [hF_eq s, norm_mul, hpi_c, Complex.norm_real,
        Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * Real.pi),
        Complex.norm_real, Real.norm_eq_abs]
      have hb := hC ht ⟨z, s⟩
      have hle : Real.exp (-(Real.pi / 96) * (heisenbergNormSq z + |s|) / t) ≤
          Real.exp (-((Real.pi / 96) / t) * |s|) := by
        apply Real.exp_le_exp.mpr
        have hz : 0 ≤ heisenbergNormSq z := heisenbergNormSq_nonneg z
        have hpi : 0 ≤ Real.pi / 96 / t := by positivity
        rw [show -(Real.pi / 96) * (heisenbergNormSq z + |s|) / t =
            -((Real.pi / 96) / t) * heisenbergNormSq z - ((Real.pi / 96) / t) * |s| by ring]
        linarith [mul_nonneg hpi hz]
      have hC0 : 0 ≤ C := by
        have h0 := hC ht 1
        simp only [HeisenbergGroup.one_z, heisenbergNormSq_zero, HeisenbergGroup.one_s, abs_zero,
          add_zero, mul_zero, zero_div, Real.exp_zero, mul_one] at h0
        have : 0 ≤ C * t ^ (-(n + 1 : ℤ)) := (abs_nonneg _).trans h0
        exact nonneg_of_mul_nonneg_left this (by positivity)
      calc 2 * Real.pi * |heatKernel n t ⟨z, s⟩|
          ≤ 2 * Real.pi * (C * t ^ (-(n + 1 : ℤ)) *
              Real.exp (-(Real.pi / 96) * (heisenbergNormSq z + |s|) / t)) := by
            gcongr
        _ ≤ 2 * Real.pi * (C * t ^ (-(n + 1 : ℤ)) * Real.exp (-((Real.pi / 96) / t) * |s|)) := by
            gcongr
        _ = 2 * Real.pi * (C * t ^ (-(n + 1 : ℤ))) * Real.exp (-((Real.pi / 96) / t) * |s|) := by
            ring
    have hdiv := hcomp_int.comp_mul_left' (mul_pos two_pos Real.pi_pos).ne'
    refine hdiv.congr (.of_forall fun u => ?_)
    dsimp only
    have hpi : (2 * Real.pi) ≠ 0 := (mul_pos two_pos Real.pi_pos).ne'
    rw [show 2 * Real.pi * u / (2 * Real.pi) = u by field_simp [hpi]]
  have hinv := congrFun (hG_cont.fourierInv_fourier_eq hG_int hFG_int) lam
  rw [Real.fourierInv_eq'] at hinv
  have hsubst : (∫ u : ℝ, Complex.exp ((↑(2 * Real.pi * ⟪u, lam⟫_ℝ) * Complex.I)) • 𝓕 G u) =
      (2 * Real.pi)⁻¹ • ∫ s : ℝ,
        Complex.exp ((↑(2 * Real.pi * ⟪s / (2 * Real.pi), lam⟫_ℝ) * Complex.I)) •
          𝓕 G (s / (2 * Real.pi)) := by
    have hpi_pos : (0 : ℝ) < 2 * Real.pi := mul_pos two_pos Real.pi_pos
    have hcomp := Measure.integral_comp_mul_left
      (fun u : ℝ => Complex.exp ((↑(2 * Real.pi * ⟪u, lam⟫_ℝ) * Complex.I)) • 𝓕 G u)
      (2 * Real.pi)⁻¹
    rw [inv_inv, abs_of_pos hpi_pos] at hcomp
    calc ∫ u : ℝ, Complex.exp ((↑(2 * Real.pi * ⟪u, lam⟫_ℝ) * Complex.I)) • 𝓕 G u
        = (2 * Real.pi)⁻¹ • ((2 * Real.pi) • ∫ u : ℝ,
            Complex.exp ((↑(2 * Real.pi * ⟪u, lam⟫_ℝ) * Complex.I)) • 𝓕 G u) := by
          rw [smul_smul, inv_mul_cancel₀ hpi_pos.ne', one_smul]
      _ = (2 * Real.pi)⁻¹ • ∫ s : ℝ,
            Complex.exp ((↑(2 * Real.pi * ⟪(2 * Real.pi)⁻¹ * s, lam⟫_ℝ) * Complex.I)) •
              𝓕 G ((2 * Real.pi)⁻¹ * s) := by rw [← hcomp]
      _ = _ := by
          congr 1
          refine integral_congr_ae (.of_forall fun s => ?_)
          simp only [div_eq_mul_inv, mul_comm]
  change centralFourier (fun p => (heatKernel n t p : ℂ)) (lam : ℂ) z = G lam
  rw [← hinv, hsubst, centralFourier_eq, ← integral_smul]
  refine integral_congr_ae (.of_forall fun s => ?_)
  dsimp only
  rw [hF_eq s, RCLike.inner_apply, conj_trivial, Complex.real_smul, smul_eq_mul]
  have harg : (↑(2 * Real.pi * (lam * (s / (2 * Real.pi)))) * Complex.I) =
      Complex.I * (s : ℂ) * (lam : ℂ) := by
    have hpi : (2 * Real.pi) ≠ 0 := (mul_pos two_pos Real.pi_pos).ne'
    push_cast
    field_simp [hpi]
  rw [harg]
  have hpi : (2 * (Real.pi : ℂ)) ≠ 0 := by
    exact_mod_cast (mul_pos two_pos Real.pi_pos).ne'
  push_cast
  field_simp [hpi]

theorem centralFourier_heatKernel_zero {n : ℕ} (hn : 0 < n) {t : ℝ} (ht : 0 < t)
    (z : Fin n → ℂ) :
    centralFourier (fun p => (heatKernel n t p : ℂ)) 0 z =
      (4 * Real.pi * t : ℂ)⁻¹ ^ n *
        Complex.exp (-(1 / (4 * t) : ℂ) * (heisenbergNormSq z : ℂ)) := by
  have h := centralFourier_heatKernel hn ht 0 z
  rw [show (0 : ℂ) = ((0 : ℝ) : ℂ) from Complex.ofReal_zero.symm, h, heatKernelCentral_def]
  simp only [↓reduceIte, ← mul_pow]
  congr 2
  · field_simp
  · congr 1; ring

lemma heatKernel_one_pos {n : ℕ} (hn : 0 < n) {t : ℝ} (ht : 0 < t) :
    0 < heatKernel n t 1 := by
  have hre : ((heatKernel n t 1 : ℝ) : ℂ) =
      ∫ lam : ℝ, heatKernelIntegrand n t 0 0 (lam : ℂ) := by
    change ((heatKernel n t ⟨0, 0⟩ : ℝ) : ℂ) = _
    exact ofReal_heatKernel_eq_integral hn ht 0 0
  let f : ℝ → ℝ := fun lam => (heatKernelIntegrand n t 0 0 (lam : ℂ)).re
  have hf_int : Integrable f volume := (heatKernelIntegrand_real_integrable hn ht 0 0).re
  have hf_cont : Continuous f := by
    refine Complex.continuous_re.comp ?_
    refine (continuousOn_heatKernelIntegrand n ht 0 0).comp_continuous
      Complex.continuous_ofReal fun lam => ?_
    simp only [Set.mem_ofPred_eq, Complex.ofReal_im, abs_zero]
    positivity
  have hf_pos : ∀ lam : ℝ, 0 < f lam := by
    intro lam
    dsimp only [f]
    rw [heatKernelIntegrand_eq_central, heatKernelCentral_ofReal_eq n ht lam 0]
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one,
      heisenbergNormSq_zero, Real.exp_zero]
    have hre_eq : (((2 * Real.pi : ℂ)⁻¹ *
        (((4 * Real.pi)⁻¹ ^ n * (if lam = 0 then t⁻¹ else lam / Real.sinh (t * lam)) ^ n : ℝ) :
          ℂ))).re =
        (2 * Real.pi)⁻¹ * ((4 * Real.pi)⁻¹ ^ n *
          (if lam = 0 then t⁻¹ else lam / Real.sinh (t * lam)) ^ n) := by
      have hpi_c : (2 * Real.pi : ℂ)⁻¹ = (((2 * Real.pi)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
      rw [hpi_c, ← Complex.ofReal_mul, Complex.ofReal_re]
    rw [hre_eq]
    have hq : 0 < if lam = 0 then t⁻¹ else lam / Real.sinh (t * lam) := by
      split_ifs with h0
      · exact inv_pos.mpr ht
      · exact real_div_sinh_pos ht h0
    positivity
  have hhk : heatKernel n t 1 = ∫ lam : ℝ, f lam := by
    have hre' := congrArg Complex.re hre
    rw [Complex.ofReal_re, ← RCLike.re_to_complex,
      ← integral_re (heatKernelIntegrand_real_integrable hn ht 0 0)] at hre'
    simpa [f] using hre'
  rw [hhk]
  have hnb : ∃ δ > 0, ∀ lam ∈ Icc (-δ) δ, f 0 / 2 ≤ f lam := by
    have hlt : f 0 / 2 < f 0 := half_lt_self (hf_pos 0)
    have hopen : ∀ᶠ lam in 𝓝 (0 : ℝ), f 0 / 2 < f lam :=
      hf_cont.continuousAt.eventually (lt_mem_nhds hlt)
    rcases Metric.eventually_nhds_iff.mp hopen with ⟨δ, hδ, hball⟩
    refine ⟨δ / 2, half_pos hδ, fun lam hlam => ?_⟩
    apply le_of_lt
    apply hball
    rw [Real.dist_eq, sub_zero]
    rw [mem_Icc] at hlam
    exact (abs_le.mpr hlam).trans_lt (half_lt_self hδ)
  rcases hnb with ⟨δ, hδ, hmin⟩
  have hsplit : ∫ lam : ℝ, f lam =
      (∫ lam in Icc (-δ) δ, f lam) + ∫ lam in (Icc (-δ) δ)ᶜ, f lam :=
    (integral_add_compl measurableSet_Icc hf_int).symm
  have hc_nonneg : 0 ≤ ∫ lam in (Icc (-δ) δ)ᶜ, f lam :=
    setIntegral_nonneg measurableSet_Icc.compl fun lam _ => (hf_pos lam).le
  have hmain_pos : 0 < ∫ lam in Icc (-δ) δ, f lam := by
    have hint_icc : IntegrableOn f (Icc (-δ) δ) volume := hf_int.integrableOn
    have hconst_int : IntegrableOn (fun _ : ℝ => f 0 / 2) (Icc (-δ) δ) volume :=
      integrableOn_const (hs := measure_Icc_lt_top.ne)
    have hle := setIntegral_mono_on hconst_int hint_icc measurableSet_Icc hmin
    have hval : ∫ _ in Icc (-δ) δ, f 0 / 2 = (2 * δ) * (f 0 / 2) := by
      rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (by linarith)]
      ring
    rw [hval] at hle
    have hpos_val : 0 < (2 * δ) * (f 0 / 2) := mul_pos (by linarith) (half_pos (hf_pos 0))
    linarith
  linarith

/-! ### 2. The Hermite Heat Semigroup $e^{-t H(\lambda)}$ and $\pi_\lambda(p_t^\lambda)$ -/

private def diagScaleLp {n : ℕ} (d : (Fin n → ℕ) → ℝ) (hd0 : ∀ α, 0 ≤ d α) (hd1 : ∀ α, d α ≤ 1) :
    lp (fun _ : Fin n → ℕ => ℂ) 2 →L[ℂ] lp (fun _ : Fin n → ℕ => ℂ) 2 :=
  LinearMap.mkContinuous
    { toFun := fun f => ⟨fun α => (d α : ℂ) * f α,
        Memℓp.mono' f.2 fun α => by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hd0 α)]
          exact mul_le_of_le_one_left (norm_nonneg _) (hd1 α)⟩
      map_add' := fun f g => by ext α; exact mul_add ((d α : ℂ)) (f α) (g α)
      map_smul' := fun r f => by ext α; exact mul_left_comm ((d α : ℂ)) r (f α) }
    1
    (fun f => by
      rw [one_mul]
      let g : lp (fun _ : Fin n → ℕ => ℂ) 2 :=
        ⟨fun α => (d α : ℂ) * f α,
          Memℓp.mono' f.2 fun α => by
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hd0 α)]
            exact mul_le_of_le_one_left (norm_nonneg _) (hd1 α)⟩
      change ‖g‖ ≤ ‖f‖
      have hpos : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
      rw [← Real.rpow_le_rpow_iff (norm_nonneg g) (norm_nonneg f) hpos]
      have hg_has := lp.hasSum_norm hpos g
      have hf_has := lp.hasSum_norm hpos f
      refine hasSum_le (fun α => ?_) hg_has hf_has
      change ‖(d α : ℂ) * f α‖ ^ (2 : ℝ≥0∞).toReal ≤ ‖f α‖ ^ (2 : ℝ≥0∞).toReal
      refine Real.rpow_le_rpow (norm_nonneg _) ?_ hpos.le
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hd0 α)]
      exact mul_le_of_le_one_left (norm_nonneg _) (hd1 α))

/-- The Hermite heat semigroup $e^{-t H(\lambda)}$ on $L^2(\mathbb{R}^n)$ for $\lambda \neq 0$
and $t \ge 0$, acting diagonally on the rescaled Hermite basis $\{\Phi_\alpha^{|\lambda|}\}$
with eigenvalues $e^{-t(2|\alpha|+n)|\lambda|}$ (`main.tex:263`). -/
@[nolint defsWithUnderscore]
def expNegTHarmite (n : ℕ) (lam t : ℝ) : L2Rn n →L[ℂ] L2Rn n :=
  let _ := Classical.propDecidable
  if h : lam ≠ 0 ∧ 0 ≤ t then
    let hlam : |lam| ≠ 0 := abs_ne_zero.mpr h.1
    let b := hermiteBasis n |lam| hlam
    let d : (Fin n → ℕ) → ℝ := fun α =>
      Real.exp (-t * ((2 * multiIndexLen α + n : ℕ) : ℝ) * |lam|)
    have hd0 (α : Fin n → ℕ) : 0 ≤ d α := (Real.exp_pos _).le
    have hd1 (α : Fin n → ℕ) : d α ≤ 1 := by
      dsimp only [d]
      rw [← Real.exp_zero]
      apply Real.exp_le_exp.mpr
      have h1 : 0 ≤ t := h.2
      have h2 : (0 : ℝ) ≤ ((2 * multiIndexLen α + n : ℕ) : ℝ) := Nat.cast_nonneg _
      have h3 : 0 ≤ |lam| := abs_nonneg lam
      rw [neg_mul, neg_mul]
      exact neg_nonpos.mpr (mul_nonneg (mul_nonneg h1 h2) h3)
    b.repr.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
      ((diagScaleLp d hd0 hd1).comp b.repr.toContinuousLinearEquiv.toContinuousLinearMap)
  else 0

theorem expNegTHarmite_hermiteFunLp {n : ℕ} {lam t : ℝ} (hlam : lam ≠ 0) (ht : 0 ≤ t)
    (α : Fin n → ℕ) :
    expNegTHarmite n lam t (hermiteFunLp n |lam| α) =
      (Real.exp (-t * ((2 * multiIndexLen α + n : ℕ) : ℝ) * |lam|) : ℂ) •
        hermiteFunLp n |lam| α := by
  unfold expNegTHarmite
  have h : lam ≠ 0 ∧ 0 ≤ t := ⟨hlam, ht⟩
  rw [dite_eq_left_of_eq_true (eq_true h)]
  let b := hermiteBasis n |lam| (abs_ne_zero.mpr hlam)
  let d : (Fin n → ℕ) → ℝ := fun β =>
    Real.exp (-t * ((2 * multiIndexLen β + n : ℕ) : ℝ) * |lam|)
  have hd0 (β : Fin n → ℕ) : 0 ≤ d β := (Real.exp_pos _).le
  have hd1 (β : Fin n → ℕ) : d β ≤ 1 := by
    dsimp only [d]
    rw [← Real.exp_zero]
    apply Real.exp_le_exp.mpr
    rw [neg_mul, neg_mul]
    exact neg_nonpos.mpr (mul_nonneg (mul_nonneg ht (Nat.cast_nonneg _)) (abs_nonneg lam))
  have hb : hermiteFunLp n |lam| α = b α := (congrFun (coe_hermiteBasis n |lam| _) α).symm
  rw [hb, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
  change b.repr.symm (diagScaleLp d hd0 hd1 (b.repr (b α))) = _
  rw [b.repr_self]
  have hdiag : diagScaleLp d hd0 hd1 (lp.single 2 α 1) =
      (d α : ℂ) • lp.single 2 α 1 := by
    ext β
    dsimp only [diagScaleLp]
    simp only [LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk, lp.coeFn_smul,
      Pi.smul_apply, smul_eq_mul, lp.single_apply, Pi.single_apply]
    split_ifs with hβα
    · subst hβα; simp
    · simp
  rw [hdiag, map_smul, b.repr_symm_single]

theorem expNegTHarmite_opNorm_le (n : ℕ) (lam t : ℝ) :
    ‖expNegTHarmite n lam t‖ ≤ 1 := by
  unfold expNegTHarmite
  split_ifs with h
  · let d : (Fin n → ℕ) → ℝ := fun α =>
      Real.exp (-t * ((2 * multiIndexLen α + n : ℕ) : ℝ) * |lam|)
    have hd0 (α : Fin n → ℕ) : 0 ≤ d α := (Real.exp_pos _).le
    have hd1 (α : Fin n → ℕ) : d α ≤ 1 := by
      dsimp only [d]
      rw [← Real.exp_zero]
      apply Real.exp_le_exp.mpr
      rw [neg_mul, neg_mul]
      exact neg_nonpos.mpr (mul_nonneg (mul_nonneg h.2 (Nat.cast_nonneg _)) (abs_nonneg lam))
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    have h1 : ‖(hermiteBasis n |lam|
        (abs_ne_zero.mpr h.1)).repr.symm.toContinuousLinearEquiv.toContinuousLinearMap‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun φ => ?_
      simp
    have h2 : ‖(diagScaleLp d hd0 hd1).comp (hermiteBasis n |lam|
        (abs_ne_zero.mpr h.1)).repr.toContinuousLinearEquiv.toContinuousLinearMap‖ ≤ 1 := by
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
      have hd : ‖diagScaleLp d hd0 hd1‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _
      have hr : ‖(hermiteBasis n |lam|
          (abs_ne_zero.mpr h.1)).repr.toContinuousLinearEquiv.toContinuousLinearMap‖ ≤ 1 := by
        refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun φ => ?_
        simp
      nlinarith [norm_nonneg (diagScaleLp d hd0 hd1)]
    calc _ ≤ 1 * 1 := mul_le_mul h1 h2 (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  · simp

theorem expNegTHarmite_inner {n : ℕ} {lam t : ℝ} (hlam : lam ≠ 0) (ht : 0 ≤ t)
    (φ ψ : L2Rn n) :
    ⟪φ, expNegTHarmite n lam t ψ⟫_ℂ =
      ∑' α : Fin n → ℕ,
        (Real.exp (-t * ((2 * multiIndexLen α + n : ℕ) : ℝ) * |lam|) : ℂ) *
          ⟪φ, hermiteFunLp n |lam| α⟫_ℂ * ⟪hermiteFunLp n |lam| α, ψ⟫_ℂ := by
  unfold expNegTHarmite
  have h : lam ≠ 0 ∧ 0 ≤ t := ⟨hlam, ht⟩
  rw [dite_eq_left_of_eq_true (eq_true h)]
  let b := hermiteBasis n |lam| (abs_ne_zero.mpr hlam)
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
  change ⟪φ, b.repr.symm (diagScaleLp
      (fun α => Real.exp (-t * ((2 * multiIndexLen α + n : ℕ) : ℝ) * |lam|))
      _ _ (b.repr ψ))⟫_ℂ = _
  rw [← b.repr.inner_map_map, b.repr.apply_symm_apply, lp.inner_eq_tsum]
  refine tsum_congr fun α => ?_
  change ⟪b.repr φ α, (Real.exp (-t * ((2 * multiIndexLen α + n : ℕ) : ℝ) * |lam|) : ℂ) *
      b.repr ψ α⟫_ℂ = _
  rw [RCLike.inner_apply, b.repr_apply_apply, b.repr_apply_apply, coe_hermiteBasis]
  have hconj : starRingEnd ℂ ⟪hermiteFunLp n |lam| α, φ⟫_ℂ = ⟪φ, hermiteFunLp n |lam| α⟫_ℂ :=
    inner_conj_symm _ _
  rw [hconj]
  ring

private lemma tsum_fin_prod_complex : ∀ {n : ℕ} (g : Fin n → ℕ → ℂ),
    (∀ j, Summable fun k => ‖g j k‖) →
    (Summable fun α : Fin n → ℕ => ‖∏ j : Fin n, g j (α j)‖) ∧
      (∑' α : Fin n → ℕ, ∏ j : Fin n, g j (α j)) = ∏ j : Fin n, ∑' k : ℕ, g j k
  | 0, _, _ => ⟨(hasSum_fintype _).summable, by simp⟩
  | n + 1, g, hg => by
    have ih := tsum_fin_prod_complex (fun j : Fin n => g j.succ) (fun j => hg j.succ)
    let e : (Fin (n + 1) → ℕ) ≃ ℕ × (Fin n → ℕ) :=
      { toFun := fun α => (α 0, fun j => α j.succ)
        invFun := fun p => Fin.cons p.1 p.2
        left_inv := fun α => Fin.cons_self_tail α
        right_inv := fun p => Prod.ext rfl (by ext j; simp) }
    have hcomp : (fun p : ℕ × (Fin n → ℕ) => ∏ j : Fin (n + 1), g j (e.symm p j)) =
        fun p => g 0 p.1 * ∏ j : Fin n, g j.succ (p.2 j) := by
      ext ⟨k, β⟩
      exact Fin.prod_univ_succ (fun j => g j ((Fin.cons k β : Fin (n + 1) → ℕ) j))
    have hnorm_sum : Summable (fun p : ℕ × (Fin n → ℕ) =>
        ‖g 0 p.1 * ∏ j : Fin n, g j.succ (p.2 j)‖) := by
      have h0 : Summable (fun k : ℕ => ‖‖g 0 k‖‖) := by simpa using hg 0
      have h1 : Summable (fun β : Fin n → ℕ => ‖‖∏ j : Fin n, g j.succ (β j)‖‖) := by
        simpa using ih.1
      have hm := summable_mul_of_summable_norm h0 h1
      simpa only [norm_mul] using hm
    refine ⟨?_, ?_⟩
    · rw [← e.symm.summable_iff]
      have hnorm_eq : (fun p : ℕ × (Fin n → ℕ) => ‖∏ j : Fin (n + 1), g j (e.symm p j)‖) =
          fun p => ‖g 0 p.1 * ∏ j : Fin n, g j.succ (p.2 j)‖ := by
        ext p; rw [congrFun hcomp p]
      change Summable (fun p : ℕ × (Fin n → ℕ) => ‖∏ j : Fin (n + 1), g j (e.symm p j)‖)
      rw [hnorm_eq]
      exact hnorm_sum
    · rw [← e.symm.tsum_eq]
      simp only [hcomp]
      rw [← tsum_mul_tsum_of_summable_norm (hg 0) ih.1, ih.2, Fin.prod_univ_succ]

private lemma coherent_weyl_heat_1d {r : ℝ} (hr : 0 < r) (u v : ℝ) :
    ∫ w : ℂ,
      (4 * Real.pi : ℂ)⁻¹ * ((Real.sinh r : ℝ) : ℂ)⁻¹ *
        Complex.exp (-(Real.cosh r / Real.sinh r / 4 : ℝ) * (‖w‖ ^ 2 : ℝ)) *
        Complex.exp (Complex.I * (((u + v) / 2 * w.im : ℝ) : ℂ)) *
        Complex.exp (-((‖w - (u : ℂ) + (v : ℂ)‖ ^ 2 / 4 : ℝ) : ℂ)) =
      (Real.exp (-r) : ℂ) *
        Complex.exp (-((u ^ 2 + v ^ 2) / 4 : ℝ)) *
        Complex.exp (((Real.exp (-2 * r) * u * v / 2 : ℝ) : ℂ)) := by
  let cothR : ℝ := Real.cosh r / Real.sinh r
  let A : ℝ := (cothR + 1) / 4
  have hsh_pos : 0 < Real.sinh r := Real.sinh_pos_iff.mpr hr
  have hch_pos : 0 < Real.cosh r := Real.cosh_pos r
  have hcoth_pos : 0 < cothR := div_pos hch_pos hsh_pos
  have hA_pos : 0 < A := by dsimp only [A]; linarith
  have hA_exp : A = Real.exp r / (4 * Real.sinh r) := by
    dsimp only [A, cothR]
    rw [Real.cosh_eq, Real.sinh_eq]
    have hpos : Real.exp r - Real.exp (-r) ≠ 0 := by linarith [Real.sinh_eq r ▸ hsh_pos]
    field_simp [hpos]
    ring
  let fx : ℝ → ℂ := fun x =>
    Complex.exp (-(A : ℂ) * (x : ℂ) ^ 2 + (((u - v) / 2 : ℝ) : ℂ) * (x : ℂ) -
      (((u - v) ^ 2 / 4 : ℝ) : ℂ))
  let fy : ℝ → ℂ := fun y =>
    Complex.exp (-(A : ℂ) * (y : ℂ) ^ 2 + (Complex.I * (((u + v) / 2 : ℝ) : ℂ)) * (y : ℂ))
  have hsplit : ∀ x y : ℝ,
      Complex.exp (-(Real.cosh r / Real.sinh r / 4 : ℝ) *
          (‖(x : ℂ) + (y : ℂ) * Complex.I‖ ^ 2 : ℝ)) *
          Complex.exp (Complex.I *
            (((u + v) / 2 * ((x : ℂ) + (y : ℂ) * Complex.I).im : ℝ) : ℂ)) *
          Complex.exp (-((‖(x : ℂ) + (y : ℂ) * Complex.I - (u : ℂ) + (v : ℂ)‖ ^ 2 / 4 :
            ℝ) : ℂ)) =
        fx x * fy y := by
    intro x y
    dsimp only [fx, fy]
    rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    have h1 : ‖(x : ℂ) + (y : ℂ) * Complex.I‖ ^ 2 = x ^ 2 + y ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp [Complex.add_re, Complex.add_im, sq]
    have h2 : ((x : ℂ) + (y : ℂ) * Complex.I).im = y := by simp
    have h3 : ‖(x : ℂ) + (y : ℂ) * Complex.I - (u : ℂ) + (v : ℂ)‖ ^ 2 =
        (x - u + v) ^ 2 + y ^ 2 := by
      have hre : ((x : ℂ) + (y : ℂ) * Complex.I - (u : ℂ) + (v : ℂ)).re = x - u + v := by simp
      have him : ((x : ℂ) + (y : ℂ) * Complex.I - (u : ℂ) + (v : ℂ)).im = y := by simp
      rw [Complex.sq_norm, Complex.normSq_apply, hre, him, sq, sq]
    rw [h1, h2, h3]
    dsimp only [A, cothR]
    push_cast
    ring
  have hmp := Complex.volume_preserving_equiv_real_prod
  have hcomp : ∫ w : ℂ,
      (4 * Real.pi : ℂ)⁻¹ * ((Real.sinh r : ℝ) : ℂ)⁻¹ *
        Complex.exp (-(Real.cosh r / Real.sinh r / 4 : ℝ) * (‖w‖ ^ 2 : ℝ)) *
        Complex.exp (Complex.I * (((u + v) / 2 * w.im : ℝ) : ℂ)) *
        Complex.exp (-((‖w - (u : ℂ) + (v : ℂ)‖ ^ 2 / 4 : ℝ) : ℂ)) =
      (4 * Real.pi : ℂ)⁻¹ * ((Real.sinh r : ℝ) : ℂ)⁻¹ *
        ((∫ x : ℝ, fx x) * (∫ y : ℝ, fy y)) := by
    rw [← hmp.symm.integral_comp']
    have hcongr : (fun q : ℝ × ℝ =>
        (4 * Real.pi : ℂ)⁻¹ * ((Real.sinh r : ℝ) : ℂ)⁻¹ *
          Complex.exp (-(Real.cosh r / Real.sinh r / 4 : ℝ) *
            (‖(Complex.measurableEquivRealProd.symm q)‖ ^ 2 : ℝ)) *
          Complex.exp (Complex.I *
            (((u + v) / 2 * (Complex.measurableEquivRealProd.symm q).im : ℝ) : ℂ)) *
          Complex.exp (-((‖Complex.measurableEquivRealProd.symm q - (u : ℂ) + (v : ℂ)‖ ^ 2 / 4 :
            ℝ) : ℂ))) =
        fun q : ℝ × ℝ =>
          (4 * Real.pi : ℂ)⁻¹ * ((Real.sinh r : ℝ) : ℂ)⁻¹ * (fx q.1 * fy q.2) := by
      ext ⟨x, y⟩
      have hsym : Complex.measurableEquivRealProd.symm (x, y) = (x : ℂ) + (y : ℂ) * Complex.I :=
        Complex.ext (by simp) (by simp)
      rw [hsym, mul_assoc ((4 * Real.pi : ℂ)⁻¹ * ((Real.sinh r : ℝ) : ℂ)⁻¹),
        mul_assoc ((4 * Real.pi : ℂ)⁻¹ * ((Real.sinh r : ℝ) : ℂ)⁻¹)]
      congr 1
      exact hsplit x y
    rw [hcongr, integral_const_mul]
    congr 1
    exact integral_prod_mul fx fy
  rw [hcomp]
  have hb_re : (-(A : ℂ)).re < 0 := by simp [hA_pos]
  have hx_int : ∫ x : ℝ, fx x =
      (Real.pi / (A : ℂ)) ^ (1 / 2 : ℂ) *
        Complex.exp (-(((u - v) ^ 2 / 4 : ℝ) : ℂ) -
          ((((u - v) / 2 : ℝ) : ℂ)) ^ 2 / (4 * -(A : ℂ))) := by
    have hfx : fx = fun x : ℝ =>
        Complex.exp (-(A : ℂ) * (x : ℂ) ^ 2 + (((u - v) / 2 : ℝ) : ℂ) * (x : ℂ) +
          (-(((u - v) ^ 2 / 4 : ℝ) : ℂ))) := by
      ext x; dsimp only [fx]; ring_nf
    rw [hfx, integral_cexp_quadratic hb_re _ _, neg_neg]
  have hy_int : ∫ y : ℝ, fy y =
      (Real.pi / (A : ℂ)) ^ (1 / 2 : ℂ) *
        Complex.exp (0 - (Complex.I * (((u + v) / 2 : ℝ) : ℂ)) ^ 2 / (4 * -(A : ℂ))) := by
    have hfy : fy = fun y : ℝ =>
        Complex.exp (-(A : ℂ) * (y : ℂ) ^ 2 +
          (Complex.I * (((u + v) / 2 : ℝ) : ℂ)) * (y : ℂ) + 0) := by
      ext y; dsimp only [fy]; ring_nf
    rw [hfy, integral_cexp_quadratic hb_re _ _, neg_neg]
  rw [hx_int, hy_int]
  have hpiA_ne : (Real.pi / (A : ℂ)) ≠ 0 := by
    exact_mod_cast (div_pos Real.pi_pos hA_pos).ne'
  have hcpow : (Real.pi / (A : ℂ)) ^ (1 / 2 : ℂ) * (Real.pi / (A : ℂ)) ^ (1 / 2 : ℂ) =
      Real.pi / (A : ℂ) := by
    rw [← Complex.cpow_add _ _ hpiA_ne]
    norm_num
  have hpre : (4 * Real.pi : ℂ)⁻¹ * ((Real.sinh r : ℝ) : ℂ)⁻¹ * (Real.pi / (A : ℂ)) =
      (Real.exp (-r) : ℂ) := by
    rw [hA_exp, Real.exp_neg]
    push_cast
    have hexp_ne : (Real.exp r : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos r).ne'
    have hsh_ne : Complex.sinh (r : ℂ) ≠ 0 := by
      rw [← Complex.ofReal_sinh]
      exact_mod_cast hsh_pos.ne'
    have hpi_ne : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    field_simp [hexp_ne, hsh_ne, hpi_ne]
  calc (4 * Real.pi : ℂ)⁻¹ * ((Real.sinh r : ℝ) : ℂ)⁻¹ *
        (((Real.pi / (A : ℂ)) ^ (1 / 2 : ℂ) *
          Complex.exp (-(((u - v) ^ 2 / 4 : ℝ) : ℂ) -
            ((((u - v) / 2 : ℝ) : ℂ)) ^ 2 / (4 * -(A : ℂ)))) *
         ((Real.pi / (A : ℂ)) ^ (1 / 2 : ℂ) *
          Complex.exp (0 - (Complex.I * (((u + v) / 2 : ℝ) : ℂ)) ^ 2 / (4 * -(A : ℂ)))))
      = ((4 * Real.pi : ℂ)⁻¹ * ((Real.sinh r : ℝ) : ℂ)⁻¹ *
          ((Real.pi / (A : ℂ)) ^ (1 / 2 : ℂ) * (Real.pi / (A : ℂ)) ^ (1 / 2 : ℂ))) *
          (Complex.exp (-(((u - v) ^ 2 / 4 : ℝ) : ℂ) -
            ((((u - v) / 2 : ℝ) : ℂ)) ^ 2 / (4 * -(A : ℂ))) *
           Complex.exp (0 - (Complex.I * (((u + v) / 2 : ℝ) : ℂ)) ^ 2 / (4 * -(A : ℂ)))) := by ring
    _ = ((4 * Real.pi : ℂ)⁻¹ * ((Real.sinh r : ℝ) : ℂ)⁻¹ *
          ((Real.pi / (A : ℂ)) ^ (1 / 2 : ℂ) * (Real.pi / (A : ℂ)) ^ (1 / 2 : ℂ))) *
          Complex.exp (-(((u - v) ^ 2 / 4 : ℝ) : ℂ) -
            ((((u - v) / 2 : ℝ) : ℂ)) ^ 2 / (4 * -(A : ℂ)) +
            (0 - (Complex.I * (((u + v) / 2 : ℝ) : ℂ)) ^ 2 / (4 * -(A : ℂ)))) := by
          rw [← Complex.exp_add]
    _ = (Real.exp (-r) : ℂ) *
          Complex.exp (-((u ^ 2 + v ^ 2) / 4 : ℝ) + ((Real.exp (-2 * r) * u * v / 2 : ℝ) : ℂ)) := by
          rw [hcpow, hpre]
          congr 2
          rw [hA_exp, Real.sinh_eq]
          have h2r : Real.exp (-2 * r) = (Real.exp r)⁻¹ ^ 2 := by
            rw [← Real.exp_neg, ← Real.exp_nat_mul]; congr 1; ring
          have hneg_r : Real.exp (-r) = (Real.exp r)⁻¹ := Real.exp_neg r
          rw [h2r, hneg_r]
          have hexp_ne : (Real.exp r : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos r).ne'
          have hsh_ne : (Real.exp r : ℂ) - (Real.exp r : ℂ)⁻¹ ≠ 0 := by
            have hne : Real.exp r - (Real.exp r)⁻¹ ≠ 0 := by
              rw [← hneg_r]
              linarith [Real.sinh_eq r ▸ hsh_pos]
            exact_mod_cast hne
          push_cast
          field_simp [hexp_ne, hsh_ne]
          rw [Complex.I_sq]
          ring
    _ = (Real.exp (-r) : ℂ) * Complex.exp (-((u ^ 2 + v ^ 2) / 4 : ℝ)) *
          Complex.exp (((Real.exp (-2 * r) * u * v / 2 : ℝ) : ℂ)) := by
          rw [Complex.exp_add]; ring

private lemma weylTransform_heatKernelCentral_unit {n : ℕ} {r : ℝ} (hr : 0 < r) :
    weylTransform n 1 (heatKernelCentral n r 1) = expNegTHarmite n 1 r := by
  let A := weylTransform n 1 (heatKernelCentral n r 1)
  let B := expNegTHarmite n 1 r
  have hInt : Integrable (heatKernelCentral n r 1) (volume : Measure (Fin n → ℂ)) :=
    integrable_heatKernelCentral n hr 1
  have hmatch : ∀ u v : Fin n → ℝ,
      ⟪schrodingerRep n 1 ⟨fun j => (u j : ℂ), 0⟩ (hermiteFunLp n 1 0),
        A (schrodingerRep n 1 ⟨fun j => (v j : ℂ), 0⟩ (hermiteFunLp n 1 0))⟫_ℂ =
      ⟪schrodingerRep n 1 ⟨fun j => (u j : ℂ), 0⟩ (hermiteFunLp n 1 0),
        B (schrodingerRep n 1 ⟨fun j => (v j : ℂ), 0⟩ (hermiteFunLp n 1 0))⟫_ℂ := by
    intro u v
    let uc : Fin n → ℂ := fun j => (u j : ℂ)
    let vc : Fin n → ℂ := fun j => (v j : ℂ)
    let φu := schrodingerRep n 1 ⟨uc, 0⟩ (hermiteFunLp n 1 0)
    let φv := schrodingerRep n 1 ⟨vc, 0⟩ (hermiteFunLp n 1 0)
    have hL : ⟪φu, A φv⟫_ℂ =
        (Real.exp (-r) : ℂ) ^ n *
          Complex.exp (-(((heisenbergNormSq uc + heisenbergNormSq vc) / 4 : ℝ) : ℂ)) *
          ∏ j : Fin n, Complex.exp (((Real.exp (-2 * r) * u j * v j / 2 : ℝ) : ℂ)) := by
      dsimp only [A]
      rw [inner_weylTransform hInt φu φv]
      have hker (z : Fin n → ℂ) :
          ⟪φu, schrodingerRep n 1 ⟨z, 0⟩ φv⟫_ℂ =
            Complex.exp (Complex.I * (((∑ j : Fin n, (u j + v j) / 2 * (z j).im : ℝ) : ℂ))) *
              Complex.exp (-((heisenbergNormSq (fun j => z j - uc j + vc j) / 4 : ℝ) : ℂ)) := by
        dsimp only [φu, φv]
        rw [schrodingerRep_inner, ← ContinuousLinearMap.comp_apply, ← schrodingerRep_mul,
          ← ContinuousLinearMap.comp_apply, ← schrodingerRep_mul]
        have hp : (⟨uc, 0⟩ : HeisenbergGroup n)⁻¹ * ⟨z, 0⟩ * ⟨vc, 0⟩ =
            ⟨fun j => z j - uc j + vc j, ∑ j : Fin n, (u j + v j) / 2 * (z j).im⟩ := by
          ext j
          · simp [uc, vc]; ring
          · simp only [HeisenbergGroup.mul_s, HeisenbergGroup.inv_z, HeisenbergGroup.inv_s,
              HeisenbergGroup.mul_z, neg_zero, add_zero, zero_add]
            have hs1 : heisenbergSymplectic (-uc) z = ∑ j : Fin n, u j * (z j).im := by
              simp only [heisenbergSymplectic_eq, Pi.neg_apply, uc]
              refine Finset.sum_congr rfl fun j _ => ?_
              simp [Complex.mul_im]
            have hs2 : heisenbergSymplectic (-uc + z) vc = ∑ j : Fin n, v j * (z j).im := by
              simp only [heisenbergSymplectic_eq, Pi.add_apply, Pi.neg_apply, uc, vc]
              refine Finset.sum_congr rfl fun j _ => ?_
              simp [Complex.mul_im, mul_comm]
            rw [hs1, hs2, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun j _ => by ring
        rw [hp, inner_vacuum_coherent]
      have hcongr : (fun z : Fin n → ℂ =>
          heatKernelCentral n r 1 z * ⟪φu, schrodingerRep n 1 ⟨z, 0⟩ φv⟫_ℂ) =
          fun z : Fin n → ℂ => ∏ j : Fin n,
            ((4 * Real.pi : ℂ)⁻¹ * ((Real.sinh r : ℝ) : ℂ)⁻¹ *
              Complex.exp (-(Real.cosh r / Real.sinh r / 4 : ℝ) * (‖z j‖ ^ 2 : ℝ)) *
              Complex.exp (Complex.I * (((u j + v j) / 2 * (z j).im : ℝ) : ℂ)) *
              Complex.exp (-((‖z j - uc j + vc j‖ ^ 2 / 4 : ℝ) : ℂ))) := by
        ext z
        rw [hker z, heatKernelCentral_def]
        have h1 : (1 : ℝ) ≠ 0 := one_ne_zero
        simp only [h1, ↓reduceIte, Complex.ofReal_one, one_mul, mul_one, one_div]
        have hsh_c : Complex.sinh (r : ℂ) = ((Real.sinh r : ℝ) : ℂ) := by
          rw [← Complex.ofReal_sinh]
        have hch_c : Complex.cosh (r : ℂ) = ((Real.cosh r : ℝ) : ℂ) := by
          rw [← Complex.ofReal_cosh]
        rw [hsh_c, hch_c]
        have hsum1 : -(4⁻¹ : ℂ) * (((Real.cosh r : ℝ) : ℂ) / ((Real.sinh r : ℝ) : ℂ)) *
            (heisenbergNormSq z : ℂ) =
            ∑ j : Fin n, ((-(Real.cosh r / Real.sinh r / 4 : ℝ) * (‖z j‖ ^ 2 : ℝ) : ℝ) : ℂ) := by
          rw [heisenbergNormSq_eq]
          push_cast
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring
        have hsum2 : Complex.I * ((∑ j : Fin n, (u j + v j) / 2 * (z j).im : ℝ) : ℂ) =
            ∑ j : Fin n, Complex.I * (((u j + v j) / 2 * (z j).im : ℝ) : ℂ) := by
          push_cast; rw [Finset.mul_sum]
        have hsum3 : -((heisenbergNormSq (fun j => z j - uc j + vc j) / 4 : ℝ) : ℂ) =
            ∑ j : Fin n, -((‖z j - uc j + vc j‖ ^ 2 / 4 : ℝ) : ℂ) := by
          rw [heisenbergNormSq_eq]
          push_cast
          rw [Finset.sum_div, Finset.sum_neg_distrib]
        have hp1 : ((4 * Real.pi : ℂ)⁻¹) ^ n = ∏ _ : Fin n, (4 * Real.pi : ℂ)⁻¹ := by simp
        have hp2 : (((Real.sinh r : ℝ) : ℂ)⁻¹) ^ n =
            ∏ _ : Fin n, ((Real.sinh r : ℝ) : ℂ)⁻¹ := by simp
        rw [hsum1, hsum2, hsum3, Complex.exp_sum, Complex.exp_sum, Complex.exp_sum,
          hp1, hp2, ← Finset.prod_mul_distrib,
          ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun j _ => by push_cast; ring
      rw [integral_congr_ae (.of_forall fun z => congrFun hcongr z),
        integral_fintype_prod_volume_eq_prod (f := fun j (w : ℂ) =>
          (4 * Real.pi : ℂ)⁻¹ * ((Real.sinh r : ℝ) : ℂ)⁻¹ *
            Complex.exp (-(Real.cosh r / Real.sinh r / 4 : ℝ) * (‖w‖ ^ 2 : ℝ)) *
            Complex.exp (Complex.I * (((u j + v j) / 2 * w.im : ℝ) : ℂ)) *
            Complex.exp (-((‖w - uc j + vc j‖ ^ 2 / 4 : ℝ) : ℂ)))]
      have h1d : ∀ j : Fin n,
          (∫ w : ℂ, (4 * Real.pi : ℂ)⁻¹ * ((Real.sinh r : ℝ) : ℂ)⁻¹ *
            Complex.exp (-(Real.cosh r / Real.sinh r / 4 : ℝ) * (‖w‖ ^ 2 : ℝ)) *
            Complex.exp (Complex.I * (((u j + v j) / 2 * w.im : ℝ) : ℂ)) *
            Complex.exp (-((‖w - uc j + vc j‖ ^ 2 / 4 : ℝ) : ℂ))) =
          (Real.exp (-r) : ℂ) *
            Complex.exp (-((u j ^ 2 + v j ^ 2) / 4 : ℝ)) *
            Complex.exp (((Real.exp (-2 * r) * u j * v j / 2 : ℝ) : ℂ)) :=
        fun j => coherent_weyl_heat_1d hr (u j) (v j)
      simp_rw [h1d, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin, ← Complex.exp_sum]
      have hnorm_uv : ∑ j : Fin n, (-((u j ^ 2 + v j ^ 2) / 4 : ℝ) : ℂ) =
          -(((heisenbergNormSq uc + heisenbergNormSq vc) / 4 : ℝ) : ℂ) := by
        rw [heisenbergNormSq_eq, heisenbergNormSq_eq]
        have hu_norm : ∀ j : Fin n, ‖uc j‖ ^ 2 = u j ^ 2 := fun j => by
          simp [uc, sq_abs]
        have hv_norm : ∀ j : Fin n, ‖vc j‖ ^ 2 = v j ^ 2 := fun j => by
          simp [vc, sq_abs]
        simp_rw [hu_norm, hv_norm]
        push_cast
        rw [Finset.sum_neg_distrib, ← Finset.sum_div, Finset.sum_add_distrib]
      rw [hnorm_uv]
    have hR : ⟪φu, B φv⟫_ℂ =
        (Real.exp (-r) : ℂ) ^ n *
          Complex.exp (-(((heisenbergNormSq uc + heisenbergNormSq vc) / 4 : ℝ) : ℂ)) *
          ∏ j : Fin n, Complex.exp (((Real.exp (-2 * r) * u j * v j / 2 : ℝ) : ℂ)) := by
      dsimp only [B]
      rw [expNegTHarmite_inner one_ne_zero hr.le φu φv]
      simp only [abs_one, mul_one]
      have hterm (α : Fin n → ℕ) :
          (Real.exp (-r * ((2 * multiIndexLen α + n : ℕ) : ℝ)) : ℂ) *
              ⟪φu, hermiteFunLp n 1 α⟫_ℂ * ⟪hermiteFunLp n 1 α, φv⟫_ℂ =
            (Real.exp (-r) : ℂ) ^ n *
              Complex.exp (-(((heisenbergNormSq uc + heisenbergNormSq vc) / 4 : ℝ) : ℂ)) *
              ∏ j : Fin n, (((Real.exp (-2 * r) * u j * v j / 2 : ℝ) : ℂ) ^ (α j) /
                ((α j).factorial : ℂ)) := by
        dsimp only [φu, φv]
        rw [inner_coherent_hermite uc α, inner_hermite_coherent vc α]
        have huc_conj : ∀ j : Fin n, starRingEnd ℂ (uc j) = (u j : ℂ) := fun j => by
          simp [uc, Complex.conj_ofReal]
        have hexp_len : (Real.exp (-r * ((2 * multiIndexLen α + n : ℕ) : ℝ)) : ℂ) =
            (Real.exp (-r) : ℂ) ^ n *
              ∏ j : Fin n, ((Real.exp (-2 * r) : ℝ) : ℂ) ^ (α j) := by
          have hreal : Real.exp (-r * ((2 * multiIndexLen α + n : ℕ) : ℝ)) =
              Real.exp (-r) ^ n * ∏ j : Fin n, (Real.exp (-2 * r)) ^ (α j) := by
            rw [multiIndexLen_eq]
            push_cast
            have harg : -r * (2 * ∑ j : Fin n, (α j : ℝ) + (n : ℝ)) =
                (n : ℝ) * -r + ∑ j : Fin n, (α j : ℝ) * (-2 * r) := by
              rw [mul_add, Finset.mul_sum, add_comm]
              refine congrArg₂ (· + ·) (by ring) ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ => by ring
            rw [harg, Real.exp_add, Real.exp_nat_mul, Real.exp_sum]
            congr 1
            refine Finset.prod_congr rfl fun j _ => by rw [Real.exp_nat_mul]
          rw [hreal]
          push_cast
          rfl
        rw [hexp_len]
        have hprod_id :
            (∏ j : Fin n, (-Complex.I * starRingEnd ℂ (uc j) / (Real.sqrt 2 : ℂ)) ^ (α j) /
                (Real.sqrt ((α j).factorial : ℝ) : ℂ)) *
              (∏ j : Fin n, (Complex.I * vc j / (Real.sqrt 2 : ℂ)) ^ (α j) /
                (Real.sqrt ((α j).factorial : ℝ) : ℂ)) =
              ∏ j : Fin n, (((u j * v j / 2 : ℝ) : ℂ) ^ (α j) / ((α j).factorial : ℂ)) := by
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun j _ => ?_
          rw [huc_conj j]
          have hsq2 : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
            rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]; norm_num
          have hsqf : (Real.sqrt ((α j).factorial : ℝ) : ℂ) *
              (Real.sqrt ((α j).factorial : ℝ) : ℂ) = ((α j).factorial : ℂ) := by
            rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _)]; push_cast; rfl
          have hpow : (-Complex.I * (u j : ℂ) / (Real.sqrt 2 : ℂ)) ^ (α j) *
              (Complex.I * (v j : ℂ) / (Real.sqrt 2 : ℂ)) ^ (α j) =
              (((u j * v j / 2 : ℝ) : ℂ)) ^ (α j) := by
            rw [← mul_pow]
            congr 1
            have hII : (-Complex.I) * Complex.I = 1 := by rw [neg_mul, Complex.I_mul_I, neg_neg]
            calc (-Complex.I * (u j : ℂ) / (Real.sqrt 2 : ℂ)) *
                  (Complex.I * (v j : ℂ) / (Real.sqrt 2 : ℂ))
                = ((-Complex.I) * Complex.I) * ((u j : ℂ) * (v j : ℂ)) /
                    ((Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ)) := by ring
              _ = ((u j * v j / 2 : ℝ) : ℂ) := by rw [hII, hsq2]; push_cast; ring
          calc ((-Complex.I * (u j : ℂ) / (Real.sqrt 2 : ℂ)) ^ (α j) /
                (Real.sqrt ((α j).factorial : ℝ) : ℂ)) *
                ((Complex.I * vc j / (Real.sqrt 2 : ℂ)) ^ (α j) /
                  (Real.sqrt ((α j).factorial : ℝ) : ℂ))
              = ((-Complex.I * (u j : ℂ) / (Real.sqrt 2 : ℂ)) ^ (α j) *
                  (Complex.I * (v j : ℂ) / (Real.sqrt 2 : ℂ)) ^ (α j)) /
                  ((Real.sqrt ((α j).factorial : ℝ) : ℂ) *
                    (Real.sqrt ((α j).factorial : ℝ) : ℂ)) := by
                  dsimp only [vc]; ring
            _ = (((u j * v j / 2 : ℝ) : ℂ)) ^ (α j) / ((α j).factorial : ℂ) := by
                  rw [hpow, hsqf]
        have hcomb :
            ((Real.exp (-r) : ℂ) ^ n * ∏ j : Fin n, ((Real.exp (-2 * r) : ℝ) : ℂ) ^ (α j)) *
              (Complex.exp (-((heisenbergNormSq uc / 4 : ℝ) : ℂ)) *
                ∏ j : Fin n, (-Complex.I * starRingEnd ℂ (uc j) / (Real.sqrt 2 : ℂ)) ^ (α j) /
                  (Real.sqrt ((α j).factorial : ℝ) : ℂ)) *
              (Complex.exp (-((heisenbergNormSq vc / 4 : ℝ) : ℂ)) *
                ∏ j : Fin n, (Complex.I * vc j / (Real.sqrt 2 : ℂ)) ^ (α j) /
                  (Real.sqrt ((α j).factorial : ℝ) : ℂ)) =
            (Real.exp (-r) : ℂ) ^ n *
              Complex.exp (-(((heisenbergNormSq uc + heisenbergNormSq vc) / 4 : ℝ) : ℂ)) *
              ((∏ j : Fin n, ((Real.exp (-2 * r) : ℝ) : ℂ) ^ (α j)) *
                ∏ j : Fin n, (((u j * v j / 2 : ℝ) : ℂ) ^ (α j) / ((α j).factorial : ℂ))) := by
          rw [← hprod_id]
          have hexp_uv : Complex.exp (-((heisenbergNormSq uc / 4 : ℝ) : ℂ)) *
              Complex.exp (-((heisenbergNormSq vc / 4 : ℝ) : ℂ)) =
              Complex.exp (-(((heisenbergNormSq uc + heisenbergNormSq vc) / 4 : ℝ) : ℂ)) := by
            rw [← Complex.exp_add]
            congr 1
            push_cast
            ring
          calc _ = ((Real.exp (-r) : ℂ) ^ n *
                (Complex.exp (-((heisenbergNormSq uc / 4 : ℝ) : ℂ)) *
                  Complex.exp (-((heisenbergNormSq vc / 4 : ℝ) : ℂ)))) *
                ((∏ j : Fin n, ((Real.exp (-2 * r) : ℝ) : ℂ) ^ (α j)) *
                  ((∏ j : Fin n, (-Complex.I * starRingEnd ℂ (uc j) / (Real.sqrt 2 : ℂ)) ^ (α j) /
                      (Real.sqrt ((α j).factorial : ℝ) : ℂ)) *
                    (∏ j : Fin n, (Complex.I * vc j / (Real.sqrt 2 : ℂ)) ^ (α j) /
                      (Real.sqrt ((α j).factorial : ℝ) : ℂ)))) := by ring
            _ = _ := by rw [hexp_uv]
        rw [hcomb, ← Finset.prod_mul_distrib]
        congr 1
        refine Finset.prod_congr rfl fun j _ => ?_
        rw [← mul_div_assoc, ← mul_pow]
        push_cast
        congr 2
        ring
      simp_rw [hterm, tsum_mul_left]
      congr 1
      let g : Fin n → ℕ → ℂ := fun j k =>
        ((Real.exp (-2 * r) * u j * v j / 2 : ℝ) : ℂ) ^ k / (k.factorial : ℂ)
      have hg (j : Fin n) : Summable (fun k => ‖g j k‖) := by
        dsimp only [g]
        have hnorm : (fun k : ℕ =>
            ‖((Real.exp (-2 * r) * u j * v j / 2 : ℝ) : ℂ) ^ k / (k.factorial : ℂ)‖) =
            fun k : ℕ =>
              ‖((Real.exp (-2 * r) * u j * v j / 2 : ℝ) : ℂ)‖ ^ k / (k.factorial : ℝ) := by
          ext k
          rw [norm_div, norm_pow, Complex.norm_natCast]
        rw [hnorm]
        exact Real.summable_pow_div_factorial _
      rw [(tsum_fin_prod_complex g hg).2]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [Complex.exp_eq_exp_ℂ]
      exact (congrFun NormedSpace.exp_eq_tsum_div _).symm
    exact hL.trans hR.symm
  have hAv_eq : ∀ v : Fin n → ℝ,
      A (schrodingerRep n 1 ⟨fun j => (v j : ℂ), 0⟩ (hermiteFunLp n 1 0)) =
        B (schrodingerRep n 1 ⟨fun j => (v j : ℂ), 0⟩ (hermiteFunLp n 1 0)) := by
    intro v
    apply sub_eq_zero.mp
    apply coherent_total
    intro u
    rw [inner_sub_right, hmatch u v, sub_self]
  have hA_sa : ∀ φ ψ : L2Rn n, ⟪φ, A ψ⟫_ℂ = ⟪A φ, ψ⟫_ℂ := by
    intro φ ψ
    dsimp only [A]
    rw [inner_weylTransform hInt φ ψ,
      ← inner_conj_symm (weylTransform n 1 (heatKernelCentral n r 1) φ) ψ,
      inner_weylTransform hInt ψ φ, ← integral_conj]
    conv_rhs => rw [← integral_neg_eq_self]
    refine integral_congr_ae (.of_forall fun z => ?_)
    dsimp only
    rw [map_mul, heatKernelCentral_conj, heatKernelCentral_neg_z, inner_conj_symm,
      schrodingerRep_inner]
    have hinv : (⟨-z, 0⟩ : HeisenbergGroup n)⁻¹ = ⟨z, 0⟩ := by
      ext j <;> simp
    rw [hinv]
  have hB_sa : ∀ φ ψ : L2Rn n, ⟪φ, B ψ⟫_ℂ = ⟪B φ, ψ⟫_ℂ := by
    intro φ ψ
    dsimp only [B]
    rw [expNegTHarmite_inner one_ne_zero hr.le φ ψ,
      ← inner_conj_symm (expNegTHarmite n 1 r φ) ψ,
      expNegTHarmite_inner one_ne_zero hr.le ψ φ,
      Complex.conj_tsum]
    refine tsum_congr fun α => ?_
    simp only [abs_one, mul_one, map_mul, Complex.conj_ofReal, inner_conj_symm]
    ring
  ext1 χ
  apply sub_eq_zero.mp
  apply coherent_total
  intro v
  rw [inner_sub_right, hA_sa, hB_sa, ← inner_sub_left, hAv_eq v, sub_self, inner_zero_left]

private def conjNeg1D : ℂ ≃ₗᵢ[ℝ] ℂ where
  toFun z := -starRingEnd ℂ z
  invFun z := -starRingEnd ℂ z
  left_inv z := by simp
  right_inv z := by simp
  map_add' z w := by simp; ring
  map_smul' r z := by simp [Complex.real_smul]
  norm_map' z := by simp

private lemma measurePreserving_conjNeg (n : ℕ) :
    MeasurePreserving (fun z : Fin n → ℂ => fun j => -starRingEnd ℂ (z j)) volume volume := by
  have h := MeasureTheory.volume_preserving_pi (fun _ : Fin n => conjNeg1D.measurePreserving)
  exact h

/-- Operator identity $\pi_\lambda(p_t^\lambda) = e^{-t H(\lambda)}$ (`main.tex:263`) for all
$\lambda \neq 0$ and $t > 0$. -/
theorem weylTransform_heatKernelCentral {n : ℕ} {t lam : ℝ} (ht : 0 < t) (hlam : lam ≠ 0) :
    weylTransform n lam (heatKernelCentral n t lam) = expNegTHarmite n lam t := by
  have hpos : ∀ {μ : ℝ}, 0 < μ →
      weylTransform n μ (heatKernelCentral n t μ) = expNegTHarmite n μ t := by
    intro μ hμ
    let U := dilationEquiv n hμ
    have hr : 0 < t * μ := mul_pos ht hμ
    have hInt_μ : Integrable (heatKernelCentral n t μ) (volume : Measure (Fin n → ℂ)) :=
      integrable_heatKernelCentral n ht μ
    have hInt_1 : Integrable (heatKernelCentral n (t * μ) 1) (volume : Measure (Fin n → ℂ)) :=
      integrable_heatKernelCentral n hr 1
    have hconj : (U.symm.toContinuousLinearEquiv.toContinuousLinearMap).comp
          ((weylTransform n μ (heatKernelCentral n t μ)).comp
            U.toContinuousLinearEquiv.toContinuousLinearMap) =
        weylTransform n 1 (heatKernelCentral n (t * μ) 1) := by
      ext1 φ
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
      change U.symm (weylTransform n μ (heatKernelCentral n t μ) (U φ)) =
        weylTransform n 1 (heatKernelCentral n (t * μ) 1) φ
      rw [weylTransform_apply hInt_μ, weylTransform_apply hInt_1]
      have hcomm : U.symm (∫ z : Fin n → ℂ,
          heatKernelCentral n t μ z • schrodingerRep n μ ⟨z, 0⟩ (U φ)) =
          ∫ z : Fin n → ℂ, heatKernelCentral n t μ z •
            U.symm (schrodingerRep n μ ⟨z, 0⟩ (U φ)) := by
        have hint : Integrable (fun z : Fin n → ℂ =>
            heatKernelCentral n t μ z • schrodingerRep n μ ⟨z, 0⟩ (U φ)) volume := by
          refine (hInt_μ.norm.mul_const ‖U φ‖).mono' ?_ (.of_forall fun z => ?_)
          · exact hInt_μ.aestronglyMeasurable.smul
              (continuous_schrodingerRep_z μ (U φ)).aestronglyMeasurable
          · rw [norm_smul]
            exact mul_le_mul_of_nonneg_left (schrodingerRep_norm_le μ ⟨z, 0⟩ (U φ)) (norm_nonneg _)
        have hcomm_clm :=
          U.symm.toContinuousLinearEquiv.toContinuousLinearMap.integral_comp_comm hint
        change (∫ z : Fin n → ℂ, U.symm (heatKernelCentral n t μ z •
            schrodingerRep n μ ⟨z, 0⟩ (U φ))) =
          U.symm (∫ z : Fin n → ℂ,
            heatKernelCentral n t μ z • schrodingerRep n μ ⟨z, 0⟩ (U φ)) at hcomm_clm
        rw [← hcomm_clm]
        refine integral_congr_ae (.of_forall fun z => ?_)
        dsimp only
        rw [map_smul]
      rw [hcomm]
      have hdil (z : Fin n → ℂ) :
          U.symm (schrodingerRep n μ ⟨z, 0⟩ (U φ)) =
            schrodingerRep n 1 ⟨fun j => (Real.sqrt μ : ℂ) * z j, 0⟩ φ :=
        dilationEquiv_schrodingerRep hμ z φ
      simp_rw [hdil]
      have hscale : ∫ z : Fin n → ℂ,
          heatKernelCentral n t μ z •
            schrodingerRep n 1 ⟨fun j => (Real.sqrt μ : ℂ) * z j, 0⟩ φ =
          ∫ w : Fin n → ℂ,
            heatKernelCentral n (t * μ) 1 w • schrodingerRep n 1 ⟨w, 0⟩ φ := by
        let s : ℝ := Real.sqrt μ
        have hs : 0 < s := Real.sqrt_pos.mpr hμ
        have hcomp := Measure.integral_comp_smul_of_nonneg
          (μ := (volume : Measure (Fin n → ℂ)))
          (fun w : Fin n → ℂ =>
            heatKernelCentral n (t * μ) 1 w • schrodingerRep n 1 ⟨w, 0⟩ φ)
          s (hR := hs.le)
        have hfin : Module.finrank ℝ (Fin n → ℂ) = 2 * n := by
          rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_fin,
            Complex.finrank_real_complex, smul_eq_mul]
          ring
        have hspow : s ^ (2 * n) = μ ^ n := by
          dsimp only [s]
          rw [pow_mul, Real.sq_sqrt hμ.le]
        rw [hfin, hspow] at hcomp
        have heq_f : (fun z : Fin n → ℂ =>
            heatKernelCentral n t μ z •
              schrodingerRep n 1 ⟨fun j => (Real.sqrt μ : ℂ) * z j, 0⟩ φ) =
            fun z : Fin n → ℂ =>
              (μ ^ n : ℝ) •
                (heatKernelCentral n (t * μ) 1 (s • z) •
                  schrodingerRep n 1 ⟨s • z, 0⟩ φ) := by
          ext z
          have hsz : s • z = fun j => (Real.sqrt μ : ℂ) * z j := by
            ext j; simp [s, Complex.real_smul]
          rw [hsz]
          have hcen : heatKernelCentral n t μ z =
              (μ ^ n : ℂ) * heatKernelCentral n (t * μ) 1 (fun j => (Real.sqrt μ : ℂ) * z j) := by
            rw [heatKernelCentral_def, heatKernelCentral_def]
            simp only [hμ.ne', one_ne_zero, ↓reduceIte, Complex.ofReal_one, one_mul]
            have hnorm_s : heisenbergNormSq (fun j => (Real.sqrt μ : ℂ) * z j) =
                μ * heisenbergNormSq z := by
              rw [heisenbergNormSq_eq, heisenbergNormSq_eq, Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
                Real.sq_sqrt hμ.le]
            rw [hnorm_s]
            have hmul_t : ((t * μ : ℝ) : ℂ) * 1 = (t : ℂ) * (μ : ℂ) := by push_cast; ring
            rw [hmul_t, div_pow, div_pow, one_pow]
            have hexp :
                Complex.exp (-(1 / 4 : ℂ) * ((μ : ℂ) * Complex.cosh ((t : ℂ) * (μ : ℂ)) /
                    Complex.sinh ((t : ℂ) * (μ : ℂ))) * (heisenbergNormSq z : ℂ)) =
                  Complex.exp (-(1 / 4 : ℂ) * (1 * Complex.cosh ((t : ℂ) * (μ : ℂ)) /
                    Complex.sinh ((t : ℂ) * (μ : ℂ))) *
                    ((μ * heisenbergNormSq z : ℝ) : ℂ)) := by
              congr 1; push_cast; ring
            rw [hexp]
            ring
          rw [hcen, ← Complex.ofReal_pow, ← Complex.real_smul, smul_assoc]
        rw [heq_f, integral_smul, hcomp, smul_smul, mul_inv_cancel₀ (pow_ne_zero n hμ.ne'),
          one_smul]
      exact hscale
    rw [weylTransform_heatKernelCentral_unit hr] at hconj
    refine ContinuousLinearMap.ext fun φ => ?_
    have hbasis_eq : ∀ α : Fin n → ℕ,
        weylTransform n μ (heatKernelCentral n t μ) (hermiteFunLp n |μ| α) =
          expNegTHarmite n μ t (hermiteFunLp n |μ| α) := by
      intro α
      have hU : U (hermiteFunLp n 1 α) = hermiteFunLp n |μ| α := by
        rw [abs_of_pos hμ]
        exact dilationEquiv_hermite hμ α
      have h1 := congrArg (fun T => U (T (hermiteFunLp n 1 α))) hconj
      change U (U.symm (weylTransform n μ (heatKernelCentral n t μ) (U (hermiteFunLp n 1 α)))) =
        U (expNegTHarmite n 1 (t * μ) (hermiteFunLp n 1 α)) at h1
      rw [U.apply_symm_apply, hU] at h1
      have h1_rhs := expNegTHarmite_hermiteFunLp one_ne_zero hr.le α
      rw [abs_one, mul_one] at h1_rhs
      rw [h1, h1_rhs, expNegTHarmite_hermiteFunLp hμ.ne' ht.le α, map_smul, hU]
      rw [abs_of_pos hμ]
      congr 3
      ring
    let b := hermiteBasis n |μ| (abs_ne_zero.mpr hμ.ne')
    have hsum : HasSum (fun α : Fin n → ℕ => b.repr φ α • hermiteFunLp n |μ| α) φ := by
      have hs := b.hasSum_repr φ
      have hb_coe : ∀ α : Fin n → ℕ, b α = hermiteFunLp n |μ| α :=
        fun α => congrFun (coe_hermiteBasis n |μ| _) α
      simpa only [hb_coe] using hs
    have hA := (weylTransform n μ (heatKernelCentral n t μ)).continuous.continuousAt.tendsto.comp
      hsum
    have hB := (expNegTHarmite n μ t).continuous.continuousAt.tendsto.comp hsum
    have hfin : (fun s : Finset (Fin n → ℕ) =>
        weylTransform n μ (heatKernelCentral n t μ)
          (∑ α ∈ s, b.repr φ α • hermiteFunLp n |μ| α)) =
        fun s : Finset (Fin n → ℕ) =>
          expNegTHarmite n μ t (∑ α ∈ s, b.repr φ α • hermiteFunLp n |μ| α) := by
      ext1 s
      simp [map_sum, map_smul, hbasis_eq]
    have hB' : Tendsto (fun s : Finset (Fin n → ℕ) =>
        weylTransform n μ (heatKernelCentral n t μ)
          (∑ α ∈ s, b.repr φ α • hermiteFunLp n |μ| α)) atTop
        (𝓝 (expNegTHarmite n μ t φ)) := by
      rw [hfin]
      exact hB
    exact tendsto_nhds_unique hA hB'
  rcases lt_or_gt_of_ne hlam with hneg | hpos_lam
  · let eConj : (Fin n → ℂ) ≃ᵐ (Fin n → ℂ) :=
      { toFun := fun z j => -starRingEnd ℂ (z j)
        invFun := fun z j => -starRingEnd ℂ (z j)
        left_inv := fun z => by ext j; simp
        right_inv := fun z => by ext j; simp
        measurable_toFun := measurable_pi_iff.mpr fun j =>
          (continuous_neg.comp continuous_conj).measurable.comp (measurable_pi_apply j)
        measurable_invFun := measurable_pi_iff.mpr fun j =>
          (continuous_neg.comp continuous_conj).measurable.comp (measurable_pi_apply j) }
    have hmp : MeasurePreserving eConj volume volume := by
      have h0 := measurePreserving_conjNeg n
      exact ⟨eConj.measurable, h0.map_eq⟩
    have hInt_lam : Integrable (heatKernelCentral n t lam) (volume : Measure (Fin n → ℂ)) :=
      integrable_heatKernelCentral n ht lam
    have hInt_neg : Integrable (heatKernelCentral n t (-lam)) (volume : Measure (Fin n → ℂ)) :=
      integrable_heatKernelCentral n ht (-lam)
    have hW : weylTransform n lam (heatKernelCentral n t lam) =
        weylTransform n (-lam) (heatKernelCentral n t (-lam)) := by
      ext1 φ
      rw [weylTransform_apply hInt_lam, weylTransform_apply hInt_neg]
      conv_rhs => rw [← hmp.integral_comp']
      refine integral_congr_ae (.of_forall fun z => ?_)
      dsimp only
      have hcen : heatKernelCentral n t (-lam) (eConj z) =
          heatKernelCentral n t lam z := by
        rw [heatKernelCentral_neg_lam, heatKernelCentral_def, heatKernelCentral_def]
        have hnorm : heisenbergNormSq (eConj z) = heisenbergNormSq z := by
          simp [eConj, heisenbergNormSq_eq]
        rw [hnorm]
      have hrep : schrodingerRep n (-lam) ⟨eConj z, 0⟩ φ =
          schrodingerRep n lam ⟨z, 0⟩ φ := by
        refine Lp.ext ?_
        filter_upwards [schrodingerRep_coeFn (-lam) ⟨eConj z, 0⟩ φ,
          schrodingerRep_coeFn lam ⟨z, 0⟩ φ] with x hx1 hx2
        rw [hx1, hx2, schrodingerApply_eq, schrodingerApply_eq]
        simp only [eConj, Equiv.coe_fn_mk, MeasurableEquiv.coe_mk,
          Complex.neg_re, Complex.conj_re, Complex.neg_im, Complex.conj_im, neg_neg,
          Complex.ofReal_neg]
        congr 2
        push_cast
        have hs1 : ∑ j : Fin n, -((z j).re : ℂ) * (x j : ℂ) =
            -(∑ j : Fin n, ((z j).re : ℂ) * (x j : ℂ)) := by
          simp [Finset.sum_neg_distrib, neg_mul]
        have hs2 : ∑ j : Fin n, -((z j).re : ℂ) * ((z j).im : ℂ) =
            -(∑ j : Fin n, ((z j).re : ℂ) * ((z j).im : ℂ)) := by
          simp [Finset.sum_neg_distrib, neg_mul]
        rw [hs1, hs2]
        ring
      rw [hcen, hrep]
    have hE : expNegTHarmite n lam t = expNegTHarmite n (-lam) t := by
      unfold expNegTHarmite
      have h1 : lam ≠ 0 ∧ 0 ≤ t := ⟨hlam, ht.le⟩
      have h2 : -lam ≠ 0 ∧ 0 ≤ t := ⟨neg_ne_zero.mpr hlam, ht.le⟩
      rw [dite_eq_left_of_eq_true (eq_true h1), dite_eq_left_of_eq_true (eq_true h2)]
      simp only [abs_neg]
    rw [hW, hE, hpos (neg_pos.mpr hneg)]
  · exact hpos hpos_lam

/-! ### 3. Haar Invariance, $L^1$/$L^2$ Convolution, and Group Fourier Transform -/

lemma measurePreserving_heisenberg_inv (n : ℕ) :
    MeasurePreserving (fun p : HeisenbergGroup n => p⁻¹) volume volume := by
  have heq : (fun p : HeisenbergGroup n => p⁻¹) =
      (HeisenbergGroup.measurableEquivProd n).symm ∘
        (fun q : (Fin n → ℂ) × ℝ => (-q.1, -q.2)) ∘
        HeisenbergGroup.measurableEquivProd n := by
    ext1 p
    ext <;> simp
  rw [heq]
  have hprod : MeasurePreserving (fun q : (Fin n → ℂ) × ℝ => (-q.1, -q.2)) volume volume :=
    (Measure.measurePreserving_neg (volume : Measure (Fin n → ℂ))).prod
      (Measure.measurePreserving_neg (volume : Measure ℝ))
  exact (HeisenbergGroup.measurePreserving_equivProd_symm n).comp
    (hprod.comp (HeisenbergGroup.measurePreserving_equivProd n))

private lemma measurePreserving_prod_shear_left {n : ℕ} (w : Fin n → ℂ) (τ : ℝ) :
    MeasurePreserving (fun q : (Fin n → ℂ) × ℝ =>
        (w + q.1, τ + q.2 + (1 / 2 : ℝ) * heisenbergSymplectic w q.1))
      (volume : Measure ((Fin n → ℂ) × ℝ)) volume := by
  let Φ : (Fin n → ℂ) × ℝ → (Fin n → ℂ) × ℝ :=
    fun q => (w + q.1, τ + q.2 + (1 / 2 : ℝ) * heisenbergSymplectic w q.1)
  have hcont : Continuous Φ := by
    refine Continuous.prodMk (continuous_const.add continuous_fst)
      ((continuous_const.add continuous_snd).add (continuous_const.mul ?_))
    simp_rw [heisenbergSymplectic_eq]
    fun_prop
  refine ⟨hcont.measurable, ?_⟩
  ext s hs
  rw [Measure.map_apply hcont.measurable hs]
  rw [Measure.volume_eq_prod]
  rw [← lintegral_indicator_one (hs.preimage hcont.measurable),
    ← lintegral_indicator_one hs]
  have hprod1 : ∫⁻ q : (Fin n → ℂ) × ℝ, (Φ ⁻¹' s).indicator 1 q ∂(volume.prod volume) =
      ∫⁻ z : Fin n → ℂ, ∫⁻ r : ℝ, s.indicator 1
        (w + z, r + (τ + (1 / 2 : ℝ) * heisenbergSymplectic w z)) ∂volume ∂volume := by
    rw [lintegral_prod _
      (Measurable.aemeasurable (measurable_one.indicator (hs.preimage hcont.measurable)))]
    refine lintegral_congr fun z => lintegral_congr fun r => ?_
    have hEq : Φ (z, r) = (w + z, r + (τ + (1 / 2 : ℝ) * heisenbergSymplectic w z)) := by
      dsimp only [Φ]
      ext <;> [rfl; ring]
    have hmem : (z, r) ∈ Φ ⁻¹' s ↔
        (w + z, r + (τ + (1 / 2 : ℝ) * heisenbergSymplectic w z)) ∈ s := by
      rw [Set.mem_preimage, hEq]
    let _ := Classical.propDecidable
    simp only [Set.indicator_apply, hmem, Pi.one_apply]
  have hshift_r : ∀ z : Fin n → ℂ,
      ∫⁻ r : ℝ, s.indicator 1 (w + z, r + (τ + (1 / 2 : ℝ) * heisenbergSymplectic w z)) ∂volume =
      ∫⁻ r : ℝ, s.indicator 1 (w + z, r) ∂volume := fun z =>
    lintegral_add_right_eq_self (fun r => s.indicator 1 (w + z, r))
      (τ + (1 / 2 : ℝ) * heisenbergSymplectic w z)
  rw [hprod1]
  simp_rw [hshift_r]
  rw [lintegral_add_left_eq_self (fun z => ∫⁻ r : ℝ, s.indicator 1 (z, r) ∂volume) w]
  exact (lintegral_prod _ (Measurable.aemeasurable (measurable_one.indicator hs))).symm

private lemma measurePreserving_prod_shear_right {n : ℕ} (w : Fin n → ℂ) (τ : ℝ) :
    MeasurePreserving (fun q : (Fin n → ℂ) × ℝ =>
        (q.1 + w, q.2 + τ + (1 / 2 : ℝ) * heisenbergSymplectic q.1 w))
      (volume : Measure ((Fin n → ℂ) × ℝ)) volume := by
  let Φ : (Fin n → ℂ) × ℝ → (Fin n → ℂ) × ℝ :=
    fun q => (q.1 + w, q.2 + τ + (1 / 2 : ℝ) * heisenbergSymplectic q.1 w)
  have hcont : Continuous Φ := by
    refine Continuous.prodMk (continuous_fst.add continuous_const)
      ((continuous_snd.add continuous_const).add (continuous_const.mul ?_))
    simp_rw [heisenbergSymplectic_eq]
    fun_prop
  refine ⟨hcont.measurable, ?_⟩
  ext s hs
  rw [Measure.map_apply hcont.measurable hs, Measure.volume_eq_prod,
    ← lintegral_indicator_one (hs.preimage hcont.measurable), ← lintegral_indicator_one hs]
  have hprod1 : ∫⁻ q : (Fin n → ℂ) × ℝ, (Φ ⁻¹' s).indicator 1 q ∂(volume.prod volume) =
      ∫⁻ z : Fin n → ℂ, ∫⁻ r : ℝ, s.indicator 1
        (z + w, r + (τ + (1 / 2 : ℝ) * heisenbergSymplectic z w)) ∂volume ∂volume := by
    rw [lintegral_prod _
      (Measurable.aemeasurable (measurable_one.indicator (hs.preimage hcont.measurable)))]
    refine lintegral_congr fun z => lintegral_congr fun r => ?_
    have hEq : Φ (z, r) = (z + w, r + (τ + (1 / 2 : ℝ) * heisenbergSymplectic z w)) := by
      dsimp only [Φ]
      ext <;> [rfl; ring]
    have hmem : (z, r) ∈ Φ ⁻¹' s ↔
        (z + w, r + (τ + (1 / 2 : ℝ) * heisenbergSymplectic z w)) ∈ s := by
      rw [Set.mem_preimage, hEq]
    let _ := Classical.propDecidable
    simp only [Set.indicator_apply, hmem, Pi.one_apply]
  have hshift_r : ∀ z : Fin n → ℂ,
      ∫⁻ r : ℝ, s.indicator 1 (z + w, r + (τ + (1 / 2 : ℝ) * heisenbergSymplectic z w)) ∂volume =
      ∫⁻ r : ℝ, s.indicator 1 (z + w, r) ∂volume := fun z =>
    lintegral_add_right_eq_self (fun r => s.indicator 1 (z + w, r))
      (τ + (1 / 2 : ℝ) * heisenbergSymplectic z w)
  rw [hprod1]
  simp_rw [hshift_r]
  rw [lintegral_add_right_eq_self (fun z => ∫⁻ r : ℝ, s.indicator 1 (z, r) ∂volume) w]
  exact (lintegral_prod _ (Measurable.aemeasurable (measurable_one.indicator hs))).symm

lemma measurePreserving_heisenberg_mul_left {n : ℕ} (a : HeisenbergGroup n) :
    MeasurePreserving (fun p : HeisenbergGroup n => a * p) volume volume := by
  have heq : (fun p : HeisenbergGroup n => a * p) =
      (HeisenbergGroup.measurableEquivProd n).symm ∘
        (fun q : (Fin n → ℂ) × ℝ =>
          (a.z + q.1, a.s + q.2 + (1 / 2 : ℝ) * heisenbergSymplectic a.z q.1)) ∘
        HeisenbergGroup.measurableEquivProd n := by
    ext1 p; ext <;> simp
  rw [heq]
  exact (HeisenbergGroup.measurePreserving_equivProd_symm n).comp
    ((measurePreserving_prod_shear_left a.z a.s).comp
      (HeisenbergGroup.measurePreserving_equivProd n))

lemma measurePreserving_heisenberg_mul_right {n : ℕ} (a : HeisenbergGroup n) :
    MeasurePreserving (fun p : HeisenbergGroup n => p * a) volume volume := by
  have heq : (fun p : HeisenbergGroup n => p * a) =
      (HeisenbergGroup.measurableEquivProd n).symm ∘
        (fun q : (Fin n → ℂ) × ℝ =>
          (q.1 + a.z, q.2 + a.s + (1 / 2 : ℝ) * heisenbergSymplectic q.1 a.z)) ∘
        HeisenbergGroup.measurableEquivProd n := by
    ext1 p; ext <;> simp
  rw [heq]
  exact (HeisenbergGroup.measurePreserving_equivProd_symm n).comp
    ((measurePreserving_prod_shear_right a.z a.s).comp
      (HeisenbergGroup.measurePreserving_equivProd n))

end Papers.thangavelu_hardys_theorem_heisenberg_group_2001

end
