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

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.thangavelu_hardys_theorem_heisenberg_group_2001.Defs

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ComplexDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-!
# The Gaveau–Hulanicki Heat Kernel $p_t(z, s)$: Exponential Decay and Integrability

This module establishes the complex contour shift, exponential decay, and $L^1 \cap L^2$
integrability of the sublaplacian heat kernel $p_t(z, s)$ (`heatKernel`, `main.tex:208`):

* **Exponential decay (`heatKernel_bound`)**: by shifting the $\lambda$-contour in the
  Gaveau–Hulanicki inversion formula to $\mathrm{Im}\,\lambda = -\mathrm{sgn}(s)\,\pi / (4t)$,
  we prove $|p_t(z, s)| \le C_n t^{-(n+1)} \exp(-A(|z|^2 + |s|)/t)$ for $A = \pi / 96 > 0$.
* **$L^1 \cap L^2$ integrability (`integrable_exp_decay_heisenberg`,
  `memLp_exp_decay_heisenberg`, `heatKernel_integrable`, `heatKernel_memLp`)** and symmetry
  (`heatKernel_inv`).
-/

public section

noncomputable section

open MeasureTheory Complex Real Set Filter Topology
open scoped ENNReal InnerProductSpace ComplexInnerProductSpace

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

private lemma heatKernel_eq (n : ℕ) (t : ℝ) (p : HeisenbergGroup n) :
    heatKernel n t p =
      if t ≤ 0 then 0 else (∫ lam : ℝ, heatKernelIntegrand n t p.z p.s (lam : ℂ)).re := rfl

/-! ### 1. Complex Hyperbolic Estimates and Contour Shift for $p_t(z, s)$ -/

private lemma real_cosh_sq_sub_sinh_sq (x : ℝ) : Real.cosh x ^ 2 - Real.sinh x ^ 2 = 1 := by
  rw [Real.cosh_eq, Real.sinh_eq]
  have hexp : Real.exp x * Real.exp (-x) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  calc ((Real.exp x + Real.exp (-x)) / 2) ^ 2 - ((Real.exp x - Real.exp (-x)) / 2) ^ 2
      = Real.exp x * Real.exp (-x) := by ring
    _ = 1 := hexp

private lemma sinh_ofReal_add_ofReal_mul_I (x y : ℝ) :
    Complex.sinh ((x : ℂ) + (y : ℂ) * Complex.I) =
      ((Real.sinh x * Real.cos y : ℝ) : ℂ) + ((Real.cosh x * Real.sin y : ℝ) : ℂ) * Complex.I := by
  rw [Complex.sinh_add, Complex.sinh_mul_I, Complex.cosh_mul_I]
  rw [← Complex.ofReal_sinh, ← Complex.ofReal_cosh, ← Complex.ofReal_sin, ← Complex.ofReal_cos]
  push_cast
  ring

private lemma cosh_ofReal_add_ofReal_mul_I (x y : ℝ) :
    Complex.cosh ((x : ℂ) + (y : ℂ) * Complex.I) =
      ((Real.cosh x * Real.cos y : ℝ) : ℂ) + ((Real.sinh x * Real.sin y : ℝ) : ℂ) * Complex.I := by
  rw [Complex.cosh_add, Complex.sinh_mul_I, Complex.cosh_mul_I]
  rw [← Complex.ofReal_sinh, ← Complex.ofReal_cosh, ← Complex.ofReal_sin, ← Complex.ofReal_cos]
  push_cast
  ring

private lemma norm_sq_sinh_ofReal_add_ofReal_mul_I (x y : ℝ) :
    ‖Complex.sinh ((x : ℂ) + (y : ℂ) * Complex.I)‖ ^ 2 = Real.sinh x ^ 2 + Real.sin y ^ 2 := by
  rw [sinh_ofReal_add_ofReal_mul_I, Complex.sq_norm, Complex.normSq_apply]
  have hre : (((Real.sinh x * Real.cos y : ℝ) : ℂ) +
      ((Real.cosh x * Real.sin y : ℝ) : ℂ) * Complex.I).re = Real.sinh x * Real.cos y := by
    rw [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im]
    ring
  have him : (((Real.sinh x * Real.cos y : ℝ) : ℂ) +
      ((Real.cosh x * Real.sin y : ℝ) : ℂ) * Complex.I).im = Real.cosh x * Real.sin y := by
    rw [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im]
    ring
  rw [hre, him]
  have h1 := real_cosh_sq_sub_sinh_sq x
  have h2 := Real.sin_sq_add_cos_sq y
  linear_combination (Real.sin y ^ 2) * h1 + (Real.sinh x ^ 2) * h2

private lemma sinh_ne_zero_of_abs_im_lt_pi {w : ℂ} (hw : w ≠ 0) (him : |w.im| < Real.pi) :
    Complex.sinh w ≠ 0 := by
  intro h0
  have hsq : ‖Complex.sinh w‖ ^ 2 = 0 := by simp [h0]
  have hw' : w = (w.re : ℂ) + (w.im : ℂ) * Complex.I := (Complex.re_add_im w).symm
  rw [hw', norm_sq_sinh_ofReal_add_ofReal_mul_I] at hsq
  have hsinh0 : Real.sinh w.re = 0 := by
    have : Real.sinh w.re ^ 2 ≤ 0 := by linarith [sq_nonneg (Real.sin w.im)]
    exact sq_eq_zero_iff.mp (le_antisymm this (sq_nonneg _))
  have hsin0 : Real.sin w.im = 0 := by
    have : Real.sin w.im ^ 2 ≤ 0 := by linarith [sq_nonneg (Real.sinh w.re)]
    exact sq_eq_zero_iff.mp (le_antisymm this (sq_nonneg _))
  have hre0 : w.re = 0 := Real.sinh_inj.mp (by simpa using hsinh0)
  have him0 : w.im = 0 := by
    rcases (abs_lt.mp him) with ⟨hlo, hhi⟩
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hpos : 0 < Real.sin (-w.im) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
      rw [Real.sin_neg, hsin0, neg_zero] at hpos
      exact lt_irrefl 0 hpos
    · have hpos : 0 < Real.sin w.im := Real.sin_pos_of_pos_of_lt_pi hgt hhi
      linarith
  apply hw
  apply Complex.ext <;> simp [hre0, him0]

private lemma re_mul_cosh_div_sinh (x y : ℝ) :
    (((x : ℂ) + (y : ℂ) * Complex.I) * Complex.cosh ((x : ℂ) + (y : ℂ) * Complex.I) /
        Complex.sinh ((x : ℂ) + (y : ℂ) * Complex.I)).re =
      (x * Real.sinh x * Real.cosh x + y * Real.sin y * Real.cos y) /
        (Real.sinh x ^ 2 + Real.sin y ^ 2) := by
  by_cases h0 : Real.sinh x ^ 2 + Real.sin y ^ 2 = 0
  · have hs : Real.sinh x = 0 :=
      sq_eq_zero_iff.mp (le_antisymm (by linarith [sq_nonneg (Real.sin y)]) (sq_nonneg _))
    have hsin : Real.sin y = 0 :=
      sq_eq_zero_iff.mp (le_antisymm (by linarith [sq_nonneg (Real.sinh x)]) (sq_nonneg _))
    have hsh : Complex.sinh ((x : ℂ) + (y : ℂ) * Complex.I) = 0 := by
      rw [← Complex.normSq_eq_zero, ← Complex.sq_norm, norm_sq_sinh_ofReal_add_ofReal_mul_I, h0]
    rw [hsh, div_zero, Complex.zero_re, hs, hsin]
    ring
  · set S := Complex.sinh ((x : ℂ) + (y : ℂ) * Complex.I)
    set C := Complex.cosh ((x : ℂ) + (y : ℂ) * Complex.I)
    set W := (x : ℂ) + (y : ℂ) * Complex.I
    have hns : Complex.normSq S = Real.sinh x ^ 2 + Real.sin y ^ 2 := by
      rw [← Complex.sq_norm, norm_sq_sinh_ofReal_add_ofReal_mul_I]
    have hdiv : (W * C / S).re = (W * C * starRingEnd ℂ S).re / Complex.normSq S := by
      rw [Complex.div_re]
      conv_rhs => rw [Complex.mul_re, Complex.conj_re, Complex.conj_im]
      ring
    rw [hdiv, hns]
    congr 1
    dsimp only [S, C, W]
    rw [sinh_ofReal_add_ofReal_mul_I, cosh_ofReal_add_ofReal_mul_I]
    simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.conj_re, Complex.conj_im]
    have h1 := real_cosh_sq_sub_sinh_sq x
    have h2 := Real.sin_sq_add_cos_sq y
    linear_combination (y * Real.sin y * Real.cos y) * h1 +
      (x * Real.sinh x * Real.cosh x) * h2

private lemma nonneg_mul_sinh_mul_cosh (x : ℝ) : 0 ≤ x * Real.sinh x * Real.cosh x := by
  have hch : 0 < Real.cosh x := Real.cosh_pos x
  rcases le_or_gt 0 x with hx | hx
  · have hsh : 0 ≤ Real.sinh x := Real.sinh_nonneg_iff.mpr hx
    positivity
  · have hsh : Real.sinh x < 0 := Real.sinh_neg_iff.mpr hx
    have hmul : 0 ≤ x * Real.sinh x := mul_nonneg_of_nonpos_of_nonpos hx.le hsh.le
    exact mul_nonneg hmul hch.le

private lemma nonneg_mul_sin_mul_cos_of_abs_le {y : ℝ} (hy : |y| ≤ Real.pi / 4) :
    0 ≤ y * Real.sin y * Real.cos y := by
  rcases abs_le.mp hy with ⟨hlo, hhi⟩
  have hcos : 0 ≤ Real.cos y := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos],
    by linarith [Real.pi_pos]⟩
  rcases le_or_gt 0 y with hy0 | hy0
  · have hsin : 0 ≤ Real.sin y := Real.sin_nonneg_of_nonneg_of_le_pi hy0 (by linarith [Real.pi_pos])
    positivity
  · have hsin : Real.sin y ≤ 0 := by
      have := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith : 0 ≤ -y) (by linarith [Real.pi_pos])
      rw [Real.sin_neg] at this
      linarith
    exact mul_nonneg (mul_nonneg_of_nonpos_of_nonpos hy0.le hsin) hcos

private lemma re_mul_coth_nonneg {x y : ℝ} (hy : |y| ≤ Real.pi / 4) :
    0 ≤ (((x : ℂ) + (y : ℂ) * Complex.I) * Complex.cosh ((x : ℂ) + (y : ℂ) * Complex.I) /
      Complex.sinh ((x : ℂ) + (y : ℂ) * Complex.I)).re := by
  rw [re_mul_cosh_div_sinh]
  exact div_nonneg (add_nonneg (nonneg_mul_sinh_mul_cosh x) (nonneg_mul_sin_mul_cos_of_abs_le hy))
    (add_nonneg (sq_nonneg _) (sq_nonneg _))

private lemma re_mul_coth_pi_div_four_ge (x : ℝ) {y : ℝ} (hy : |y| = Real.pi / 4) :
    Real.pi / 24 ≤
      (((x : ℂ) + (y : ℂ) * Complex.I) * Complex.cosh ((x : ℂ) + (y : ℂ) * Complex.I) /
        Complex.sinh ((x : ℂ) + (y : ℂ) * Complex.I)).re := by
  rw [re_mul_cosh_div_sinh]
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsin_sq : Real.sin y ^ 2 = 1 / 2 := by
    rcases abs_eq (by positivity : (0 : ℝ) ≤ Real.pi / 4) |>.mp hy with h | h <;>
      simp [h, Real.sin_pi_div_four] <;> linear_combination (1 / 4 : ℝ) * hsq2
  have hterm_y : y * Real.sin y * Real.cos y = Real.pi / 8 := by
    rcases abs_eq (by positivity : (0 : ℝ) ≤ Real.pi / 4) |>.mp hy with h | h <;>
      simp [h, Real.sin_pi_div_four, Real.cos_pi_div_four] <;>
      linear_combination (Real.pi / 16) * hsq2
  have hden_pos : 0 < Real.sinh x ^ 2 + Real.sin y ^ 2 := by linarith [sq_nonneg (Real.sinh x)]
  rw [le_div_iff₀ hden_pos, hsin_sq, hterm_y]
  by_cases hx : |x| ≤ 1
  · have hsinh_le : |Real.sinh x| ≤ 3 / 2 := by
      have hexp1 : Real.exp 1 ≤ 3 := Real.exp_one_lt_d9.le.trans (by norm_num)
      have hsub : Real.sinh |x| ≤ (Real.exp 1 - 0) / 2 := by
        rw [Real.sinh_eq]
        have h1 : Real.exp |x| ≤ Real.exp 1 := Real.exp_le_exp.mpr hx
        have h2 : 0 ≤ Real.exp (-|x|) := (Real.exp_pos _).le
        linarith
      have habs : |Real.sinh x| = Real.sinh |x| := by
        rcases le_or_gt 0 x with hx0 | hx0
        · rw [abs_of_nonneg hx0, abs_of_nonneg (Real.sinh_nonneg_iff.mpr hx0)]
        · rw [abs_of_neg hx0, abs_of_neg (Real.sinh_neg_iff.mpr hx0), Real.sinh_neg]
      rw [habs]
      linarith
    have hsq_le : Real.sinh x ^ 2 ≤ 9 / 4 := by
      rw [← sq_abs (Real.sinh x)]
      nlinarith [abs_nonneg (Real.sinh x)]
    have h0 := nonneg_mul_sinh_mul_cosh x
    nlinarith [Real.pi_pos]
  · have hx_gt : 1 < |x| := lt_of_not_ge hx
    have hexp_ge : (5 / 2 : ℝ) ≤ Real.exp 1 := by
      have h1 : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
      linarith
    have hsinh1 : 1 ≤ Real.sinh |x| := by
      rw [Real.sinh_eq]
      have he1 : (5 / 2 : ℝ) ≤ Real.exp |x| := hexp_ge.trans (Real.exp_le_exp.mpr hx_gt.le)
      have he2 : Real.exp (-|x|) ≤ 1 / 2 := by
        have : Real.exp (-|x|) = (Real.exp |x|)⁻¹ := Real.exp_neg |x|
        rw [this]
        exact inv_le_of_inv_le₀ (by norm_num) (by linarith)
      linarith
    have hsq_ge : 1 / 2 ≤ Real.sinh x ^ 2 := by
      have h1 : 1 ≤ |Real.sinh x| := by
        rcases le_or_gt 0 x with hx0 | hx0
        · rw [abs_of_nonneg (Real.sinh_nonneg_iff.mpr hx0), ← abs_of_nonneg hx0]; exact hsinh1
        · rw [abs_of_neg (Real.sinh_neg_iff.mpr hx0), ← Real.sinh_neg, ← abs_of_neg hx0]
          exact hsinh1
      rw [← sq_abs (Real.sinh x)]
      nlinarith
    have hsh_ch : |Real.sinh x| ≤ Real.cosh x := by
      rcases le_or_gt 0 x with hx0 | hx0
      · rw [abs_of_nonneg (Real.sinh_nonneg_iff.mpr hx0), Real.sinh_eq, Real.cosh_eq]
        linarith [Real.exp_pos (-x)]
      · rw [abs_of_neg (Real.sinh_neg_iff.mpr hx0), ← Real.sinh_neg, Real.sinh_eq, Real.cosh_eq,
          neg_neg]
        linarith [Real.exp_pos x]
    have hmul_eq : x * Real.sinh x * Real.cosh x = |x| * |Real.sinh x| * Real.cosh x := by
      rcases le_or_gt 0 x with hx0 | hx0
      · rw [abs_of_nonneg hx0, abs_of_nonneg (Real.sinh_nonneg_iff.mpr hx0)]
      · rw [abs_of_neg hx0, abs_of_neg (Real.sinh_neg_iff.mpr hx0)]; ring
    have hquad : Real.sinh x ^ 2 ≤ |x| * |Real.sinh x| * Real.cosh x := by
      rw [← sq_abs (Real.sinh x), sq]
      have h1 : |Real.sinh x| ≤ |x| * |Real.sinh x| :=
        le_mul_of_one_le_left (abs_nonneg _) hx_gt.le
      exact mul_le_mul h1 hsh_ch (abs_nonneg _) (by positivity)
    have hpi : Real.pi / 24 ≤ 1 / 2 := by linarith [Real.pi_lt_four]
    have hmain : Real.pi / 24 * (Real.sinh x ^ 2 + 1 / 2) ≤
        |x| * |Real.sinh x| * Real.cosh x := by
      have hstep1 : Real.pi / 24 * (Real.sinh x ^ 2 + 1 / 2) ≤
          (1 / 2) * (Real.sinh x ^ 2 + Real.sinh x ^ 2) := by
        have : Real.sinh x ^ 2 + 1 / 2 ≤ Real.sinh x ^ 2 + Real.sinh x ^ 2 := by linarith
        exact mul_le_mul hpi this (by linarith [sq_nonneg (Real.sinh x)]) (by positivity)
      have hstep2 : (1 / 2) * (Real.sinh x ^ 2 + Real.sinh x ^ 2) = Real.sinh x ^ 2 := by ring
      linarith [hstep1, hstep2, hquad]
    rw [hmul_eq]
    linarith [Real.pi_pos, hmain]

private lemma norm_div_sinh_pi_div_four_le (x : ℝ) {y : ℝ} (hy : |y| = Real.pi / 4) :
    ‖((x : ℂ) + (y : ℂ) * Complex.I) / Complex.sinh ((x : ℂ) + (y : ℂ) * Complex.I)‖ ≤
      8 * Real.exp (-|x| / 2) := by
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsin_sq : Real.sin y ^ 2 = 1 / 2 := by
    rcases abs_eq (by positivity : (0 : ℝ) ≤ Real.pi / 4) |>.mp hy with h | h <;>
      simp [h, Real.sin_pi_div_four] <;> linear_combination (1 / 4 : ℝ) * hsq2
  have hnorm_sinh_sq : ‖Complex.sinh ((x : ℂ) + (y : ℂ) * Complex.I)‖ ^ 2 =
      Real.sinh x ^ 2 + 1 / 2 := by
    rw [norm_sq_sinh_ofReal_add_ofReal_mul_I, hsin_sq]
  have hch_sq : (1 / 2 : ℝ) * Real.cosh x ^ 2 ≤
      ‖Complex.sinh ((x : ℂ) + (y : ℂ) * Complex.I)‖ ^ 2 := by
    rw [hnorm_sinh_sq]
    have := real_cosh_sq_sub_sinh_sq x
    linarith [sq_nonneg (Real.sinh x)]
  have hch_ge : Real.exp |x| / 2 ≤ Real.cosh x := by
    rw [Real.cosh_eq]
    rcases le_or_gt 0 x with hx0 | hx0
    · rw [abs_of_nonneg hx0]; linarith [Real.exp_pos (-x)]
    · rw [abs_of_neg hx0]; linarith [Real.exp_pos x]
  have hsinh_lb : Real.exp |x| / (2 * Real.sqrt 2) ≤
      ‖Complex.sinh ((x : ℂ) + (y : ℂ) * Complex.I)‖ := by
    have hsq : ((Real.sqrt 2)⁻¹ * Real.cosh x) ^ 2 ≤
        ‖Complex.sinh ((x : ℂ) + (y : ℂ) * Complex.I)‖ ^ 2 := by
      rw [mul_pow, inv_pow, hsq2]
      linarith
    have h1 : (Real.sqrt 2)⁻¹ * Real.cosh x ≤ ‖Complex.sinh ((x : ℂ) + (y : ℂ) * Complex.I)‖ :=
      le_of_sq_le_sq hsq (norm_nonneg _)
    calc Real.exp |x| / (2 * Real.sqrt 2) = (Real.sqrt 2)⁻¹ * (Real.exp |x| / 2) := by ring
      _ ≤ (Real.sqrt 2)⁻¹ * Real.cosh x := by gcongr
      _ ≤ ‖Complex.sinh ((x : ℂ) + (y : ℂ) * Complex.I)‖ := h1
  have hnum_le : ‖(x : ℂ) + (y : ℂ) * Complex.I‖ ≤ 2 * Real.exp (|x| / 2) := by
    have htri : ‖(x : ℂ) + (y : ℂ) * Complex.I‖ ≤ |x| + |y| := by
      refine (norm_add_le _ _).trans ?_
      simp [Complex.norm_real]
    have hhexp : |x| / 2 + 1 ≤ Real.exp (|x| / 2) := by linarith [Real.add_one_le_exp (|x| / 2)]
    have hpi1 : |y| ≤ 1 := by rw [hy]; linarith [Real.pi_lt_four]
    linarith
  have hsqrt2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  rw [norm_div]
  calc ‖(x : ℂ) + (y : ℂ) * Complex.I‖ / ‖Complex.sinh ((x : ℂ) + (y : ℂ) * Complex.I)‖
      ≤ (2 * Real.exp (|x| / 2)) / (Real.exp |x| / (2 * Real.sqrt 2)) :=
        div_le_div₀ (by positivity) hnum_le (by positivity) hsinh_lb
    _ = 4 * Real.sqrt 2 * (Real.exp (|x| / 2) / Real.exp |x|) := by field_simp [hsqrt2_ne]; ring
    _ = 4 * Real.sqrt 2 * Real.exp (-|x| / 2) := by
        rw [← Real.exp_sub]; congr 2; ring
    _ ≤ 4 * 2 * Real.exp (-|x| / 2) := by
        have hsqrt2 : Real.sqrt 2 ≤ 2 := by
          rw [Real.sqrt_le_iff]; norm_num
        gcongr
    _ = 8 * Real.exp (-|x| / 2) := by ring

private lemma tendsto_div_sinh_zero (t : ℝ) (ht : 0 < t) :
    Tendsto (fun lam : ℂ => lam / Complex.sinh ((t : ℂ) * lam)) (𝓝[≠] 0) (𝓝 (t : ℂ)⁻¹) := by
  have hder : HasDerivAt (fun lam : ℂ => Complex.sinh ((t : ℂ) * lam)) (t : ℂ) 0 := by
    have hmul : HasDerivAt (fun lam : ℂ => (t : ℂ) * lam) (t : ℂ) 0 := by
      simpa using (hasDerivAt_id (0 : ℂ)).const_mul (t : ℂ)
    exact ((Complex.hasDerivAt_sinh ((t : ℂ) * 0)).comp 0 hmul).congr_deriv (by simp)
  have hslope := hasDerivAt_iff_tendsto_slope.mp hder
  have hinv : Tendsto (fun lam : ℂ => (Complex.sinh ((t : ℂ) * lam) / lam)⁻¹)
      (𝓝[≠] 0) (𝓝 (t : ℂ)⁻¹) := by
    refine (ContinuousAt.tendsto (continuousAt_inv₀ (by exact_mod_cast ht.ne'))).comp ?_
    refine hslope.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with lam hlam
    simp [slope_def_field, div_eq_mul_inv, mul_comm]
  refine hinv.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with lam _
  rw [inv_div]

private lemma tendsto_mul_cosh_div_sinh_zero (t : ℝ) (ht : 0 < t) :
    Tendsto (fun lam : ℂ => lam * Complex.cosh ((t : ℂ) * lam) / Complex.sinh ((t : ℂ) * lam))
      (𝓝[≠] 0) (𝓝 (t : ℂ)⁻¹) := by
  have hcosh : Tendsto (fun lam : ℂ => Complex.cosh ((t : ℂ) * lam)) (𝓝[≠] 0) (𝓝 1) := by
    have hc : Continuous (fun lam : ℂ => Complex.cosh ((t : ℂ) * lam)) := by fun_prop
    have hca : ContinuousAt (fun lam : ℂ => Complex.cosh ((t : ℂ) * lam)) 0 := hc.continuousAt
    simpa using hca.continuousWithinAt.tendsto
  have hmul := (tendsto_div_sinh_zero t ht).mul hcosh
  rw [mul_one] at hmul
  refine hmul.congr' ?_
  filter_upwards with lam
  ring

private lemma continuousAt_of_tendsto_nhdsWithin_ne {f : ℂ → ℂ} {a : ℂ}
    (ht : Tendsto f (𝓝[≠] a) (𝓝 (f a))) : ContinuousAt f a := by
  rw [Metric.continuousAt_iff]
  intro ε hε
  obtain ⟨δ, hδ, hball⟩ := Metric.tendsto_nhdsWithin_nhds.mp ht ε hε
  refine ⟨δ, hδ, fun {x} hx => ?_⟩
  by_cases hxa : x = a
  · subst hxa; simpa using hε
  · exact hball hxa hx

lemma continuousOn_heatKernelIntegrand (n : ℕ) {t : ℝ} (ht : 0 < t)
    (z : Fin n → ℂ) (s : ℝ) :
    ContinuousOn (heatKernelIntegrand n t z s) {lam : ℂ | |lam.im| < Real.pi / (2 * t)} := by
  intro lam₀ hlam₀
  let q1 : ℂ → ℂ := fun lam => if lam = 0 then (t : ℂ)⁻¹ else lam / Complex.sinh ((t : ℂ) * lam)
  let q2 : ℂ → ℂ := fun lam => if lam = 0 then (t : ℂ)⁻¹ else
    lam * Complex.cosh ((t : ℂ) * lam) / Complex.sinh ((t : ℂ) * lam)
  have hq1 : ContinuousAt q1 lam₀ := by
    by_cases h0 : lam₀ = 0
    · subst h0
      refine continuousAt_of_tendsto_nhdsWithin_ne ?_
      rw [show q1 0 = (t : ℂ)⁻¹ by simp [q1]]
      refine (tendsto_div_sinh_zero t ht).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with lam hlam
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hlam
      simp [q1, hlam]
    · have hne_sinh : Complex.sinh ((t : ℂ) * lam₀) ≠ 0 := by
        refine sinh_ne_zero_of_abs_im_lt_pi (mul_ne_zero (by exact_mod_cast ht.ne') h0) ?_
        have him : |((t : ℂ) * lam₀).im| = t * |lam₀.im| := by
          simp [Complex.mul_im, abs_mul, abs_of_pos ht]
        rw [him]
        have hlt : |lam₀.im| < Real.pi / (2 * t) := hlam₀
        calc t * |lam₀.im| < t * (Real.pi / (2 * t)) := mul_lt_mul_of_pos_left hlt ht
          _ = Real.pi / 2 := by field_simp [ht.ne']
          _ < Real.pi := half_lt_self Real.pi_pos
      have hdiv : ContinuousAt (fun lam : ℂ => lam / Complex.sinh ((t : ℂ) * lam)) lam₀ :=
        continuousAt_id.div
          ((Complex.continuous_sinh.comp (continuous_const.mul continuous_id)).continuousAt)
          hne_sinh
      exact hdiv.congr (by filter_upwards [isOpen_ne.mem_nhds h0] with lam hlam; simp [q1, hlam])
  have hq2 : ContinuousAt q2 lam₀ := by
    by_cases h0 : lam₀ = 0
    · subst h0
      refine continuousAt_of_tendsto_nhdsWithin_ne ?_
      rw [show q2 0 = (t : ℂ)⁻¹ by simp [q2]]
      refine (tendsto_mul_cosh_div_sinh_zero t ht).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with lam hlam
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hlam
      simp [q2, hlam]
    · have hne_sinh : Complex.sinh ((t : ℂ) * lam₀) ≠ 0 := by
        refine sinh_ne_zero_of_abs_im_lt_pi (mul_ne_zero (by exact_mod_cast ht.ne') h0) ?_
        have him : |((t : ℂ) * lam₀).im| = t * |lam₀.im| := by
          simp [Complex.mul_im, abs_mul, abs_of_pos ht]
        rw [him]
        have hlt : |lam₀.im| < Real.pi / (2 * t) := hlam₀
        calc t * |lam₀.im| < t * (Real.pi / (2 * t)) := mul_lt_mul_of_pos_left hlt ht
          _ = Real.pi / 2 := by field_simp [ht.ne']
          _ < Real.pi := half_lt_self Real.pi_pos
      have hdiv : ContinuousAt (fun lam : ℂ =>
          lam * Complex.cosh ((t : ℂ) * lam) / Complex.sinh ((t : ℂ) * lam)) lam₀ :=
        (continuousAt_id.mul
          (Complex.continuous_cosh.comp (continuous_const.mul continuous_id)).continuousAt).div
          (Complex.continuous_sinh.comp (continuous_const.mul continuous_id)).continuousAt hne_sinh
      exact hdiv.congr (by filter_upwards [isOpen_ne.mem_nhds h0] with lam hlam; simp [q2, hlam])
  have hc : ContinuousAt (heatKernelIntegrand n t z s) lam₀ := by
    have hfun : heatKernelIntegrand n t z s = fun lam =>
        (2 * Real.pi : ℂ)⁻¹ * Complex.exp (-Complex.I * (s : ℂ) * lam) *
          ((4 * Real.pi : ℂ)⁻¹) ^ n * (q1 lam) ^ n *
          Complex.exp (-(1 / 4 : ℂ) * q2 lam * (heisenbergNormSq z : ℂ)) := by
      ext lam; exact heatKernelIntegrand_eq n t z s lam
    rw [hfun]
    refine (((((continuousAt_const.mul
      (Complex.continuous_exp.continuousAt.comp (continuousAt_const.mul continuousAt_id))).mul
      continuousAt_const).mul (hq1.pow n))).mul ?_)
    exact Complex.continuous_exp.continuousAt.comp
      ((continuousAt_const.mul hq2).mul continuousAt_const)
  exact hc.continuousWithinAt

private lemma differentiableAt_heatKernelIntegrand {n : ℕ} {t : ℝ} (ht : 0 < t)
    (z : Fin n → ℂ) (s : ℝ) {lam : ℂ} (h0 : lam ≠ 0) (him : |lam.im| < Real.pi / (2 * t)) :
    DifferentiableAt ℂ (heatKernelIntegrand n t z s) lam := by
  have hne_sinh : Complex.sinh ((t : ℂ) * lam) ≠ 0 := by
    refine sinh_ne_zero_of_abs_im_lt_pi (mul_ne_zero (by exact_mod_cast ht.ne') h0) ?_
    have him' : |((t : ℂ) * lam).im| = t * |lam.im| := by
      simp [Complex.mul_im, abs_mul, abs_of_pos ht]
    rw [him']
    calc t * |lam.im| < t * (Real.pi / (2 * t)) := mul_lt_mul_of_pos_left him ht
      _ = Real.pi / 2 := by field_simp [ht.ne']
      _ < Real.pi := half_lt_self Real.pi_pos
  have hd_sinh : DifferentiableAt ℂ (fun w : ℂ => Complex.sinh ((t : ℂ) * w)) lam :=
    (Complex.differentiable_sinh _).comp lam (differentiableAt_const _ |>.mul differentiableAt_id)
  have hd_cosh : DifferentiableAt ℂ (fun w : ℂ => Complex.cosh ((t : ℂ) * w)) lam :=
    (Complex.differentiable_cosh _).comp lam (differentiableAt_const _ |>.mul differentiableAt_id)
  have hd1 : DifferentiableAt ℂ (fun w : ℂ => w / Complex.sinh ((t : ℂ) * w)) lam :=
    differentiableAt_id.div hd_sinh hne_sinh
  have hd2 : DifferentiableAt ℂ
      (fun w : ℂ => w * Complex.cosh ((t : ℂ) * w) / Complex.sinh ((t : ℂ) * w)) lam :=
    (differentiableAt_id.mul hd_cosh).div hd_sinh hne_sinh
  let F : ℂ → ℂ := fun w =>
    (2 * Real.pi : ℂ)⁻¹ * Complex.exp (-Complex.I * (s : ℂ) * w) *
      ((4 * Real.pi : ℂ)⁻¹) ^ n * (w / Complex.sinh ((t : ℂ) * w)) ^ n *
      Complex.exp (-(1 / 4 : ℂ) * (w * Complex.cosh ((t : ℂ) * w) / Complex.sinh ((t : ℂ) * w)) *
        (heisenbergNormSq z : ℂ))
  have hdF : DifferentiableAt ℂ F lam := by
    refine (((((differentiableAt_const _).mul
      ((Complex.differentiable_exp _).comp lam
        ((differentiableAt_const _).mul differentiableAt_id))).mul
      (differentiableAt_const _)).mul (hd1.pow n)).mul ?_)
    exact (Complex.differentiable_exp _).comp lam
      (((differentiableAt_const _).mul hd2).mul (differentiableAt_const _))
  refine hdF.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_ne.mem_nhds h0] with w hw
  rw [heatKernelIntegrand_eq]
  simp [F, hw]

private lemma norm_heatKernelIntegrand_vert {n : ℕ} (_hn : 0 < n) {t : ℝ} (ht : 0 < t)
    (z : Fin n → ℂ) (s : ℝ) {x y : ℝ} (hx : x ≠ 0) (hy : |y| ≤ Real.pi / (4 * t)) :
    ‖heatKernelIntegrand n t z s ((x : ℂ) + (y : ℂ) * Complex.I)‖ ≤
      (2 * Real.pi)⁻¹ * (4 * Real.pi)⁻¹ ^ n * Real.exp (|s| * Real.pi / (4 * t)) *
        ((|x| + Real.pi / (4 * t)) / |Real.sinh (t * x)|) ^ n := by
  have hne0 : (x : ℂ) + (y : ℂ) * Complex.I ≠ 0 := by
    intro h0
    apply hx
    have := congrArg Complex.re h0
    simpa using this
  rw [heatKernelIntegrand_eq]
  simp only [hne0, ↓reduceIte]
  have h1 : ‖Complex.exp (-Complex.I * (s : ℂ) * ((x : ℂ) + (y : ℂ) * Complex.I))‖ ≤
      Real.exp (|s| * Real.pi / (4 * t)) := by
    rw [Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    have hre : (-Complex.I * (s : ℂ) * ((x : ℂ) + (y : ℂ) * Complex.I)).re = s * y := by
      simp [Complex.mul_re]
    rw [hre]
    calc s * y ≤ |s * y| := le_abs_self _
      _ = |s| * |y| := abs_mul s y
      _ ≤ |s| * (Real.pi / (4 * t)) := mul_le_mul_of_nonneg_left hy (abs_nonneg s)
      _ = |s| * Real.pi / (4 * t) := by ring
  have h2 : ‖((x : ℂ) + (y : ℂ) * Complex.I) /
        Complex.sinh ((t : ℂ) * ((x : ℂ) + (y : ℂ) * Complex.I))‖ ≤
      (|x| + Real.pi / (4 * t)) / |Real.sinh (t * x)| := by
    have hmul : (t : ℂ) * ((x : ℂ) + (y : ℂ) * Complex.I) =
        ((t * x : ℝ) : ℂ) + ((t * y : ℝ) : ℂ) * Complex.I := by push_cast; ring
    have hden_ge : |Real.sinh (t * x)| ≤
        ‖Complex.sinh ((t : ℂ) * ((x : ℂ) + (y : ℂ) * Complex.I))‖ := by
      rw [hmul]
      refine le_of_sq_le_sq ?_ (norm_nonneg _)
      rw [sq_abs, norm_sq_sinh_ofReal_add_ofReal_mul_I]
      linarith [sq_nonneg (Real.sin (t * y))]
    have hden_pos : 0 < |Real.sinh (t * x)| := by
      rw [abs_pos]
      exact mt (fun h => Real.sinh_inj.mp (h.trans Real.sinh_zero.symm)) (mul_ne_zero ht.ne' hx)
    have hnum_le : ‖(x : ℂ) + (y : ℂ) * Complex.I‖ ≤ |x| + Real.pi / (4 * t) := by
      refine (norm_add_le _ _).trans ?_
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one]
      linarith
    rw [norm_div]
    exact div_le_div₀ (by positivity) hnum_le hden_pos hden_ge
  have h3 : ‖Complex.exp (-(1 / 4 : ℂ) *
        (((x : ℂ) + (y : ℂ) * Complex.I) *
          Complex.cosh ((t : ℂ) * ((x : ℂ) + (y : ℂ) * Complex.I)) /
          Complex.sinh ((t : ℂ) * ((x : ℂ) + (y : ℂ) * Complex.I))) *
        (heisenbergNormSq z : ℂ))‖ ≤ 1 := by
    rw [Complex.norm_exp, ← Real.exp_zero]
    apply Real.exp_le_exp.mpr
    have hmul : (t : ℂ) * ((x : ℂ) + (y : ℂ) * Complex.I) =
        ((t * x : ℝ) : ℂ) + ((t * y : ℝ) : ℂ) * Complex.I := by push_cast; ring
    have hre_coth : 0 ≤ (((x : ℂ) + (y : ℂ) * Complex.I) *
        Complex.cosh ((t : ℂ) * ((x : ℂ) + (y : ℂ) * Complex.I)) /
        Complex.sinh ((t : ℂ) * ((x : ℂ) + (y : ℂ) * Complex.I))).re := by
      have hfactor : (((x : ℂ) + (y : ℂ) * Complex.I) *
          Complex.cosh ((t : ℂ) * ((x : ℂ) + (y : ℂ) * Complex.I)) /
          Complex.sinh ((t : ℂ) * ((x : ℂ) + (y : ℂ) * Complex.I))) =
          (t : ℂ)⁻¹ * ((((t * x : ℝ) : ℂ) + ((t * y : ℝ) : ℂ) * Complex.I) *
            Complex.cosh (((t * x : ℝ) : ℂ) + ((t * y : ℝ) : ℂ) * Complex.I) /
            Complex.sinh (((t * x : ℝ) : ℂ) + ((t * y : ℝ) : ℂ) * Complex.I)) := by
        have ht0 : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
        rw [hmul]
        field_simp [ht0]
        push_cast
        ring
      rw [hfactor]
      have hre_eq : ((t : ℂ)⁻¹ * ((((t * x : ℝ) : ℂ) + ((t * y : ℝ) : ℂ) * Complex.I) *
          Complex.cosh (((t * x : ℝ) : ℂ) + ((t * y : ℝ) : ℂ) * Complex.I) /
          Complex.sinh (((t * x : ℝ) : ℂ) + ((t * y : ℝ) : ℂ) * Complex.I))).re =
          t⁻¹ * ((((t * x : ℝ) : ℂ) + ((t * y : ℝ) : ℂ) * Complex.I) *
            Complex.cosh (((t * x : ℝ) : ℂ) + ((t * y : ℝ) : ℂ) * Complex.I) /
            Complex.sinh (((t * x : ℝ) : ℂ) + ((t * y : ℝ) : ℂ) * Complex.I)).re := by
        rw [← Complex.ofReal_inv, Complex.re_ofReal_mul]
      rw [hre_eq]
      refine mul_nonneg (by positivity) (re_mul_coth_nonneg ?_)
      rw [abs_mul, abs_of_pos ht]
      calc t * |y| ≤ t * (Real.pi / (4 * t)) := mul_le_mul_of_nonneg_left hy ht.le
        _ = Real.pi / 4 := by field_simp [ht.ne']
    have hre_all : (-(1 / 4 : ℂ) *
        (((x : ℂ) + (y : ℂ) * Complex.I) *
          Complex.cosh ((t : ℂ) * ((x : ℂ) + (y : ℂ) * Complex.I)) /
          Complex.sinh ((t : ℂ) * ((x : ℂ) + (y : ℂ) * Complex.I))) *
        (heisenbergNormSq z : ℂ)).re ≤ 0 := by
      have hre' : (-(1 / 4 : ℂ) *
          (((x : ℂ) + (y : ℂ) * Complex.I) *
            Complex.cosh ((t : ℂ) * ((x : ℂ) + (y : ℂ) * Complex.I)) /
            Complex.sinh ((t : ℂ) * ((x : ℂ) + (y : ℂ) * Complex.I))) *
          (heisenbergNormSq z : ℂ)).re =
          -(1 / 4 : ℝ) * (((x : ℂ) + (y : ℂ) * Complex.I) *
            Complex.cosh ((t : ℂ) * ((x : ℂ) + (y : ℂ) * Complex.I)) /
            Complex.sinh ((t : ℂ) * ((x : ℂ) + (y : ℂ) * Complex.I))).re *
            heisenbergNormSq z := by
        simp [Complex.mul_re]
      rw [hre']
      have hz := heisenbergNormSq_nonneg z
      nlinarith
    exact hre_all
  simp only [norm_mul, norm_pow]
  have hpi2 : ‖(2 * Real.pi : ℂ)⁻¹‖ = (2 * Real.pi)⁻¹ := by
    rw [norm_inv]
    exact congrArg Inv.inv (by norm_cast; exact abs_of_pos (by positivity))
  have hpi4 : ‖(4 * Real.pi : ℂ)⁻¹‖ = (4 * Real.pi)⁻¹ := by
    rw [norm_inv]
    exact congrArg Inv.inv (by norm_cast; exact abs_of_pos (by positivity))
  rw [hpi2, hpi4]
  have hpow : ‖((x : ℂ) + (y : ℂ) * Complex.I) /
      Complex.sinh ((t : ℂ) * ((x : ℂ) + (y : ℂ) * Complex.I))‖ ^ n ≤
      ((|x| + Real.pi / (4 * t)) / |Real.sinh (t * x)|) ^ n :=
    pow_le_pow_left₀ (norm_nonneg _) h2 n
  calc (2 * Real.pi)⁻¹ *
        ‖Complex.exp (-Complex.I * (s : ℂ) * ((x : ℂ) + (y : ℂ) * Complex.I))‖ *
        (4 * Real.pi)⁻¹ ^ n *
        ‖((x : ℂ) + (y : ℂ) * Complex.I) /
          Complex.sinh ((t : ℂ) * ((x : ℂ) + (y : ℂ) * Complex.I))‖ ^ n *
        ‖Complex.exp (-(1 / 4 : ℂ) * _ * (heisenbergNormSq z : ℂ))‖
      ≤ (2 * Real.pi)⁻¹ * Real.exp (|s| * Real.pi / (4 * t)) * (4 * Real.pi)⁻¹ ^ n *
          ((|x| + Real.pi / (4 * t)) / |Real.sinh (t * x)|) ^ n * 1 := by
        gcongr
    _ = (2 * Real.pi)⁻¹ * (4 * Real.pi)⁻¹ ^ n * Real.exp (|s| * Real.pi / (4 * t)) *
          ((|x| + Real.pi / (4 * t)) / |Real.sinh (t * x)|) ^ n := by ring

private lemma norm_heatKernelIntegrand_shift {n : ℕ} {t : ℝ} (ht : 0 < t)
    (z : Fin n → ℂ) (s : ℝ) (x : ℝ) :
    let y₀ : ℝ := if 0 ≤ s then -(Real.pi / (4 * t)) else Real.pi / (4 * t)
    ‖heatKernelIntegrand n t z s ((x : ℂ) + (y₀ : ℂ) * Complex.I)‖ ≤
      (2 * Real.pi)⁻¹ * (2 / Real.pi) ^ n * t ^ (-(n : ℤ)) *
        Real.exp (-((n : ℝ) * t * |x| / 2)) *
        Real.exp (-(Real.pi / 96) * (heisenbergNormSq z + |s|) / t) := by
  intro y₀
  have hy₀_abs : |y₀| = Real.pi / (4 * t) := by
    dsimp only [y₀]
    split_ifs <;> simp [abs_of_pos (by positivity : 0 < Real.pi / (4 * t))]
  have hty₀ : |t * y₀| = Real.pi / 4 := by
    rw [abs_mul, abs_of_pos ht, hy₀_abs]
    field_simp [ht.ne']
  have hne0 : (x : ℂ) + (y₀ : ℂ) * Complex.I ≠ 0 := by
    intro h0
    have him := congrArg Complex.im h0
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_re, Complex.I_im, mul_zero, add_zero, mul_one, zero_add, Complex.zero_im] at him
    have : (0 : ℝ) < |y₀| := by rw [hy₀_abs]; positivity
    simp [him] at this
  rw [heatKernelIntegrand_eq]
  simp only [hne0, ↓reduceIte]
  have h1 : ‖Complex.exp (-Complex.I * (s : ℂ) * ((x : ℂ) + (y₀ : ℂ) * Complex.I))‖ =
      Real.exp (-|s| * Real.pi / (4 * t)) := by
    rw [Complex.norm_exp]
    congr 1
    have hre : (-Complex.I * (s : ℂ) * ((x : ℂ) + (y₀ : ℂ) * Complex.I)).re = s * y₀ := by
      simp [Complex.mul_re]
    rw [hre]
    dsimp only [y₀]
    split_ifs with hs
    · rw [abs_of_nonneg hs]; ring
    · rw [abs_of_neg (lt_of_not_ge hs)]; ring
  have h2 : ‖((x : ℂ) + (y₀ : ℂ) * Complex.I) /
        Complex.sinh ((t : ℂ) * ((x : ℂ) + (y₀ : ℂ) * Complex.I))‖ ≤
      (8 / t) * Real.exp (-(t * |x| / 2)) := by
    have hmul : (t : ℂ) * ((x : ℂ) + (y₀ : ℂ) * Complex.I) =
        ((t * x : ℝ) : ℂ) + ((t * y₀ : ℝ) : ℂ) * Complex.I := by push_cast; ring
    have hfactor : ((x : ℂ) + (y₀ : ℂ) * Complex.I) /
        Complex.sinh ((t : ℂ) * ((x : ℂ) + (y₀ : ℂ) * Complex.I)) =
        (t : ℂ)⁻¹ * ((((t * x : ℝ) : ℂ) + ((t * y₀ : ℝ) : ℂ) * Complex.I) /
          Complex.sinh (((t * x : ℝ) : ℂ) + ((t * y₀ : ℝ) : ℂ) * Complex.I)) := by
      have ht0 : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
      rw [hmul]
      field_simp [ht0]
      push_cast
      ring
    rw [hfactor, norm_mul, norm_inv, Complex.norm_of_nonneg ht.le]
    have hb := norm_div_sinh_pi_div_four_le (t * x) hty₀
    rw [abs_mul, abs_of_pos ht] at hb
    calc t⁻¹ * ‖(((t * x : ℝ) : ℂ) + ((t * y₀ : ℝ) : ℂ) * Complex.I) /
          Complex.sinh (((t * x : ℝ) : ℂ) + ((t * y₀ : ℝ) : ℂ) * Complex.I)‖
        ≤ t⁻¹ * (8 * Real.exp (-(t * |x|) / 2)) := by gcongr
      _ = (8 / t) * Real.exp (-(t * |x| / 2)) := by
          rw [show -(t * |x|) / 2 = -(t * |x| / 2) by ring]; ring
  have h3 : ‖Complex.exp (-(1 / 4 : ℂ) *
        (((x : ℂ) + (y₀ : ℂ) * Complex.I) *
          Complex.cosh ((t : ℂ) * ((x : ℂ) + (y₀ : ℂ) * Complex.I)) /
          Complex.sinh ((t : ℂ) * ((x : ℂ) + (y₀ : ℂ) * Complex.I))) *
        (heisenbergNormSq z : ℂ))‖ ≤
      Real.exp (-(Real.pi / 96) * heisenbergNormSq z / t) := by
    rw [Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    have hmul : (t : ℂ) * ((x : ℂ) + (y₀ : ℂ) * Complex.I) =
        ((t * x : ℝ) : ℂ) + ((t * y₀ : ℝ) : ℂ) * Complex.I := by push_cast; ring
    have hfactor : ((x : ℂ) + (y₀ : ℂ) * Complex.I) *
        Complex.cosh ((t : ℂ) * ((x : ℂ) + (y₀ : ℂ) * Complex.I)) /
        Complex.sinh ((t : ℂ) * ((x : ℂ) + (y₀ : ℂ) * Complex.I)) =
        (t : ℂ)⁻¹ * ((((t * x : ℝ) : ℂ) + ((t * y₀ : ℝ) : ℂ) * Complex.I) *
          Complex.cosh (((t * x : ℝ) : ℂ) + ((t * y₀ : ℝ) : ℂ) * Complex.I) /
          Complex.sinh (((t * x : ℝ) : ℂ) + ((t * y₀ : ℝ) : ℂ) * Complex.I)) := by
      have ht0 : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
      rw [hmul]
      field_simp [ht0]
      push_cast
      ring
    have hre_ge := re_mul_coth_pi_div_four_ge (t * x) hty₀
    have hre_eq : (-(1 / 4 : ℂ) * (((x : ℂ) + (y₀ : ℂ) * Complex.I) *
          Complex.cosh ((t : ℂ) * ((x : ℂ) + (y₀ : ℂ) * Complex.I)) /
          Complex.sinh ((t : ℂ) * ((x : ℂ) + (y₀ : ℂ) * Complex.I))) *
          (heisenbergNormSq z : ℂ)).re =
        -(1 / 4 : ℝ) * t⁻¹ *
          ((((t * x : ℝ) : ℂ) + ((t * y₀ : ℝ) : ℂ) * Complex.I) *
            Complex.cosh (((t * x : ℝ) : ℂ) + ((t * y₀ : ℝ) : ℂ) * Complex.I) /
            Complex.sinh (((t * x : ℝ) : ℂ) + ((t * y₀ : ℝ) : ℂ) * Complex.I)).re *
          heisenbergNormSq z := by
      rw [hfactor]
      set W := (((t * x : ℝ) : ℂ) + ((t * y₀ : ℝ) : ℂ) * Complex.I) *
        Complex.cosh (((t * x : ℝ) : ℂ) + ((t * y₀ : ℝ) : ℂ) * Complex.I) /
        Complex.sinh (((t * x : ℝ) : ℂ) + ((t * y₀ : ℝ) : ℂ) * Complex.I)
      have hW : -(1 / 4 : ℂ) * ((t : ℂ)⁻¹ * W) * (heisenbergNormSq z : ℂ) =
          (((-(1 / 4 : ℝ) * t⁻¹ * heisenbergNormSq z : ℝ) : ℂ)) * W := by
        push_cast; ring
      rw [hW, Complex.re_ofReal_mul]
      ring
    rw [hre_eq]
    have hz := heisenbergNormSq_nonneg z
    have hpi : Real.pi / 96 ≤ (1 / 4 : ℝ) * (Real.pi / 24) := by linarith
    calc -(1 / 4 : ℝ) * t⁻¹ *
          ((((t * x : ℝ) : ℂ) + ((t * y₀ : ℝ) : ℂ) * Complex.I) *
            Complex.cosh (((t * x : ℝ) : ℂ) + ((t * y₀ : ℝ) : ℂ) * Complex.I) /
            Complex.sinh (((t * x : ℝ) : ℂ) + ((t * y₀ : ℝ) : ℂ) * Complex.I)).re *
          heisenbergNormSq z
        ≤ -(1 / 4 : ℝ) * t⁻¹ * (Real.pi / 24) * heisenbergNormSq z := by
          have h1 : 0 ≤ (1 / 4 : ℝ) * t⁻¹ * heisenbergNormSq z := by positivity
          nlinarith
      _ = -(Real.pi / 96) * heisenbergNormSq z / t := by ring
  have hpi2 : ‖(2 * Real.pi : ℂ)⁻¹‖ = (2 * Real.pi)⁻¹ := by
    rw [norm_inv]
    exact congrArg Inv.inv (by norm_cast; exact abs_of_pos (by positivity))
  have hpi4 : ‖(4 * Real.pi : ℂ)⁻¹‖ = (4 * Real.pi)⁻¹ := by
    rw [norm_inv]
    exact congrArg Inv.inv (by norm_cast; exact abs_of_pos (by positivity))
  have hpow : ‖((x : ℂ) + (y₀ : ℂ) * Complex.I) /
        Complex.sinh ((t : ℂ) * ((x : ℂ) + (y₀ : ℂ) * Complex.I))‖ ^ n ≤
      (8 / t) ^ n * Real.exp (-((n : ℝ) * t * |x| / 2)) := by
    calc ‖((x : ℂ) + (y₀ : ℂ) * Complex.I) /
          Complex.sinh ((t : ℂ) * ((x : ℂ) + (y₀ : ℂ) * Complex.I))‖ ^ n
        ≤ ((8 / t) * Real.exp (-(t * |x| / 2))) ^ n := pow_le_pow_left₀ (norm_nonneg _) h2 n
      _ = (8 / t) ^ n * Real.exp (-((n : ℝ) * t * |x| / 2)) := by
          rw [mul_pow, ← Real.exp_nat_mul]; congr 2; ring
  have hs_exp : Real.exp (-|s| * Real.pi / (4 * t)) *
      Real.exp (-(Real.pi / 96) * heisenbergNormSq z / t) ≤
      Real.exp (-(Real.pi / 96) * (heisenbergNormSq z + |s|) / t) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hpos : 0 ≤ |s| * Real.pi / t := by positivity
    have h1_s : -|s| * Real.pi / (4 * t) ≤ -(Real.pi / 96) * |s| / t := by
      have : -(Real.pi / 96) * |s| / t - (-|s| * Real.pi / (4 * t)) =
          (23 / 96 : ℝ) * (|s| * Real.pi / t) := by ring
      linarith
    rw [mul_add, add_div]
    linarith
  have hconst : (4 * Real.pi)⁻¹ ^ n * (8 / t) ^ n = (2 / Real.pi) ^ n * t ^ (-(n : ℤ)) := by
    rw [zpow_neg, zpow_natCast, ← inv_pow, ← mul_pow, ← mul_pow]
    congr 1
    field_simp [ht.ne', Real.pi_ne_zero]
    ring
  simp only [norm_mul, norm_pow, hpi2, hpi4]
  calc (2 * Real.pi)⁻¹ *
        ‖Complex.exp (-Complex.I * (s : ℂ) * ((x : ℂ) + (y₀ : ℂ) * Complex.I))‖ *
        (4 * Real.pi)⁻¹ ^ n *
        ‖((x : ℂ) + (y₀ : ℂ) * Complex.I) /
          Complex.sinh ((t : ℂ) * ((x : ℂ) + (y₀ : ℂ) * Complex.I))‖ ^ n *
        ‖Complex.exp (-(1 / 4 : ℂ) * _ * (heisenbergNormSq z : ℂ))‖
      ≤ (2 * Real.pi)⁻¹ * Real.exp (-|s| * Real.pi / (4 * t)) * (4 * Real.pi)⁻¹ ^ n *
          ((8 / t) ^ n * Real.exp (-((n : ℝ) * t * |x| / 2))) *
          Real.exp (-(Real.pi / 96) * heisenbergNormSq z / t) := by
        rw [h1]
        gcongr
    _ = (2 * Real.pi)⁻¹ * ((4 * Real.pi)⁻¹ ^ n * (8 / t) ^ n) *
          Real.exp (-((n : ℝ) * t * |x| / 2)) *
          (Real.exp (-|s| * Real.pi / (4 * t)) *
            Real.exp (-(Real.pi / 96) * heisenbergNormSq z / t)) := by ring
    _ ≤ (2 * Real.pi)⁻¹ * ((2 / Real.pi) ^ n * t ^ (-(n : ℤ))) *
          Real.exp (-((n : ℝ) * t * |x| / 2)) *
          Real.exp (-(Real.pi / 96) * (heisenbergNormSq z + |s|) / t) := by
        rw [hconst]
        gcongr
    _ = (2 * Real.pi)⁻¹ * (2 / Real.pi) ^ n * t ^ (-(n : ℤ)) *
          Real.exp (-((n : ℝ) * t * |x| / 2)) *
          Real.exp (-(Real.pi / 96) * (heisenbergNormSq z + |s|) / t) := by ring

private lemma integrable_rexp_neg_mul_abs {c : ℝ} (hc : 0 < c) :
    Integrable (fun x : ℝ => Real.exp (-c * |x|)) volume := by
  have h1 : IntegrableOn (fun x : ℝ => Real.exp (-c * x)) (Ioi 0) volume :=
    integrableOn_exp_mul_Ioi (by linarith) 0
  have h2 : IntegrableOn (fun x : ℝ => Real.exp (c * x)) (Iic 0) volume :=
    integrableOn_exp_mul_Iic hc 0
  rw [← integrableOn_univ]
  have hunion : (univ : Set ℝ) = Iic 0 ∪ Ioi 0 := Iic_union_Ioi.symm
  rw [hunion]
  refine IntegrableOn.union ?_ ?_
  · refine h2.congr_fun (fun x hx => ?_) measurableSet_Iic
    rw [abs_of_nonpos hx]; ring_nf
  · refine h1.congr_fun (fun x hx => ?_) measurableSet_Ioi
    rw [abs_of_pos hx]

private lemma integral_rexp_neg_mul_abs {c : ℝ} (hc : 0 < c) :
    ∫ x : ℝ, Real.exp (-c * |x|) = 2 / c := by
  have h1 : IntegrableOn (fun x : ℝ => Real.exp (-c * |x|)) (Iic 0) volume :=
    (integrable_rexp_neg_mul_abs hc).integrableOn
  have h2 : IntegrableOn (fun x : ℝ => Real.exp (-c * |x|)) (Ioi 0) volume :=
    (integrable_rexp_neg_mul_abs hc).integrableOn
  rw [← setIntegral_univ, ← Iic_union_Ioi, setIntegral_union (Iic_disjoint_Ioi le_rfl)
    measurableSet_Ioi h1 h2]
  have hIoi : ∫ x in Ioi 0, Real.exp (-c * |x|) = c⁻¹ := by
    have heq : EqOn (fun x : ℝ => Real.exp (-c * |x|)) (fun x : ℝ => Real.exp (-c * x)) (Ioi 0) :=
      fun x hx => by simp [abs_of_pos hx]
    rw [setIntegral_congr_fun measurableSet_Ioi heq, integral_exp_mul_Ioi (by linarith) 0]
    simp [neg_div_neg_eq]
  have hIic : ∫ x in Iic 0, Real.exp (-c * |x|) = c⁻¹ := by
    have heq : EqOn (fun x : ℝ => Real.exp (-c * |x|)) (fun x : ℝ => Real.exp (c * x)) (Iic 0) :=
      fun x hx => by simp [abs_of_nonpos hx]
    rw [setIntegral_congr_fun measurableSet_Iic heq, integral_exp_mul_Iic hc 0]
    simp
  rw [hIic, hIoi]
  ring

lemma heatKernelIntegrand_real_integrable {n : ℕ} (hn : 0 < n) {t : ℝ} (ht : 0 < t)
    (z : Fin n → ℂ) (s : ℝ) :
    Integrable (fun lam : ℝ => heatKernelIntegrand n t z s (lam : ℂ)) volume := by
  have hcont : Continuous (fun lam : ℝ => heatKernelIntegrand n t z s (lam : ℂ)) := by
    have hmem : ∀ lam : ℝ, (lam : ℂ) ∈ {w : ℂ | |w.im| < Real.pi / (2 * t)} := fun lam => by
      simp only [Set.mem_ofPred_eq, Complex.ofReal_im, abs_zero]
      positivity
    exact (continuousOn_heatKernelIntegrand n ht z s).comp_continuous Complex.continuous_ofReal hmem
  have hbound_le : ∃ B : ℝ, ∀ x : ℝ, |x| ≤ 1 / t →
      ‖heatKernelIntegrand n t z s (x : ℂ)‖ ≤ B := by
    have hcomp : IsCompact (Icc (-(1 / t)) (1 / t)) := isCompact_Icc
    obtain ⟨B, hB⟩ := hcomp.exists_bound_of_continuousOn hcont.norm.continuousOn
    refine ⟨B, fun x hx => ?_⟩
    simpa [Real.norm_of_nonneg (norm_nonneg _)] using
      hB x (by simpa [one_div, abs_le] using hx)
  rcases hbound_le with ⟨B, hB⟩
  have hbound_gt : ∀ x : ℝ, 1 / t < |x| →
      ‖heatKernelIntegrand n t z s (x : ℂ)‖ ≤
        (2 * Real.pi)⁻¹ * (4 * Real.pi)⁻¹ ^ n * Real.exp (|s| * Real.pi / (4 * t)) *
          (8 / t) ^ n * Real.exp (-((n : ℝ) * t * |x| / 2)) := by
    intro x hx
    have hx0 : x ≠ 0 := by
      intro h0
      rw [h0, abs_zero] at hx
      linarith [show (0 : ℝ) < 1 / t by positivity]
    have hv := norm_heatKernelIntegrand_vert hn ht z s hx0 (y := 0)
      (by simp only [abs_zero]; positivity)
    simp only [Complex.ofReal_zero, zero_mul, add_zero] at hv
    have hsinh_lb : Real.exp (t * |x|) / 4 ≤ |Real.sinh (t * x)| := by
      have htx1 : 1 < t * |x| := by
        calc 1 = t * (1 / t) := by field_simp [ht.ne']
          _ < t * |x| := mul_lt_mul_of_pos_left hx ht
      have he_neg : Real.exp (-(t * |x|)) ≤ Real.exp (t * |x|) / 2 := by
        have hpos1 : 1 ≤ Real.exp (t * |x|) := Real.one_le_exp (by positivity)
        have h1 : Real.exp (-(t * |x|)) = (Real.exp (t * |x|))⁻¹ := Real.exp_neg _
        have h2 : 2 ≤ Real.exp (t * |x|) := by linarith [Real.add_one_le_exp (t * |x|)]
        have h3 : (Real.exp (t * |x|))⁻¹ ≤ 1 / 2 := by
          rw [inv_eq_one_div]
          exact one_div_le_one_div_of_le (by norm_num) h2
        linarith
      have habs : |Real.sinh (t * x)| = Real.sinh (t * |x|) := by
        rcases le_or_gt 0 x with hx0' | hx0'
        · rw [abs_of_nonneg hx0', abs_of_nonneg (Real.sinh_nonneg_iff.mpr (mul_nonneg ht.le hx0'))]
        · have hneg : t * |x| = -(t * x) := by rw [abs_of_neg hx0']; ring
          rw [hneg, Real.sinh_neg,
            abs_of_neg (Real.sinh_neg_iff.mpr (mul_neg_of_pos_of_neg ht hx0'))]
      rw [habs, Real.sinh_eq]
      linarith
    have hnum_le : |x| + Real.pi / (4 * t) ≤ (2 / t) * Real.exp (t * |x| / 2) := by
      have hexp : t * |x| / 2 + 1 ≤ Real.exp (t * |x| / 2) :=
        Real.add_one_le_exp (t * |x| / 2)
      have h2 : (2 / t) * Real.exp (t * |x| / 2) ≥ |x| + 2 / t := by
        have h2' : (2 / t) * (t * |x| / 2 + 1) = |x| + 2 / t := by field_simp [ht.ne']
        nlinarith [show (0 : ℝ) ≤ 2 / t by positivity]
      have h3 : Real.pi / (4 * t) ≤ 1 / t := by
        rw [div_le_div_iff₀ (by positivity) ht]
        have hpi_t : Real.pi * t ≤ 4 * t := mul_le_mul_of_nonneg_right Real.pi_lt_four.le ht.le
        linarith
      have h4 : 1 / t ≤ 2 / t := by gcongr; norm_num
      linarith
    have hq : (|x| + Real.pi / (4 * t)) / |Real.sinh (t * x)| ≤
        (8 / t) * Real.exp (-(t * |x| / 2)) := by
      have hpos : 0 < Real.exp (t * |x|) / 4 := by positivity
      calc (|x| + Real.pi / (4 * t)) / |Real.sinh (t * x)|
          ≤ ((2 / t) * Real.exp (t * |x| / 2)) / (Real.exp (t * |x|) / 4) :=
            div_le_div₀ (by positivity) hnum_le hpos hsinh_lb
        _ = (8 / t) * Real.exp (t * |x| / 2 - t * |x|) := by
            rw [Real.exp_sub]; ring
        _ = (8 / t) * Real.exp (-(t * |x| / 2)) := by congr 2; ring
    have hqp : ((|x| + Real.pi / (4 * t)) / |Real.sinh (t * x)|) ^ n ≤
        (8 / t) ^ n * Real.exp (-((n : ℝ) * t * |x| / 2)) := by
      calc ((|x| + Real.pi / (4 * t)) / |Real.sinh (t * x)|) ^ n
          ≤ ((8 / t) * Real.exp (-(t * |x| / 2))) ^ n := pow_le_pow_left₀ (by positivity) hq n
        _ = (8 / t) ^ n * Real.exp (-((n : ℝ) * t * |x| / 2)) := by
            rw [mul_pow, ← Real.exp_nat_mul]; congr 2; ring
    calc ‖heatKernelIntegrand n t z s (x : ℂ)‖
        ≤ (2 * Real.pi)⁻¹ * (4 * Real.pi)⁻¹ ^ n * Real.exp (|s| * Real.pi / (4 * t)) *
            ((|x| + Real.pi / (4 * t)) / |Real.sinh (t * x)|) ^ n := hv
      _ ≤ (2 * Real.pi)⁻¹ * (4 * Real.pi)⁻¹ ^ n * Real.exp (|s| * Real.pi / (4 * t)) *
            ((8 / t) ^ n * Real.exp (-((n : ℝ) * t * |x| / 2))) := by gcongr
      _ = (2 * Real.pi)⁻¹ * (4 * Real.pi)⁻¹ ^ n * Real.exp (|s| * Real.pi / (4 * t)) *
            (8 / t) ^ n * Real.exp (-((n : ℝ) * t * |x| / 2)) := by ring
  let Ctot : ℝ := max (B * Real.exp ((n : ℝ) / 2))
      ((2 * Real.pi)⁻¹ * (4 * Real.pi)⁻¹ ^ n * Real.exp (|s| * Real.pi / (4 * t)) * (8 / t) ^ n)
  have hc_pos : 0 < (n : ℝ) * t / 2 := by positivity
  have hint_dom : Integrable (fun x : ℝ => Ctot * Real.exp (-((n : ℝ) * t / 2) * |x|)) volume :=
    (integrable_rexp_neg_mul_abs hc_pos).const_mul Ctot
  refine hint_dom.mono' hcont.aestronglyMeasurable (.of_forall fun x => ?_)
  have heq : -((n : ℝ) * t / 2) * |x| = -((n : ℝ) * t * |x| / 2) := by ring
  rw [heq]
  by_cases hx : |x| ≤ 1 / t
  · have hBx := hB x hx
    have hB0 : 0 ≤ B := (norm_nonneg _).trans hBx
    have hexp_ge : Real.exp (-((n : ℝ) / 2)) ≤ Real.exp (-((n : ℝ) * t * |x| / 2)) := by
      apply Real.exp_le_exp.mpr
      have : (n : ℝ) * t * |x| / 2 ≤ (n : ℝ) / 2 := by
        calc (n : ℝ) * t * |x| / 2 ≤ (n : ℝ) * t * (1 / t) / 2 := by gcongr
          _ = (n : ℝ) / 2 := by field_simp [ht.ne']
      linarith
    calc ‖heatKernelIntegrand n t z s (x : ℂ)‖ ≤ B := hBx
      _ = B * Real.exp ((n : ℝ) / 2) * Real.exp (-((n : ℝ) / 2)) := by
          rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
      _ ≤ Ctot * Real.exp (-((n : ℝ) * t * |x| / 2)) := by
          exact mul_le_mul (le_max_left _ _) hexp_ge (Real.exp_pos _).le (by positivity)
  · have hgt := hbound_gt x (lt_of_not_ge hx)
    refine hgt.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)

private lemma heatKernel_contour_shift {n : ℕ} (hn : 0 < n) {t : ℝ} (ht : 0 < t)
    (z : Fin n → ℂ) (s : ℝ) :
    let y₀ : ℝ := if 0 ≤ s then -(Real.pi / (4 * t)) else Real.pi / (4 * t)
    (∫ x : ℝ, heatKernelIntegrand n t z s (x : ℂ)) =
      ∫ x : ℝ, heatKernelIntegrand n t z s ((x : ℂ) + (y₀ : ℂ) * Complex.I) := by
  intro y₀
  have hy₀_abs : |y₀| = Real.pi / (4 * t) := by
    dsimp only [y₀]; split_ifs <;> simp [abs_of_pos (by positivity : 0 < Real.pi / (4 * t))]
  have hint0 : Integrable (fun x : ℝ => heatKernelIntegrand n t z s (x : ℂ)) volume :=
    heatKernelIntegrand_real_integrable hn ht z s
  have hint_y0 : Integrable
      (fun x : ℝ => heatKernelIntegrand n t z s ((x : ℂ) + (y₀ : ℂ) * Complex.I)) volume := by
    have hcont : Continuous
        (fun x : ℝ => heatKernelIntegrand n t z s ((x : ℂ) + (y₀ : ℂ) * Complex.I)) := by
      have hmem : ∀ x : ℝ, ((x : ℂ) + (y₀ : ℂ) * Complex.I) ∈
          {w : ℂ | |w.im| < Real.pi / (2 * t)} := fun x => by
        simp only [Set.mem_ofPred_eq, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
          Complex.ofReal_re, Complex.I_re, Complex.I_im, mul_zero, add_zero, mul_one, zero_add,
          hy₀_abs]
        have : Real.pi / (4 * t) < Real.pi / (2 * t) := by
          rw [div_lt_div_iff₀ (by positivity) (by positivity)]
          nlinarith [Real.pi_pos]
        exact this
      exact (continuousOn_heatKernelIntegrand n ht z s).comp_continuous
        (Complex.continuous_ofReal.add continuous_const) hmem
    have hc_pos : 0 < (n : ℝ) * t / 2 := by positivity
    let C0 : ℝ := (2 * Real.pi)⁻¹ * (2 / Real.pi) ^ n * t ^ (-(n : ℤ)) *
      Real.exp (-(Real.pi / 96) * (heisenbergNormSq z + |s|) / t)
    refine ((integrable_rexp_neg_mul_abs hc_pos).const_mul C0).mono' hcont.aestronglyMeasurable
      (.of_forall fun x => ?_)
    have hb := norm_heatKernelIntegrand_shift ht z s x
    dsimp only at hb
    refine hb.trans_eq ?_
    dsimp only [C0]
    rw [show -((n : ℝ) * t / 2) * |x| = -((n : ℝ) * t * |x| / 2) by ring]
    ring
  have hcauchy (R : ℝ) (_ : 0 < R) :
      (∫ x : ℝ in -R..R, heatKernelIntegrand n t z s (x : ℂ)) -
        (∫ x : ℝ in -R..R, heatKernelIntegrand n t z s ((x : ℂ) + (y₀ : ℂ) * Complex.I)) +
        Complex.I • (∫ y : ℝ in 0..y₀,
          heatKernelIntegrand n t z s ((R : ℂ) + (y : ℂ) * Complex.I)) -
        Complex.I • (∫ y : ℝ in 0..y₀,
          heatKernelIntegrand n t z s (((-R : ℝ) : ℂ) + (y : ℂ) * Complex.I)) = 0 := by
    have hrect := Complex.integral_boundary_rect_eq_zero_of_differentiable_on_off_countable
      (heatKernelIntegrand n t z s) ((-R : ℝ) : ℂ) ((R : ℂ) + (y₀ : ℂ) * Complex.I)
      {0} (Set.countable_singleton 0) ?_ ?_
    · simpa using hrect
    · refine (continuousOn_heatKernelIntegrand n ht z s).mono ?_
      intro w hw
      simp only [Set.mem_ofPred_eq]
      have him : w.im ∈ Set.uIcc (0 : ℝ) y₀ := by simpa using hw.2
      have habs : |w.im| ≤ |y₀| := by
        rcases Set.mem_uIcc.mp him with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [abs_le]
        · constructor <;> linarith [neg_abs_le y₀, le_abs_self y₀]
        · constructor <;> linarith [neg_abs_le y₀, le_abs_self y₀]
      have hlt : |y₀| < Real.pi / (2 * t) := by
        rw [hy₀_abs, div_lt_div_iff₀ (by positivity) (by positivity)]
        nlinarith [Real.pi_pos]
      exact habs.trans_lt hlt
    · intro w hw
      have hw0 : w ≠ 0 := hw.2
      have him_mem : w.im ∈ Ioo (min 0 y₀) (max 0 y₀) := by simpa using hw.1.2
      have habs : |w.im| < Real.pi / (2 * t) := by
        have hlt : |w.im| ≤ |y₀| := by
          rw [abs_le]
          have hmin : -|y₀| ≤ min 0 y₀ := le_min (neg_nonpos.mpr (abs_nonneg y₀)) (neg_abs_le y₀)
          have hmax : max 0 y₀ ≤ |y₀| := max_le (abs_nonneg y₀) (le_abs_self y₀)
          constructor <;> linarith [him_mem.1, him_mem.2]
        have hlt2 : |y₀| < Real.pi / (2 * t) := by
          rw [hy₀_abs, div_lt_div_iff₀ (by positivity) (by positivity)]
          nlinarith [Real.pi_pos]
        exact hlt.trans_lt hlt2
      exact differentiableAt_heatKernelIntegrand ht z s hw0 habs
  have hvert (x_fn : ℝ → ℝ) (hx_tend : Tendsto (fun R : ℝ => |x_fn R|) atTop atTop) :
      Tendsto (fun R : ℝ => Complex.I • ∫ y : ℝ in 0..y₀,
        heatKernelIntegrand n t z s ((x_fn R : ℂ) + (y : ℂ) * Complex.I)) atTop (𝓝 0) := by
    have hnorm0 : Tendsto (fun R : ℝ =>
        ‖Complex.I • ∫ y : ℝ in 0..y₀,
          heatKernelIntegrand n t z s ((x_fn R : ℂ) + (y : ℂ) * Complex.I)‖) atTop (𝓝 0) := by
      have hdecay : Tendsto (fun u : ℝ =>
          |y₀| * ((2 * Real.pi)⁻¹ * (4 * Real.pi)⁻¹ ^ n * Real.exp (|s| * Real.pi / (4 * t)) *
            ((|u| + Real.pi / (4 * t)) / |Real.sinh (t * u)|) ^ n)) atTop (𝓝 0) := by
        have hratio : Tendsto (fun u : ℝ => (|u| + Real.pi / (4 * t)) / |Real.sinh (t * u)|)
            atTop (𝓝 0) := by
          have hbig : ∀ᶠ u : ℝ in atTop, 1 ≤ t * |u| ∧
              0 ≤ (|u| + Real.pi / (4 * t)) / |Real.sinh (t * u)| ∧
              (|u| + Real.pi / (4 * t)) / |Real.sinh (t * u)| ≤
                (4 * (|u| + Real.pi / (4 * t))) / Real.exp (t * |u|) := by
            filter_upwards [eventually_ge_atTop (1 / t)] with u hu
            have htu : 1 ≤ t * |u| := by
              have hu' : 1 / t ≤ |u| := hu.trans (le_abs_self u)
              calc 1 = t * (1 / t) := by field_simp [ht.ne']
                _ ≤ t * |u| := mul_le_mul_of_nonneg_left hu' ht.le
            have hsinh : Real.exp (t * |u|) / 4 ≤ |Real.sinh (t * u)| := by
              have h1 : 1 ≤ Real.exp (t * |u|) := Real.one_le_exp (by positivity)
              have h2 : Real.exp (-(t * |u|)) ≤ Real.exp (t * |u|) / 2 := by
                have h3 : Real.exp (-(t * |u|)) = (Real.exp (t * |u|))⁻¹ := Real.exp_neg _
                have h4 : 2 ≤ Real.exp (t * |u|) := by linarith [Real.add_one_le_exp (t * |u|)]
                have h5 : (Real.exp (t * |u|))⁻¹ ≤ 1 / 2 := by
                  rw [inv_eq_one_div]
                  exact one_div_le_one_div_of_le (by norm_num) h4
                linarith
              have habs : |Real.sinh (t * u)| = Real.sinh (t * |u|) := by
                rcases le_or_gt 0 u with hu0 | hu0
                · rw [abs_of_nonneg hu0,
                    abs_of_nonneg (Real.sinh_nonneg_iff.mpr (mul_nonneg ht.le hu0))]
                · have hneg : t * |u| = -(t * u) := by rw [abs_of_neg hu0]; ring
                  rw [hneg, Real.sinh_neg,
                    abs_of_neg (Real.sinh_neg_iff.mpr (mul_neg_of_pos_of_neg ht hu0))]
              rw [habs, Real.sinh_eq]
              linarith
            refine ⟨htu, by positivity, ?_⟩
            calc (|u| + Real.pi / (4 * t)) / |Real.sinh (t * u)|
                ≤ (|u| + Real.pi / (4 * t)) / (Real.exp (t * |u|) / 4) :=
                  div_le_div_of_nonneg_left (by positivity) (by positivity) hsinh
              _ = (4 * (|u| + Real.pi / (4 * t))) / Real.exp (t * |u|) := by ring
          have hlin_exp : Tendsto (fun u : ℝ =>
              (4 * (|u| + Real.pi / (4 * t))) / Real.exp (t * |u|)) atTop (𝓝 0) := by
            have h1 : Tendsto (fun u : ℝ => (4 * u) / Real.exp (t * u)) atTop (𝓝 0) := by
              have hc : Tendsto (fun v : ℝ => v * Real.exp (-v)) atTop (𝓝 0) :=
                Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1 |>.congr (by intro v; simp)
              have hcomp := hc.comp (tendsto_id.const_mul_atTop ht)
              have hsc := hcomp.const_mul (4 / t)
              rw [mul_zero] at hsc
              refine hsc.congr (fun u => ?_)
              simp only [Function.comp_apply, id_eq, Real.exp_neg]
              field_simp [ht.ne']
            have h2 : Tendsto (fun u : ℝ => (4 * (Real.pi / (4 * t))) / Real.exp (t * u))
                atTop (𝓝 0) :=
              tendsto_const_nhds.div_atTop
                (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop ht))
            have hadd := h1.add h2
            rw [add_zero] at hadd
            refine hadd.congr' ?_
            filter_upwards [eventually_ge_atTop (0 : ℝ)] with u hu
            rw [abs_of_nonneg hu]
            ring
          refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlin_exp ?_ ?_
          · filter_upwards [hbig] with u hu; exact hu.2.1
          · filter_upwards [hbig] with u hu; exact hu.2.2
        have hp := hratio.pow n
        rw [zero_pow hn.ne'] at hp
        simpa using (hp.const_mul _).const_mul |y₀|
      have hcomp_decay := hdecay.comp hx_tend
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hcomp_decay
        (.of_forall fun _ => norm_nonneg _) ?_
      filter_upwards [hx_tend.eventually_gt_atTop 0] with R hRpos
      have hx_ne : x_fn R ≠ 0 := fun h0 => by simp [h0] at hRpos
      rw [norm_smul, Complex.norm_I, one_mul]
      refine (intervalIntegral.norm_integral_le_of_norm_le_const
        (C := (2 * Real.pi)⁻¹ * (4 * Real.pi)⁻¹ ^ n * Real.exp (|s| * Real.pi / (4 * t)) *
          ((|x_fn R| + Real.pi / (4 * t)) / |Real.sinh (t * x_fn R)|) ^ n)
        fun y hy => ?_).trans_eq ?_
      · have hy_abs : |y| ≤ Real.pi / (4 * t) := by
          have : |y| ≤ |y₀| := by
            rcases Set.mem_uIoc.mp hy with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [abs_le]
            · constructor <;> linarith [neg_abs_le y₀, le_abs_self y₀]
            · constructor <;> linarith [neg_abs_le y₀, le_abs_self y₀]
          linarith [hy₀_abs]
        exact norm_heatKernelIntegrand_vert hn ht z s hx_ne hy_abs
      · have hsinh_abs : |Real.sinh (t * |x_fn R|)| = |Real.sinh (t * x_fn R)| := by
          rcases le_or_gt 0 (x_fn R) with hx | hx
          · rw [abs_of_nonneg hx]
          · rw [abs_of_neg hx, mul_neg, Real.sinh_neg, abs_neg]
        simp only [Function.comp_apply, sub_zero, hy₀_abs, abs_abs, hsinh_abs]
        ring
    exact tendsto_zero_iff_norm_tendsto_zero.mpr hnorm0
  have h1 := intervalIntegral_tendsto_integral hint0 tendsto_neg_atTop_atBot tendsto_id
  have h2 := intervalIntegral_tendsto_integral hint_y0 tendsto_neg_atTop_atBot tendsto_id
  have hv_pos := hvert (fun R => R)
    (tendsto_atTop_mono (fun R => le_abs_self R) tendsto_id)
  have hv_neg := hvert (fun R => -R)
    (tendsto_atTop_mono (fun R => by simp [le_abs_self]) tendsto_id)
  have hdiff : Tendsto (fun R : ℝ =>
      (∫ x : ℝ in -R..R, heatKernelIntegrand n t z s (x : ℂ)) -
        (∫ x : ℝ in -R..R, heatKernelIntegrand n t z s ((x : ℂ) + (y₀ : ℂ) * Complex.I)))
      atTop (𝓝 0) := by
    have hsub : ∀ᶠ R : ℝ in atTop,
        (∫ x : ℝ in -R..R, heatKernelIntegrand n t z s (x : ℂ)) -
          (∫ x : ℝ in -R..R, heatKernelIntegrand n t z s ((x : ℂ) + (y₀ : ℂ) * Complex.I)) =
          Complex.I • (∫ y : ℝ in 0..y₀,
            heatKernelIntegrand n t z s (((-R : ℝ) : ℂ) + (y : ℂ) * Complex.I)) -
          Complex.I • (∫ y : ℝ in 0..y₀,
            heatKernelIntegrand n t z s ((R : ℂ) + (y : ℂ) * Complex.I)) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
      have hc := hcauchy R hR
      linear_combination hc
    have hlim := (hv_neg.sub hv_pos).congr' (hsub.mono fun _ h => h.symm)
    simpa using hlim
  have hdiff2 : Tendsto (fun R : ℝ =>
      (∫ x : ℝ in -R..R, heatKernelIntegrand n t z s (x : ℂ)) -
        (∫ x : ℝ in -R..R, heatKernelIntegrand n t z s ((x : ℂ) + (y₀ : ℂ) * Complex.I)))
      atTop
      (𝓝 ((∫ x : ℝ, heatKernelIntegrand n t z s (x : ℂ)) -
        (∫ x : ℝ, heatKernelIntegrand n t z s ((x : ℂ) + (y₀ : ℂ) * Complex.I)))) :=
    h1.sub h2
  exact sub_eq_zero.mp (tendsto_nhds_unique hdiff2 hdiff)

/-- The Gaveau–Hulanicki heat kernel $p_t(z, s)$ satisfies the exponential decay bound
$|p_t(z, s)| \le C_n t^{-(n+1)} e^{-A(|z|^2 + |s|)/t}$ with $A = \pi / 96 > 0$ (`main.tex:208`). -/
theorem heatKernel_bound (n : ℕ) (hn : 0 < n) :
    ∃ C > 0, ∀ {t : ℝ}, 0 < t → ∀ p : HeisenbergGroup n,
      |heatKernel n t p| ≤
        C * t ^ (-(n + 1 : ℤ)) *
          Real.exp (-(Real.pi / 96) * (heisenbergNormSq p.z + |p.s|) / t) := by
  let C : ℝ := (2 * Real.pi)⁻¹ * (2 / Real.pi) ^ n * (4 / (n : ℝ))
  refine ⟨C, by positivity, fun {t} ht p => ?_⟩
  rw [heatKernel_eq]
  simp only [not_le.mpr ht, ↓reduceIte]
  have hshift := heatKernel_contour_shift hn ht p.z p.s
  dsimp only at hshift
  set y₀ : ℝ := if 0 ≤ p.s then -(Real.pi / (4 * t)) else Real.pi / (4 * t)
  have hint_dom : Integrable (fun x : ℝ =>
      (2 * Real.pi)⁻¹ * (2 / Real.pi) ^ n * t ^ (-(n : ℤ)) *
        Real.exp (-((n : ℝ) * t * |x| / 2)) *
        Real.exp (-(Real.pi / 96) * (heisenbergNormSq p.z + |p.s|) / t)) volume :=
    ((integrable_rexp_neg_mul_abs (by positivity : 0 < (n : ℝ) * t / 2)).congr
      (by filter_upwards with x; congr 1; ring)).const_mul _ |>.mul_const _
  have hint_f : Integrable
      (fun x : ℝ => heatKernelIntegrand n t p.z p.s ((x : ℂ) + (y₀ : ℂ) * Complex.I)) volume := by
    have hcont : Continuous
        (fun x : ℝ => heatKernelIntegrand n t p.z p.s ((x : ℂ) + (y₀ : ℂ) * Complex.I)) := by
      have hy₀_abs : |y₀| = Real.pi / (4 * t) := by
        dsimp only [y₀]; split_ifs <;> simp [abs_of_pos (by positivity : 0 < Real.pi / (4 * t))]
      exact (continuousOn_heatKernelIntegrand n ht p.z p.s).comp_continuous
        (Complex.continuous_ofReal.add continuous_const) fun x => by
          simp only [Set.mem_ofPred_eq, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
            Complex.ofReal_re, Complex.I_re, Complex.I_im, mul_zero, add_zero, mul_one, zero_add,
            hy₀_abs]
          rw [div_lt_div_iff₀ (by positivity) (by positivity)]
          nlinarith [Real.pi_pos]
    exact hint_dom.mono' hcont.aestronglyMeasurable
      (.of_forall fun x => norm_heatKernelIntegrand_shift ht p.z p.s x)
  calc |(∫ lam : ℝ, heatKernelIntegrand n t p.z p.s (lam : ℂ)).re|
      ≤ ‖∫ x : ℝ, heatKernelIntegrand n t p.z p.s ((x : ℂ) + (y₀ : ℂ) * Complex.I)‖ := by
        rw [hshift]; exact Complex.abs_re_le_norm _
    _ ≤ ∫ x : ℝ, ‖heatKernelIntegrand n t p.z p.s ((x : ℂ) + (y₀ : ℂ) * Complex.I)‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ x : ℝ, (2 * Real.pi)⁻¹ * (2 / Real.pi) ^ n * t ^ (-(n : ℤ)) *
          Real.exp (-((n : ℝ) * t * |x| / 2)) *
          Real.exp (-(Real.pi / 96) * (heisenbergNormSq p.z + |p.s|) / t) :=
        integral_mono hint_f.norm hint_dom (norm_heatKernelIntegrand_shift ht p.z p.s)
    _ = (2 * Real.pi)⁻¹ * (2 / Real.pi) ^ n * t ^ (-(n : ℤ)) *
          Real.exp (-(Real.pi / 96) * (heisenbergNormSq p.z + |p.s|) / t) *
          ∫ x : ℝ, Real.exp (-((n : ℝ) * t / 2) * |x|) := by
        rw [← integral_const_mul]
        refine integral_congr_ae (.of_forall fun x => ?_)
        dsimp only
        rw [show -((n : ℝ) * t / 2) * |x| = -((n : ℝ) * t * |x| / 2) by ring]
        ring
    _ = (2 * Real.pi)⁻¹ * (2 / Real.pi) ^ n * t ^ (-(n : ℤ)) *
          Real.exp (-(Real.pi / 96) * (heisenbergNormSq p.z + |p.s|) / t) *
          (2 / ((n : ℝ) * t / 2)) := by
        rw [integral_rexp_neg_mul_abs (by positivity)]
    _ = C * t ^ (-(n + 1 : ℤ)) *
          Real.exp (-(Real.pi / 96) * (heisenbergNormSq p.z + |p.s|) / t) := by
        have htz : t ^ (-(n + 1 : ℤ)) = t ^ (-(n : ℤ)) * t⁻¹ := by
          rw [neg_add, zpow_add₀ ht.ne', zpow_neg_one]
        rw [htz]
        dsimp only [C]
        field_simp [ht.ne', Real.pi_ne_zero]
        ring

private lemma heatKernelIntegrand_conj (n : ℕ) (t : ℝ) (z : Fin n → ℂ) (s : ℝ) (lam : ℝ) :
    starRingEnd ℂ (heatKernelIntegrand n t z s (lam : ℂ)) =
      heatKernelIntegrand n t z s ((-lam : ℝ) : ℂ) := by
  rw [heatKernelIntegrand_eq, heatKernelIntegrand_eq]
  have hneg : ((-lam : ℝ) : ℂ) = -(lam : ℂ) := Complex.ofReal_neg lam
  have h2pi : (2 * (Real.pi : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) := by push_cast; rfl
  have h4pi : (4 * (Real.pi : ℂ)) = ((4 * Real.pi : ℝ) : ℂ) := by push_cast; rfl
  have h14 : (1 / 4 : ℂ) = ((1 / 4 : ℝ) : ℂ) := by push_cast; rfl
  rw [h2pi, h4pi, h14]
  by_cases h0 : lam = 0
  · subst h0
    simp [map_ofNat, Complex.conj_ofReal, ← Complex.exp_conj]
  · have h0' : (-lam : ℝ) ≠ 0 := neg_ne_zero.mpr h0
    have hlam0 : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h0
    have hlam0' : ((-lam : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h0'
    simp only [hlam0, hlam0', ↓reduceIte]
    have hsinh : starRingEnd ℂ (Complex.sinh ((t : ℂ) * (lam : ℂ))) =
        Complex.sinh ((t : ℂ) * (lam : ℂ)) := by
      have : (t : ℂ) * (lam : ℂ) = ((t * lam : ℝ) : ℂ) := by push_cast; rfl
      rw [this, ← Complex.ofReal_sinh, Complex.conj_ofReal]
    have hcosh : starRingEnd ℂ (Complex.cosh ((t : ℂ) * (lam : ℂ))) =
        Complex.cosh ((t : ℂ) * (lam : ℂ)) := by
      have : (t : ℂ) * (lam : ℂ) = ((t * lam : ℝ) : ℂ) := by push_cast; rfl
      rw [this, ← Complex.ofReal_cosh, Complex.conj_ofReal]
    have hsinh_neg : Complex.sinh ((t : ℂ) * ((-lam : ℝ) : ℂ)) =
        -Complex.sinh ((t : ℂ) * (lam : ℂ)) := by
      rw [hneg, mul_neg, Complex.sinh_neg]
    have hcosh_neg : Complex.cosh ((t : ℂ) * ((-lam : ℝ) : ℂ)) =
        Complex.cosh ((t : ℂ) * (lam : ℂ)) := by
      rw [hneg, mul_neg, Complex.cosh_neg]
    have h1_conj : starRingEnd ℂ (Complex.exp (-Complex.I * (s : ℂ) * (lam : ℂ))) =
        Complex.exp (-Complex.I * (s : ℂ) * ((-lam : ℝ) : ℂ)) := by
      rw [← Complex.exp_conj]
      congr 1
      simp only [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal, hneg]
      ring
    have h2_conj : starRingEnd ℂ ((lam : ℂ) / Complex.sinh ((t : ℂ) * (lam : ℂ))) =
        ((-lam : ℝ) : ℂ) / Complex.sinh ((t : ℂ) * ((-lam : ℝ) : ℂ)) := by
      rw [map_div₀, Complex.conj_ofReal, hsinh, hsinh_neg, hneg, neg_div_neg_eq]
    have h3_conj : starRingEnd ℂ ((lam : ℂ) * Complex.cosh ((t : ℂ) * (lam : ℂ)) /
        Complex.sinh ((t : ℂ) * (lam : ℂ))) =
        ((-lam : ℝ) : ℂ) * Complex.cosh ((t : ℂ) * ((-lam : ℝ) : ℂ)) /
          Complex.sinh ((t : ℂ) * ((-lam : ℝ) : ℂ)) := by
      rw [map_div₀, map_mul, Complex.conj_ofReal, hcosh, hsinh, hcosh_neg, hsinh_neg, hneg,
        neg_mul, neg_div_neg_eq]
    rw [map_mul, map_mul, map_mul, map_mul, map_inv₀, map_pow, map_inv₀, map_pow,
      Complex.conj_ofReal, Complex.conj_ofReal, h1_conj, h2_conj, ← Complex.exp_conj,
      map_mul, map_mul, map_neg, Complex.conj_ofReal, h3_conj, Complex.conj_ofReal]

lemma ofReal_heatKernel_eq_integral {n : ℕ} (_hn : 0 < n) {t : ℝ} (ht : 0 < t)
    (z : Fin n → ℂ) (s : ℝ) :
    ((heatKernel n t ⟨z, s⟩ : ℝ) : ℂ) =
      ∫ lam : ℝ, heatKernelIntegrand n t z s (lam : ℂ) := by
  rw [heatKernel_eq]
  simp only [not_le.mpr ht, ↓reduceIte]
  set I := ∫ lam : ℝ, heatKernelIntegrand n t z s (lam : ℂ)
  have hconj : starRingEnd ℂ I = I := by
    calc starRingEnd ℂ I
        = ∫ lam : ℝ, starRingEnd ℂ (heatKernelIntegrand n t z s (lam : ℂ)) :=
          (integral_conj (f := fun lam : ℝ => heatKernelIntegrand n t z s (lam : ℂ))).symm
      _ = ∫ lam : ℝ, heatKernelIntegrand n t z s ((-lam : ℝ) : ℂ) :=
          integral_congr_ae (.of_forall fun lam => heatKernelIntegrand_conj n t z s lam)
      _ = I :=
          integral_neg_eq_self (fun lam : ℝ => heatKernelIntegrand n t z s (lam : ℂ)) volume
  have him : I.im = 0 := by
    have := congrArg Complex.im hconj
    simp only [Complex.conj_im] at this
    linarith
  exact Complex.ext rfl (by simp [him])

private lemma continuous_heisenbergNormSq {n : ℕ} :
    Continuous (fun z : Fin n → ℂ => heisenbergNormSq z) := by
  have h : (fun z : Fin n → ℂ => heisenbergNormSq z) = fun z => ∑ j : Fin n, ‖z j‖ ^ 2 := rfl
  rw [h]
  fun_prop

/-- Exponential-decay integrability on $H^n$: any measurable function bounded by
$C e^{-\alpha (|z|^2 + |s|)}$ with $\alpha > 0$ belongs to $L^1(H^n) \cap L^2(H^n)$. -/
theorem integrable_exp_decay_heisenberg {n : ℕ} {f : HeisenbergGroup n → ℂ}
    (hf_meas : AEStronglyMeasurable f volume) {α C : ℝ} (hα : 0 < α)
    (hf : ∀ p : HeisenbergGroup n, ‖f p‖ ≤ C * Real.exp (-α * (heisenbergNormSq p.z + |p.s|))) :
    Integrable f volume := by
  let g : (Fin n → ℂ) × ℝ → ℝ := fun q =>
    C * Real.exp (-α * heisenbergNormSq q.1) * Real.exp (-α * |q.2|)
  have hg_int : Integrable g (volume.prod volume) := by
    have hz : Integrable (fun z : Fin n → ℂ => C * Real.exp (-α * heisenbergNormSq z)) volume := by
      have hgauss :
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
      exact hgauss.const_mul C
    exact hz.mul_prod (integrable_rexp_neg_mul_abs hα)
  have hmp := HeisenbergGroup.measurePreserving_equivProd n
  rw [← hmp.symm.integrable_comp_emb
    (HeisenbergGroup.measurableEquivProd n).symm.measurableEmbedding]
  refine hg_int.mono' (hf_meas.comp_quasiMeasurePreserving hmp.symm.quasiMeasurePreserving)
    (.of_forall fun ⟨z, s⟩ => ?_)
  simp only [Function.comp_apply, g, HeisenbergGroup.measurableEquivProd_symm_apply]
  refine (hf ⟨z, s⟩).trans_eq ?_
  rw [mul_assoc, ← Real.exp_add]
  congr 2; ring

theorem memLp_exp_decay_heisenberg {n : ℕ} {f : HeisenbergGroup n → ℂ}
    (hf_meas : AEStronglyMeasurable f volume) {α C : ℝ} (hα : 0 < α)
    (hf : ∀ p : HeisenbergGroup n, ‖f p‖ ≤ C * Real.exp (-α * (heisenbergNormSq p.z + |p.s|))) :
    MemLp f 2 volume := by
  have hC0 : 0 ≤ C := by
    have := hf 1
    simp only [HeisenbergGroup.one_z, heisenbergNormSq_zero, HeisenbergGroup.one_s, abs_zero,
      add_zero, mul_zero, Real.exp_zero, mul_one] at this
    exact (norm_nonneg _).trans this
  have hint_sq : Integrable (fun p : HeisenbergGroup n => ‖f p‖ ^ 2) volume := by
    have hcont_dom : Continuous (fun p : HeisenbergGroup n =>
        C ^ 2 * Real.exp (-(2 * α) * (heisenbergNormSq p.z + |p.s|))) :=
      continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul
        ((continuous_heisenbergNormSq.comp (HeisenbergGroup.continuous_z n)).add
          (HeisenbergGroup.continuous_s n).abs)))
    have hdom : Integrable (fun p : HeisenbergGroup n =>
        ((C ^ 2 * Real.exp (-(2 * α) * (heisenbergNormSq p.z + |p.s|)) : ℝ) : ℂ)) volume :=
      integrable_exp_decay_heisenberg
        (Complex.continuous_ofReal.aestronglyMeasurable.comp_measurable hcont_dom.measurable)
        (by positivity : 0 < 2 * α) (fun p => by
          rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)])
    refine (hdom.norm).mono' (hf_meas.norm.pow 2) (.of_forall fun p => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    calc ‖f p‖ ^ 2 ≤ (C * Real.exp (-α * (heisenbergNormSq p.z + |p.s|))) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (hf p) 2
      _ = C ^ 2 * Real.exp (-(2 * α) * (heisenbergNormSq p.z + |p.s|)) := by
          rw [mul_pow, ← Real.exp_nat_mul]; congr 2; ring
  exact (memLp_two_iff_integrable_sq_norm hf_meas).mpr hint_sq

theorem continuous_heatKernel {n : ℕ} (hn : 0 < n) {t : ℝ} (ht : 0 < t) :
    Continuous (heatKernel n t) := by
  have hc_int : Continuous (fun q : (Fin n → ℂ) × ℝ =>
      (∫ lam : ℝ, heatKernelIntegrand n t q.1 q.2 (lam : ℂ)).re) := by
    refine Complex.continuous_re.comp (continuous_of_dominated
      (F := fun (q : (Fin n → ℂ) × ℝ) (lam : ℝ) => heatKernelIntegrand n t q.1 q.2 (lam : ℂ))
      (bound := fun lam => ‖heatKernelIntegrand n t 0 0 (lam : ℂ)‖)
      ?_ ?_ ?_ ?_)
    · intro q
      have hcont : Continuous (fun lam : ℝ => heatKernelIntegrand n t q.1 q.2 (lam : ℂ)) :=
        (continuousOn_heatKernelIntegrand n ht q.1 q.2).comp_continuous
          Complex.continuous_ofReal fun lam => by
            simp only [Set.mem_ofPred_eq, Complex.ofReal_im, abs_zero]
            positivity
      exact hcont.aestronglyMeasurable
    · intro q
      filter_upwards with lam
      let cothTerm : ℂ := if (lam : ℂ) = 0 then (t : ℂ)⁻¹ else
        (lam : ℂ) * Complex.cosh ((t : ℂ) * (lam : ℂ)) / Complex.sinh ((t : ℂ) * (lam : ℂ))
      have hre : (-(1 / 4 : ℂ) * cothTerm * (heisenbergNormSq q.1 : ℂ)).re ≤ 0 := by
        dsimp only [cothTerm]
        by_cases h0 : lam = 0
        · subst h0
          simp only [Complex.ofReal_zero, ↓reduceIte]
          have : (-(1 / 4 : ℂ) * (t : ℂ)⁻¹ * (heisenbergNormSq q.1 : ℂ)).re =
              -(1 / 4 : ℝ) * t⁻¹ * heisenbergNormSq q.1 := by
            simp [Complex.mul_re]
          rw [this]
          have := heisenbergNormSq_nonneg q.1
          nlinarith [inv_pos.mpr ht]
        · have hlam0 : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h0
          simp only [hlam0, ↓reduceIte]
          have hpos : 0 ≤ ((lam : ℂ) * Complex.cosh ((t : ℂ) * (lam : ℂ)) /
              Complex.sinh ((t : ℂ) * (lam : ℂ))).re := by
            have htx : ((lam : ℂ) * Complex.cosh ((t : ℂ) * (lam : ℂ)) /
                Complex.sinh ((t : ℂ) * (lam : ℂ))) =
                (((lam * Real.cosh (t * lam) / Real.sinh (t * lam) : ℝ) : ℂ)) := by
              push_cast; simp
            rw [htx, Complex.ofReal_re]
            have h1 : 0 ≤ (t * lam) * Real.sinh (t * lam) * Real.cosh (t * lam) :=
              nonneg_mul_sinh_mul_cosh (t * lam)
            have hsh_sq : 0 ≤ Real.sinh (t * lam) ^ 2 := sq_nonneg _
            have hdiv : lam * Real.cosh (t * lam) / Real.sinh (t * lam) =
                (t * lam * Real.sinh (t * lam) * Real.cosh (t * lam)) /
                  (t * Real.sinh (t * lam) ^ 2) := by
              have hsh0 : Real.sinh (t * lam) ≠ 0 :=
                mt (fun h => Real.sinh_inj.mp (h.trans Real.sinh_zero.symm))
                  (mul_ne_zero ht.ne' h0)
              field_simp [ht.ne', hsh0]
            rw [hdiv]
            exact div_nonneg h1 (mul_nonneg ht.le hsh_sq)
          have hre' : (-(1 / 4 : ℂ) * ((lam : ℂ) * Complex.cosh ((t : ℂ) * (lam : ℂ)) /
              Complex.sinh ((t : ℂ) * (lam : ℂ))) * (heisenbergNormSq q.1 : ℂ)).re =
              -(1 / 4 : ℝ) * ((lam : ℂ) * Complex.cosh ((t : ℂ) * (lam : ℂ)) /
                Complex.sinh ((t : ℂ) * (lam : ℂ))).re * heisenbergNormSq q.1 := by
            simp [Complex.mul_re]
          rw [hre']
          have := heisenbergNormSq_nonneg q.1
          nlinarith
      have hexp1 : ‖Complex.exp (-Complex.I * (q.2 : ℂ) * (lam : ℂ))‖ = 1 := by
        rw [show -Complex.I * (q.2 : ℂ) * (lam : ℂ) =
            (((-(q.2 * lam) : ℝ) : ℂ)) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I]
      have hexp2 : ‖Complex.exp (-(1 / 4 : ℂ) * cothTerm * (heisenbergNormSq q.1 : ℂ))‖ ≤ 1 := by
        rw [Complex.norm_exp, ← Real.exp_zero]
        exact Real.exp_le_exp.mpr hre
      have h0_eq : ‖heatKernelIntegrand n t 0 0 (lam : ℂ)‖ =
          ‖(2 * Real.pi : ℂ)⁻¹‖ * ‖((4 * Real.pi : ℂ)⁻¹) ^ n‖ *
            ‖(if (lam : ℂ) = 0 then (t : ℂ)⁻¹ else
              (lam : ℂ) / Complex.sinh ((t : ℂ) * (lam : ℂ))) ^ n‖ := by
        rw [heatKernelIntegrand_eq]
        simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero,
          heisenbergNormSq_zero, mul_one, norm_mul]
      rw [heatKernelIntegrand_eq, h0_eq]
      simp only [norm_mul, hexp1, mul_one]
      have hcoth : cothTerm = if (lam : ℂ) = 0 then (t : ℂ)⁻¹ else
          (lam : ℂ) * Complex.cosh ((t : ℂ) * (lam : ℂ)) /
            Complex.sinh ((t : ℂ) * (lam : ℂ)) := rfl
      rw [← hcoth]
      refine (mul_le_mul_of_nonneg_left hexp2 (by positivity)).trans_eq (mul_one _)
    · exact (heatKernelIntegrand_real_integrable hn ht 0 0).norm
    · refine Filter.Eventually.of_forall fun lam => ?_
      have hfun : (fun q : (Fin n → ℂ) × ℝ => heatKernelIntegrand n t q.1 q.2 (lam : ℂ)) =
          fun q => (2 * Real.pi : ℂ)⁻¹ * Complex.exp (-Complex.I * (q.2 : ℂ) * (lam : ℂ)) *
            ((4 * Real.pi : ℂ)⁻¹) ^ n *
            (if (lam : ℂ) = 0 then (t : ℂ)⁻¹ else
              (lam : ℂ) / Complex.sinh ((t : ℂ) * (lam : ℂ))) ^ n *
            Complex.exp (-(1 / 4 : ℂ) *
              (if (lam : ℂ) = 0 then (t : ℂ)⁻¹ else
                (lam : ℂ) * Complex.cosh ((t : ℂ) * (lam : ℂ)) /
                  Complex.sinh ((t : ℂ) * (lam : ℂ))) *
              (heisenbergNormSq q.1 : ℂ)) := by
        ext q; exact heatKernelIntegrand_eq n t q.1 q.2 (lam : ℂ)
      rw [hfun]
      have hc_z : Continuous (fun q : (Fin n → ℂ) × ℝ => (heisenbergNormSq q.1 : ℂ)) :=
        Complex.continuous_ofReal.comp (continuous_heisenbergNormSq.comp continuous_fst)
      have hc_s : Continuous (fun q : (Fin n → ℂ) × ℝ => (q.2 : ℂ)) :=
        Complex.continuous_ofReal.comp continuous_snd
      exact (((continuous_const.mul (Complex.continuous_exp.comp
        ((continuous_const.mul hc_s).mul continuous_const))).mul
        continuous_const).mul continuous_const).mul
        (Complex.continuous_exp.comp (continuous_const.mul hc_z))
  have hcomp : heatKernel n t =
      (fun q : (Fin n → ℂ) × ℝ => (∫ lam : ℝ, heatKernelIntegrand n t q.1 q.2 (lam : ℂ)).re) ∘
        HeisenbergGroup.homeomorphProd n := by
    ext p
    rw [heatKernel_eq]
    simp only [not_le.mpr ht, ↓reduceIte, Function.comp_apply, HeisenbergGroup.homeomorphProd_apply]
  rw [hcomp]
  exact hc_int.comp (HeisenbergGroup.homeomorphProd n).continuous

theorem heatKernel_integrable {n : ℕ} (hn : 0 < n) {t : ℝ} (ht : 0 < t) :
    Integrable (fun p : HeisenbergGroup n => (heatKernel n t p : ℂ)) volume := by
  obtain ⟨C, _, hC⟩ := heatKernel_bound n hn
  refine integrable_exp_decay_heisenberg
    (Complex.continuous_ofReal.comp (continuous_heatKernel hn ht)).aestronglyMeasurable
    (by positivity : 0 < (Real.pi / 96) / t) (C := C * t ^ (-(n + 1 : ℤ))) (fun p => ?_)
  rw [Complex.norm_real]
  refine (hC ht p).trans_eq ?_
  congr 2; ring

theorem heatKernel_memLp {n : ℕ} (hn : 0 < n) {t : ℝ} (ht : 0 < t) :
    MemLp (fun p : HeisenbergGroup n => (heatKernel n t p : ℂ)) 2 volume := by
  obtain ⟨C, _, hC⟩ := heatKernel_bound n hn
  refine memLp_exp_decay_heisenberg
    (Complex.continuous_ofReal.comp (continuous_heatKernel hn ht)).aestronglyMeasurable
    (by positivity : 0 < (Real.pi / 96) / t) (C := C * t ^ (-(n + 1 : ℤ))) (fun p => ?_)
  rw [Complex.norm_real]
  refine (hC ht p).trans_eq ?_
  congr 2; ring

theorem heatKernel_inv {n : ℕ} (t : ℝ) (p : HeisenbergGroup n) :
    heatKernel n t p⁻¹ = heatKernel n t p := by
  by_cases ht : t ≤ 0
  · simp [heatKernel_eq, ht]
  · rw [heatKernel_eq, heatKernel_eq]
    simp only [ht, ↓reduceIte]
    have hnorm : heisenbergNormSq p⁻¹.z = heisenbergNormSq p.z := by
      simp [heisenbergNormSq_eq, HeisenbergGroup.inv_z]
    have hs : p⁻¹.s = -p.s := HeisenbergGroup.inv_s p
    have hint : ∀ lam : ℝ, heatKernelIntegrand n t p⁻¹.z p⁻¹.s (lam : ℂ) =
        heatKernelIntegrand n t p.z p.s ((-lam : ℝ) : ℂ) := fun lam => by
      rw [heatKernelIntegrand_eq, heatKernelIntegrand_eq, hnorm, hs]
      by_cases h0 : lam = 0
      · subst h0; simp
      · have h0' : (-lam : ℝ) ≠ 0 := neg_ne_zero.mpr h0
        have hc0 : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h0
        have hc0' : ((-lam : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h0'
        simp only [hc0, hc0', ↓reduceIte]
        push_cast
        have hsinh : Complex.sinh ((t : ℂ) * -(lam : ℂ)) = -Complex.sinh ((t : ℂ) * (lam : ℂ)) := by
          rw [mul_neg, Complex.sinh_neg]
        have hcosh : Complex.cosh ((t : ℂ) * -(lam : ℂ)) = Complex.cosh ((t : ℂ) * (lam : ℂ)) := by
          rw [mul_neg, Complex.cosh_neg]
        have hsimp : -(lam : ℂ) * Complex.cosh ((t : ℂ) * (lam : ℂ)) /
            -Complex.sinh ((t : ℂ) * (lam : ℂ)) =
            (lam : ℂ) * Complex.cosh ((t : ℂ) * (lam : ℂ)) /
              Complex.sinh ((t : ℂ) * (lam : ℂ)) := by
          rw [neg_mul, neg_div_neg_eq]
        rw [hsinh, hcosh, neg_div_neg_eq, hsimp,
          show -Complex.I * -(p.s : ℂ) * (lam : ℂ) = -Complex.I * (p.s : ℂ) * -(lam : ℂ) by ring]
    simp_rw [hint]
    exact congrArg Complex.re
      (integral_neg_eq_self (fun lam : ℝ => heatKernelIntegrand n t p.z p.s (lam : ℂ)) volume)

end Papers.thangavelu_hardys_theorem_heisenberg_group_2001

end

