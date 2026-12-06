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

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.PhragmenLindelof
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.RingTheory.Polynomial.Hermite.Gaussian
import Papers.thangavelu_hardys_theorem_heisenberg_group_2001.ClassicalHardy
import Papers.thangavelu_hardys_theorem_heisenberg_group_2001.HermiteFunctions

/-!
# Hardy's Theorem for Hermite Expansions (Theorem 2.2)

This module proves **Theorem 2.2** (`main.tex:317-321`) — the uncertainty principle for Hermite
expansions on $\mathbb{R}^n$: if $|f(x)| \le C e^{-a|x|^2}$ and
$|\langle f, \Phi_\alpha \rangle| \le C e^{-b(2|\alpha|+n)}$ with $a \tanh(b) > 1/2$, then
$f = 0$ almost everywhere.

We establish this via the Bargmann transform
$$F(w) = \pi^{-n/4} \int_{\mathbb{R}^n}
  \exp\!\left(-\frac{1}{2}|x|^2 + \sqrt{2}\, w \cdot x - \frac{1}{2} \sum_{j=1}^n w_j^2\right)
  f(x)\,dx
  = \sum_{\alpha \in \mathbb{N}^n}
      \left(\prod_{j=1}^n \frac{w_j^{\alpha_j}}{\sqrt{\alpha_j!}}\right)
    \langle f, \Phi_\alpha \rangle,$$
comparing its Gaussian decay along $\mathbb{R}^n$ (from $|f(x)| \le C e^{-a|x|^2}$) with its
quadratic exponential growth on $\mathbb{C}^n$ (from the Hermite coefficient bound) via
Phragmén–Lindelöf and Liouville's theorem, then reducing to $L^1 \cap L^2$ Fourier injectivity.
-/

public section

noncomputable section

open MeasureTheory Complex Real Set Filter Topology
open scoped ENNReal FourierTransform InnerProductSpace ComplexInnerProductSpace Polynomial

namespace Papers.thangavelu_hardys_theorem_heisenberg_group_2001

/-! ### 1. Bargmann Gaussian Generating Kernel and Hermite Moments -/

private lemma poly_eval_continuous (P : Polynomial ℝ) : Continuous (fun x : ℝ => P.eval x) := by
  induction P using Polynomial.induction_on with
  | C r => simpa using continuous_const
  | add p q hp hq =>
    have heq : (fun x : ℝ => (p + q).eval x) = fun x => p.eval x + q.eval x :=
      funext fun x => Polynomial.eval_add
    rw [heq]
    exact hp.add hq
  | monomial n r _ =>
    have heq : (fun x : ℝ => (Polynomial.C r * Polynomial.X ^ (n + 1)).eval x) =
        fun x => r * x ^ (n + 1) := funext fun x => by simp
    rw [heq]
    exact continuous_const.mul (continuous_pow (n + 1))

private lemma integrable_poly_rexp_neg_half (P : Polynomial ℝ) :
    Integrable (fun x : ℝ => |P.eval x| * Real.exp (-(x ^ 2 / 2))) volume := by
  have hnorm : ∀ n : ℕ, Integrable (fun x : ℝ => |x| ^ n * Real.exp (-(x ^ 2 / 2))) volume := by
    intro n
    have hpow : Integrable (fun x : ℝ => x ^ (n : ℝ) * Real.exp (-(1 / 2 : ℝ) * x ^ 2)) volume :=
      integrable_rpow_mul_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)
        (by linarith : (-1 : ℝ) < (n : ℝ))
    have hpos : IntegrableOn (fun x : ℝ => |x| ^ n * Real.exp (-(x ^ 2 / 2)))
        (Set.Ici 0) volume := by
      refine hpow.integrableOn.congr_fun (fun x hx => ?_) measurableSet_Ici
      dsimp only
      rw [abs_of_nonneg hx, Real.rpow_natCast]
      congr 2; ring
    have hneg : IntegrableOn (fun x : ℝ => |x| ^ n * Real.exp (-(x ^ 2 / 2)))
        (Set.Iio 0) volume := by
      rw [← (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
        (Homeomorph.neg ℝ).measurableEmbedding]
      simp only [Function.comp_def, neg_sq, abs_neg, Set.neg_preimage, Set.neg_Iio, neg_zero]
      exact hpos.mono_set Set.Ioi_subset_Ici_self
    rw [← integrableOn_univ, ← @Set.Iio_union_Ici _ _ (0 : ℝ)]
    exact hneg.union hpos
  induction P using Polynomial.induction_on with
  | C r =>
    have heq : (fun x : ℝ => |(Polynomial.C r).eval x| * Real.exp (-(x ^ 2 / 2))) =
        fun x => |r| * (|x| ^ 0 * Real.exp (-(x ^ 2 / 2))) := by
      ext x; simp
    rw [heq]
    exact (hnorm 0).const_mul |r|
  | add p q hp hq =>
    have hm : AEStronglyMeasurable
        (fun x : ℝ => |(p + q).eval x| * Real.exp (-(x ^ 2 / 2))) volume :=
      ((poly_eval_continuous (p + q)).abs.mul (by fun_prop)).aestronglyMeasurable
    refine (hp.add hq).mono' hm (.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le)]
    calc |(p + q).eval x| * Real.exp (-(x ^ 2 / 2))
        ≤ (|p.eval x| + |q.eval x|) * Real.exp (-(x ^ 2 / 2)) := by
          gcongr; rw [Polynomial.eval_add]; exact abs_add_le _ _
      _ = |p.eval x| * Real.exp (-(x ^ 2 / 2)) + |q.eval x| * Real.exp (-(x ^ 2 / 2)) := by ring
  | monomial n r _ =>
    have hm : (fun x : ℝ => |(Polynomial.C r * Polynomial.X ^ (n + 1)).eval x| *
          Real.exp (-(x ^ 2 / 2))) =
        fun x => |r| * (|x| ^ (n + 1) * Real.exp (-(x ^ 2 / 2))) := by
      ext x; simp [abs_mul, abs_pow]; ring
    rw [hm]
    exact (hnorm (n + 1)).const_mul |r|

private lemma deriv_iter_neg_sq_poly :
    ∀ k : ℕ, ∃ P : Polynomial ℝ,
      ∀ x : ℝ, deriv^[k] (fun y : ℝ => Real.exp (-(y ^ 2))) x = P.eval x * Real.exp (-(x ^ 2))
  | 0 => ⟨1, fun x => by simp⟩
  | k + 1 => by
    obtain ⟨P, hP⟩ := deriv_iter_neg_sq_poly k
    refine ⟨Polynomial.derivative P - 2 * Polynomial.X * P, fun x => ?_⟩
    have hfun : deriv^[k] (fun y : ℝ => Real.exp (-(y ^ 2))) =
        fun y => P.eval y * Real.exp (-(y ^ 2)) := funext hP
    rw [Function.iterate_succ_apply', hfun]
    have hd : HasDerivAt (fun y : ℝ => P.eval y * Real.exp (-(y ^ 2)))
        ((Polynomial.derivative P).eval x * Real.exp (-(x ^ 2)) +
          P.eval x * ((-2 * x) * Real.exp (-(x ^ 2)))) x := by
      have he : HasDerivAt (fun y : ℝ => Real.exp (-(y ^ 2)))
          ((-2 * x) * Real.exp (-(x ^ 2))) x := by
        have hd1 := (hasDerivAt_pow 2 x).neg
        exact hd1.exp.congr_deriv (by simp; ring)
      exact (P.hasDerivAt x).mul he
    rw [hd.deriv]
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X]
    ring

private lemma integral_cexp_mul_deriv_iter_gaussian (z : ℂ) :
    ∀ k : ℕ,
      ∫ x : ℝ, Complex.exp ((Real.sqrt 2 : ℂ) * z * (x : ℂ)) *
          ((deriv^[k] (fun y : ℝ => Real.exp (-(y ^ 2))) x : ℝ) : ℂ) =
        (-((Real.sqrt 2 : ℂ) * z)) ^ k * (Real.sqrt Real.pi : ℂ) *
          Complex.exp (z ^ 2 / 2) := by
  intro k
  induction k with
  | zero =>
    have heq : (fun x : ℝ => Complex.exp ((Real.sqrt 2 : ℂ) * z * (x : ℂ)) *
          ((deriv^[0] (fun y : ℝ => Real.exp (-(y ^ 2))) x : ℝ) : ℂ)) =
        fun x : ℝ => Complex.exp ((-1 : ℂ) * (x : ℂ) ^ 2 + ((Real.sqrt 2 : ℂ) * z) * (x : ℂ) +
          0) := by
      ext x
      simp only [Function.iterate_zero, id_eq, Complex.ofReal_exp, Complex.ofReal_neg,
        Complex.ofReal_pow]
      rw [← Complex.exp_add]
      congr 1; ring
    rw [heq, integral_cexp_quadratic (b := (-1 : ℂ)) (by norm_num) ((Real.sqrt 2 : ℂ) * z) 0]
    have hpi : ((Real.pi : ℂ) / -(-1 : ℂ)) ^ (1 / 2 : ℂ) = (Real.sqrt Real.pi : ℂ) := by
      rw [neg_neg, div_one, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
        ← Complex.ofReal_cpow Real.pi_pos.le, ← Real.sqrt_eq_rpow]
    have hexp : 0 - ((Real.sqrt 2 : ℂ) * z) ^ 2 / (4 * (-1 : ℂ)) = z ^ 2 / 2 := by
      rw [mul_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
      push_cast; ring
    rw [hpi, hexp, pow_zero, one_mul]
  | succ k ih =>
    obtain ⟨P, hP⟩ := deriv_iter_neg_sq_poly k
    obtain ⟨P1, hP1⟩ := deriv_iter_neg_sq_poly (k + 1)
    have hint_poly_c (Q : Polynomial ℝ) :
        Integrable (fun x : ℝ => Complex.exp ((Real.sqrt 2 : ℂ) * z * (x : ℂ)) *
          ((Q.eval x * Real.exp (-(x ^ 2)) : ℝ) : ℂ)) volume := by
      let R : ℝ := Real.sqrt 2 * ‖z‖
      have hm : AEStronglyMeasurable (fun x : ℝ =>
          Complex.exp ((Real.sqrt 2 : ℂ) * z * (x : ℂ)) *
            ((Q.eval x * Real.exp (-(x ^ 2)) : ℝ) : ℂ)) volume :=
        ((by fun_prop : Continuous fun x : ℝ =>
          Complex.exp ((Real.sqrt 2 : ℂ) * z * (x : ℂ))).mul
            (continuous_ofReal.comp
              ((poly_eval_continuous Q).mul (by fun_prop)))).aestronglyMeasurable
      refine ((integrable_poly_rexp_neg_half Q).const_mul (Real.exp (R ^ 2 / 2))).mono' hm
        (.of_forall fun x => ?_)
      rw [norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs, abs_mul,
        abs_of_pos (Real.exp_pos _)]
      have hre : ((Real.sqrt 2 : ℂ) * z * (x : ℂ)).re ≤ R * |x| := by
        have h1 : ((Real.sqrt 2 : ℂ) * z * (x : ℂ)).re = Real.sqrt 2 * z.re * x := by
          simp [Complex.mul_re]
        rw [h1]
        calc Real.sqrt 2 * z.re * x ≤ |Real.sqrt 2 * z.re * x| := le_abs_self _
          _ = Real.sqrt 2 * |z.re| * |x| := by
              rw [abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
          _ ≤ R * |x| := by dsimp only [R]; gcongr; exact Complex.abs_re_le_norm z
      have hsq_bd : R * |x| - x ^ 2 ≤ R ^ 2 / 2 - x ^ 2 / 2 := by
        nlinarith [sq_nonneg (|x| - R), sq_abs x]
      calc Real.exp ((Real.sqrt 2 : ℂ) * z * (x : ℂ)).re * (|Q.eval x| * Real.exp (-(x ^ 2)))
          ≤ Real.exp (R * |x|) * (|Q.eval x| * Real.exp (-(x ^ 2))) := by gcongr
        _ = |Q.eval x| * Real.exp (R * |x| - x ^ 2) := by
            rw [mul_left_comm, ← Real.exp_add, sub_eq_add_neg]
        _ ≤ |Q.eval x| * Real.exp (R ^ 2 / 2 - x ^ 2 / 2) := by gcongr
        _ = Real.exp (R ^ 2 / 2) * (|Q.eval x| * Real.exp (-(x ^ 2 / 2))) := by
            rw [sub_eq_add_neg, Real.exp_add]; ring
    have huv_int : Integrable (fun x : ℝ => Complex.exp ((Real.sqrt 2 : ℂ) * z * (x : ℂ)) *
        ((deriv^[k] (fun y : ℝ => Real.exp (-(y ^ 2))) x : ℝ) : ℂ)) volume :=
      (hint_poly_c P).congr (.of_forall fun x => by dsimp only; rw [hP x])
    have hu'v_int : Integrable (fun x : ℝ =>
        ((Real.sqrt 2 : ℂ) * z * Complex.exp ((Real.sqrt 2 : ℂ) * z * (x : ℂ))) *
          ((deriv^[k] (fun y : ℝ => Real.exp (-(y ^ 2))) x : ℝ) : ℂ)) volume := by
      simpa only [mul_assoc] using huv_int.const_mul ((Real.sqrt 2 : ℂ) * z)
    have huv'_int : Integrable (fun x : ℝ => Complex.exp ((Real.sqrt 2 : ℂ) * z * (x : ℂ)) *
        ((deriv^[k + 1] (fun y : ℝ => Real.exp (-(y ^ 2))) x : ℝ) : ℂ)) volume :=
      (hint_poly_c P1).congr (.of_forall fun x => by dsimp only; rw [hP1 x])
    have hdiff_u (x : ℝ) :
        HasDerivAt (fun t : ℝ => Complex.exp ((Real.sqrt 2 : ℂ) * z * (t : ℂ)))
          ((Real.sqrt 2 : ℂ) * z * Complex.exp ((Real.sqrt 2 : ℂ) * z * (x : ℂ))) x := by
      have hl : HasDerivAt (fun t : ℝ => (Real.sqrt 2 : ℂ) * z * (t : ℂ))
          ((Real.sqrt 2 : ℂ) * z) x := by
        simpa using ((hasDerivAt_id x).ofReal_comp).const_mul ((Real.sqrt 2 : ℂ) * z)
      exact hl.cexp.congr_deriv (mul_comm _ _)
    have hdiff_v (x : ℝ) :
        HasDerivAt (fun t : ℝ => ((deriv^[k] (fun y : ℝ => Real.exp (-(y ^ 2))) t : ℝ) : ℂ))
          ((deriv^[k + 1] (fun y : ℝ => Real.exp (-(y ^ 2))) x : ℝ) : ℂ) x := by
      have hdR : HasDerivAt (deriv^[k] (fun y : ℝ => Real.exp (-(y ^ 2))))
          (deriv^[k + 1] (fun y : ℝ => Real.exp (-(y ^ 2))) x) x := by
        have hfun : deriv^[k] (fun y : ℝ => Real.exp (-(y ^ 2))) =
            fun y => P.eval y * Real.exp (-(y ^ 2)) := funext hP
        have hdiff_k : DifferentiableAt ℝ (deriv^[k] (fun y : ℝ => Real.exp (-(y ^ 2)))) x := by
          rw [hfun]; exact ((P.differentiableAt).mul (by fun_prop))
        rw [Function.iterate_succ_apply']
        exact hdiff_k.hasDerivAt
      exact hdR.ofReal_comp
    have hibp := integral_mul_deriv_eq_deriv_mul_of_integrable
      (fun x _ => hdiff_u x) (fun x _ => hdiff_v x) huv'_int hu'v_int huv_int
    rw [hibp]
    have hpull : (∫ x : ℝ, ((Real.sqrt 2 : ℂ) * z *
          Complex.exp ((Real.sqrt 2 : ℂ) * z * (x : ℂ))) *
          ((deriv^[k] (fun y : ℝ => Real.exp (-(y ^ 2))) x : ℝ) : ℂ)) =
        ((Real.sqrt 2 : ℂ) * z) * ∫ x : ℝ, Complex.exp ((Real.sqrt 2 : ℂ) * z * (x : ℂ)) *
          ((deriv^[k] (fun y : ℝ => Real.exp (-(y ^ 2))) x : ℝ) : ℂ) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (.of_forall fun x => by dsimp only; ring)
    rw [hpull, ih, pow_succ]
    ring

private def bargmann1D (z : ℂ) (x : ℝ) : ℂ :=
  ((Real.sqrt (Real.sqrt Real.pi))⁻¹ : ℂ) *
    Complex.exp (-((x ^ 2 / 2 : ℝ) : ℂ) + (Real.sqrt 2 : ℂ) * z * (x : ℂ) - z ^ 2 / 2)

private lemma hermiteFun1D_bargmann_moment (k : ℕ) (z : ℂ) :
    ∫ x : ℝ, bargmann1D z x * (hermiteFun1D k x : ℂ) =
      z ^ k / (Real.sqrt (k.factorial : ℝ) : ℂ) := by
  have heq : (fun x : ℝ => bargmann1D z x * (hermiteFun1D k x : ℂ)) =
      fun x : ℝ =>
        ((Real.sqrt (Real.sqrt Real.pi))⁻¹ : ℂ) *
          ((Real.sqrt ((k.factorial : ℝ) * Real.sqrt Real.pi))⁻¹ : ℂ) *
          ((-Real.sqrt 2 : ℝ)⁻¹ ^ k : ℂ) * Complex.exp (-(z ^ 2 / 2)) *
          (Complex.exp ((Real.sqrt 2 : ℂ) * z * (x : ℂ)) *
            ((deriv^[k] (fun y : ℝ => Real.exp (-(y ^ 2))) x : ℝ) : ℂ)) := by
    ext x
    have hderiv := congrArg (fun r : ℝ => (r : ℂ)) (hermiteFun1D_eq_deriv_gaussian k x)
    push_cast at hderiv
    dsimp only [bargmann1D]
    calc ((Real.sqrt (Real.sqrt Real.pi))⁻¹ : ℂ) *
          Complex.exp (-((x ^ 2 / 2 : ℝ) : ℂ) + (Real.sqrt 2 : ℂ) * z * (x : ℂ) - z ^ 2 / 2) *
          (hermiteFun1D k x : ℂ)
        = ((Real.sqrt (Real.sqrt Real.pi))⁻¹ : ℂ) * Complex.exp (-(z ^ 2 / 2)) *
            Complex.exp ((Real.sqrt 2 : ℂ) * z * (x : ℂ)) *
            ((Real.exp (-(x ^ 2 / 2)) : ℂ) * (hermiteFun1D k x : ℂ)) := by
          rw [show -((x ^ 2 / 2 : ℝ) : ℂ) + (Real.sqrt 2 : ℂ) * z * (x : ℂ) - z ^ 2 / 2 =
            -(z ^ 2 / 2) + (Real.sqrt 2 : ℂ) * z * (x : ℂ) + -((x ^ 2 / 2 : ℝ) : ℂ) by ring,
            Complex.exp_add, Complex.exp_add, Complex.ofReal_exp]
          push_cast; ring
      _ = _ := by
          rw [Complex.ofReal_exp, Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_pow,
            Complex.ofReal_ofNat, hderiv]
          push_cast; simp only [inv_neg]; ring
  rw [heq, integral_const_mul, integral_cexp_mul_deriv_iter_gaussian z k]
  have hpi : ((Real.sqrt (Real.sqrt Real.pi))⁻¹ : ℂ) *
      ((Real.sqrt ((k.factorial : ℝ) * Real.sqrt Real.pi))⁻¹ : ℂ) *
      (Real.sqrt Real.pi : ℂ) = (Real.sqrt (k.factorial : ℝ) : ℂ)⁻¹ := by
    have hp1 : (Real.sqrt (Real.sqrt Real.pi) : ℂ) ^ 2 = (Real.sqrt Real.pi : ℂ) := by
      exact_mod_cast Real.sq_sqrt (Real.sqrt_nonneg _)
    have hp2 : Real.sqrt ((k.factorial : ℝ) * Real.sqrt Real.pi) =
        Real.sqrt (k.factorial : ℝ) * Real.sqrt (Real.sqrt Real.pi) :=
      Real.sqrt_mul (Nat.cast_nonneg _) _
    have hs_k : (Real.sqrt (k.factorial : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr (Nat.factorial_pos k)))
    have hs_p : (Real.sqrt (Real.sqrt Real.pi) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_ne_zero'.mpr (Real.sqrt_pos.mpr Real.pi_pos))
    rw [hp2]; push_cast; rw [← hp1]; field_simp [hs_k, hs_p]
  have hexp : Complex.exp (-(z ^ 2 / 2)) * Complex.exp (z ^ 2 / 2) = 1 := by
    rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  have hpow : ((-Real.sqrt 2 : ℝ)⁻¹ ^ k : ℂ) * (-((Real.sqrt 2 : ℂ) * z)) ^ k = z ^ k := by
    have hbase : ((-Real.sqrt 2 : ℝ)⁻¹ : ℂ) * (-((Real.sqrt 2 : ℂ) * z)) = z := by
      have hs2 : (Real.sqrt 2 : ℂ) ≠ 0 := by
        exact_mod_cast (Real.sqrt_ne_zero'.mpr (by norm_num))
      push_cast; field_simp [hs2]
    push_cast at hbase ⊢
    rw [← mul_pow, hbase]
  calc ((Real.sqrt (Real.sqrt Real.pi))⁻¹ : ℂ) *
        ((Real.sqrt ((k.factorial : ℝ) * Real.sqrt Real.pi))⁻¹ : ℂ) *
        ((-Real.sqrt 2 : ℝ)⁻¹ ^ k : ℂ) * Complex.exp (-(z ^ 2 / 2)) *
        ((-((Real.sqrt 2 : ℂ) * z)) ^ k * (Real.sqrt Real.pi : ℂ) * Complex.exp (z ^ 2 / 2))
      = (((Real.sqrt (Real.sqrt Real.pi))⁻¹ : ℂ) *
          ((Real.sqrt ((k.factorial : ℝ) * Real.sqrt Real.pi))⁻¹ : ℂ) *
          (Real.sqrt Real.pi : ℂ)) *
          (((-Real.sqrt 2 : ℝ)⁻¹ ^ k : ℂ) * (-((Real.sqrt 2 : ℂ) * z)) ^ k) *
          (Complex.exp (-(z ^ 2 / 2)) * Complex.exp (z ^ 2 / 2)) := by ring
    _ = (Real.sqrt (k.factorial : ℝ) : ℂ)⁻¹ * z ^ k * 1 := by rw [hpi, hpow, hexp]
    _ = z ^ k / (Real.sqrt (k.factorial : ℝ) : ℂ) := by rw [mul_one, div_eq_mul_inv, mul_comm]

private lemma bargmann1D_memLp (z : ℂ) : MemLp (bargmann1D z) 2 volume := by
  have hcont : Continuous (bargmann1D z) := by unfold bargmann1D; fun_prop
  refine (memLp_two_iff_integrable_sq_norm hcont.aestronglyMeasurable).mpr ?_
  let R : ℝ := Real.sqrt 2 * ‖z‖
  let C0 : ℝ := (Real.sqrt (Real.sqrt Real.pi))⁻¹ ^ 2 * Real.exp (-(z ^ 2 / 2)).re *
    Real.exp (-(z ^ 2 / 2)).re * Real.exp (2 * R ^ 2)
  have hint : Integrable (fun x : ℝ => C0 * Real.exp (-(1 / 2 : ℝ) * x ^ 2)) volume :=
    ((integrable_rpow_mul_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (-1 : ℝ) < 0)).congr (.of_forall fun x => by simp)).const_mul C0
  refine hint.mono' (hcont.aestronglyMeasurable.norm.pow 2) (.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  dsimp only [bargmann1D]
  rw [norm_mul, mul_pow, norm_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity),
    Complex.norm_exp, ← Real.exp_nat_mul]
  simp only [Nat.cast_ofNat]
  have hre : 2 * (-((x ^ 2 / 2 : ℝ) : ℂ) + (Real.sqrt 2 : ℂ) * z * (x : ℂ) - z ^ 2 / 2).re =
      -x ^ 2 + 2 * (Real.sqrt 2 * z.re * x) + (-(z ^ 2 / 2)).re + (-(z ^ 2 / 2)).re := by
    simp [Complex.mul_re, sq]; ring
  rw [hre]
  have hbd_re : 2 * (Real.sqrt 2 * z.re * x) ≤ 2 * (R * |x|) := by
    refine mul_le_mul_of_nonneg_left ?_ zero_le_two
    calc Real.sqrt 2 * z.re * x ≤ |Real.sqrt 2 * z.re * x| := le_abs_self _
      _ = Real.sqrt 2 * |z.re| * |x| := by
          rw [abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      _ ≤ R * |x| := by
          dsimp only [R]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm z) (Real.sqrt_nonneg _))
            (abs_nonneg _)
  have hsq_bd : -x ^ 2 + 2 * (R * |x|) ≤ -(1 / 2 : ℝ) * x ^ 2 + 2 * R ^ 2 := by
    nlinarith [sq_nonneg (|x| - 2 * R), sq_abs x]
  calc (Real.sqrt (Real.sqrt Real.pi))⁻¹ ^ 2 *
        Real.exp (-x ^ 2 + 2 * (Real.sqrt 2 * z.re * x) +
          (-(z ^ 2 / 2)).re + (-(z ^ 2 / 2)).re)
      ≤ (Real.sqrt (Real.sqrt Real.pi))⁻¹ ^ 2 *
          Real.exp (-(1 / 2 : ℝ) * x ^ 2 + 2 * R ^ 2 +
            (-(z ^ 2 / 2)).re + (-(z ^ 2 / 2)).re) := by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity)
    _ = C0 * Real.exp (-(1 / 2 : ℝ) * x ^ 2) := by
        dsimp only [C0]; rw [Real.exp_add, Real.exp_add, Real.exp_add]; ring

private def bargmannKernel (n : ℕ) (w : Fin n → ℂ) (x : Fin n → ℝ) : ℂ :=
  ∏ j : Fin n, bargmann1D (w j) (x j)

private lemma continuous_fintype_prod_C {α X : Type*} [Fintype α] [TopologicalSpace X]
    {f : α → X → ℂ} (hf : ∀ i, Continuous (f i)) :
    Continuous (fun x => ∏ i : α, f i x) := by
  classical
  have h (s : Finset α) : Continuous (fun x => ∏ i ∈ s, f i x) := by
    induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | @insert i s hi hs =>
      have hmul : (fun x => ∏ j ∈ insert i s, f j x) = fun x => f i x * ∏ j ∈ s, f j x :=
        funext fun x => Finset.prod_insert hi
      rw [hmul]; exact (hf i).mul hs
  exact h Finset.univ

private lemma bargmannKernel_memLp (n : ℕ) (w : Fin n → ℂ) :
    MemLp (bargmannKernel n w) 2 volume := by
  have hcont : Continuous (bargmannKernel n w) := by
    unfold bargmannKernel
    exact continuous_fintype_prod_C fun j =>
      (by unfold bargmann1D; fun_prop : Continuous (bargmann1D (w j))).comp (continuous_apply j)
  refine (memLp_two_iff_integrable_sq_norm hcont.aestronglyMeasurable).mpr ?_
  have hprod : Integrable (fun x : Fin n → ℝ => ∏ j : Fin n, ‖bargmann1D (w j) (x j)‖ ^ 2)
      volume :=
    Integrable.fintype_prod (f := fun j (t : ℝ) => ‖bargmann1D (w j) t‖ ^ 2) fun j =>
      (memLp_two_iff_integrable_sq_norm (bargmann1D_memLp (w j)).aestronglyMeasurable).mp
        (bargmann1D_memLp (w j))
  refine hprod.congr (.of_forall fun x => ?_)
  dsimp only [bargmannKernel]; rw [norm_prod, Finset.prod_pow]

private lemma bargmannKernel_conj_inner (n : ℕ) (w : Fin n → ℂ) (α : Fin n → ℕ) :
    ⟪(bargmannKernel_memLp n (fun j => starRingEnd ℂ (w j))).toLp _,
        hermiteFunLp n 1 α⟫_ℂ =
      ∏ j : Fin n, (w j) ^ (α j) / (Real.sqrt ((α j).factorial : ℝ) : ℂ) := by
  rw [MeasureTheory.L2.inner_def]
  have hcongr : (fun x : Fin n → ℝ =>
      ⟪((bargmannKernel_memLp n (fun j => starRingEnd ℂ (w j))).toLp _) x,
        (hermiteFunLp n 1 α) x⟫_ℂ) =ᵐ[volume]
      fun x : Fin n → ℝ =>
        ∏ j : Fin n, (bargmann1D (w j) (x j) * (hermiteFun1D (α j) (x j) : ℂ)) := by
    filter_upwards [(bargmannKernel_memLp n (fun j => starRingEnd ℂ (w j))).coeFn_toLp,
      hermiteFunLp_coeFn one_ne_zero α] with x hxB hxH
    rw [hxB, hxH, RCLike.inner_apply, mul_comm]
    dsimp only [bargmannKernel]
    rw [map_prod]
    have hterm (j : Fin n) : starRingEnd ℂ (bargmann1D (starRingEnd ℂ (w j)) (x j)) =
        bargmann1D (w j) (x j) := by
      dsimp only [bargmann1D]
      rw [map_mul, map_inv₀, Complex.conj_ofReal, ← Complex.exp_conj]
      congr 2
      simp only [map_sub, map_add, map_neg, map_div₀, map_pow, map_mul, map_ofNat,
        Complex.conj_ofReal, Complex.conj_conj]
    simp_rw [hterm]; rw [hermiteFunScaled_one, hermiteFun_def]; push_cast
    rw [Finset.prod_mul_distrib]
  rw [integral_congr_ae hcongr,
    integral_fintype_prod_volume_eq_prod
      (fun j t => bargmann1D (w j) t * (hermiteFun1D (α j) t : ℂ))]
  exact Finset.prod_congr rfl fun j _ => hermiteFun1D_bargmann_moment (α j) (w j)

private lemma bargmann_hasSum {n : ℕ} {f : (Fin n → ℝ) → ℂ} (hf_l2 : MemLp f 2 volume)
    (w : Fin n → ℂ) :
    ∫ x : Fin n → ℝ, bargmannKernel n w x * f x =
      ∑' α : Fin n → ℕ,
        (∏ j : Fin n, (w j) ^ (α j) / (Real.sqrt ((α j).factorial : ℝ) : ℂ)) *
          ∫ x : Fin n → ℝ, f x * (hermiteFun n α x : ℂ) := by
  let gw := (bargmannKernel_memLp n (fun j => starRingEnd ℂ (w j))).toLp _
  let fLp := hf_l2.toLp f
  have hsum := (hermiteBasis n 1 one_ne_zero).hasSum_inner_mul_inner gw fLp
  have hLHS : ⟪gw, fLp⟫_ℂ = ∫ x : Fin n → ℝ, bargmannKernel n w x * f x := by
    rw [MeasureTheory.L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(bargmannKernel_memLp n (fun j => starRingEnd ℂ (w j))).coeFn_toLp,
      hf_l2.coeFn_toLp] with x hxg hxf
    rw [hxg, hxf, RCLike.inner_apply, mul_comm]
    congr 1; dsimp only [bargmannKernel]; rw [map_prod]
    refine Finset.prod_congr rfl fun j _ => ?_
    dsimp only [bargmann1D]
    rw [map_mul, map_inv₀, Complex.conj_ofReal, ← Complex.exp_conj]
    congr 2
    simp only [map_sub, map_add, map_neg, map_div₀, map_pow, map_mul, map_ofNat,
      Complex.conj_ofReal, Complex.conj_conj]
  have hterm (α : Fin n → ℕ) :
      ⟪gw, hermiteBasis n 1 one_ne_zero α⟫_ℂ * ⟪hermiteBasis n 1 one_ne_zero α, fLp⟫_ℂ =
        (∏ j : Fin n, (w j) ^ (α j) / (Real.sqrt ((α j).factorial : ℝ) : ℂ)) *
          ∫ x : Fin n → ℝ, f x * (hermiteFun n α x : ℂ) := by
    rw [coe_hermiteBasis]
    have h1 : ⟪gw, hermiteFunLp n 1 α⟫_ℂ =
        ∏ j : Fin n, (w j) ^ (α j) / (Real.sqrt ((α j).factorial : ℝ) : ℂ) :=
      bargmannKernel_conj_inner n w α
    have h2 : ⟪hermiteFunLp n 1 α, fLp⟫_ℂ =
        ∫ x : Fin n → ℝ, f x * (hermiteFun n α x : ℂ) := by
      rw [MeasureTheory.L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hermiteFunLp_coeFn one_ne_zero α, hf_l2.coeFn_toLp] with x hxH hxf
      rw [hxH, hxf, RCLike.inner_apply, hermiteFunScaled_one, Complex.conj_ofReal, mul_comm]
    rw [h1, h2]
  simp_rw [hterm] at hsum
  rw [← hLHS, hsum.tsum_eq]

/-! ### 2. Series and Integral Bounds on the Bargmann Transform -/

private lemma sum_pow_div_sqrt_factorial_le {θ u : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (hu : 0 ≤ u) :
    Summable (fun k : ℕ => u ^ k / Real.sqrt (k.factorial : ℝ)) ∧
      (∑' k : ℕ, u ^ k / Real.sqrt (k.factorial : ℝ)) ≤
        (Real.sqrt (1 - θ ^ 2))⁻¹ * Real.exp (u ^ 2 / (2 * θ ^ 2)) := by
  have hθ2_lt : θ ^ 2 < 1 := by nlinarith
  have h1θ_pos : 0 < 1 - θ ^ 2 := sub_pos.mpr hθ2_lt
  have hbound_fin (s : Finset ℕ) :
      ∑ k ∈ s, u ^ k / Real.sqrt (k.factorial : ℝ) ≤
        (Real.sqrt (1 - θ ^ 2))⁻¹ * Real.exp (u ^ 2 / (2 * θ ^ 2)) := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq s (fun k => θ ^ k)
      (fun k => (u / θ) ^ k / Real.sqrt (k.factorial : ℝ))
    have hLHS_eq : ∑ k ∈ s, θ ^ k * ((u / θ) ^ k / Real.sqrt (k.factorial : ℝ)) =
        ∑ k ∈ s, u ^ k / Real.sqrt (k.factorial : ℝ) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [div_pow, mul_div_assoc', mul_div_cancel₀ _ (pow_ne_zero k hθ0.ne')]
    have hsum1 : ∑ k ∈ s, (θ ^ k) ^ 2 ≤ (1 - θ ^ 2)⁻¹ := by
      have hgeom : (∑ k ∈ s, (θ ^ 2) ^ k) ≤ ∑' k : ℕ, (θ ^ 2) ^ k :=
        (summable_geometric_of_lt_one (sq_nonneg θ) hθ2_lt).sum_le_tsum s
          (fun _ _ => pow_nonneg (sq_nonneg θ) _)
      rw [tsum_geometric_of_lt_one (sq_nonneg θ) hθ2_lt] at hgeom
      refine (le_of_eq ?_).trans hgeom
      refine Finset.sum_congr rfl fun k _ => by rw [← pow_mul, mul_comm, pow_mul]
    have hsum2 : ∑ k ∈ s, ((u / θ) ^ k / Real.sqrt (k.factorial : ℝ)) ^ 2 ≤
        Real.exp (u ^ 2 / θ ^ 2) := by
      have hexp : ∑ k ∈ s, (u ^ 2 / θ ^ 2) ^ k / (k.factorial : ℝ) ≤ Real.exp (u ^ 2 / θ ^ 2) := by
        rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
        refine (Real.summable_pow_div_factorial (u ^ 2 / θ ^ 2)).sum_le_tsum s
          (fun _ _ => div_nonneg (pow_nonneg (div_nonneg (sq_nonneg _) (sq_nonneg _)) _)
            (Nat.cast_nonneg _))
      refine (le_of_eq ?_).trans hexp
      refine Finset.sum_congr rfl fun k _ => by
        rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg _), ← pow_mul, mul_comm k 2, pow_mul, div_pow]
    rw [hLHS_eq] at hcs
    have hsq_le : (∑ k ∈ s, u ^ k / Real.sqrt (k.factorial : ℝ)) ^ 2 ≤
        (1 - θ ^ 2)⁻¹ * Real.exp (u ^ 2 / θ ^ 2) :=
      hcs.trans (mul_le_mul hsum1 hsum2 (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        (inv_nonneg.mpr h1θ_pos.le))
    have hsqrt_le := Real.sqrt_le_sqrt hsq_le
    rw [Real.sqrt_sq (Finset.sum_nonneg fun _ _ => div_nonneg (pow_nonneg hu _)
      (Real.sqrt_nonneg _)), Real.sqrt_mul (inv_nonneg.mpr h1θ_pos.le), Real.sqrt_inv] at hsqrt_le
    have hsqrt_exp : Real.sqrt (Real.exp (u ^ 2 / θ ^ 2)) = Real.exp (u ^ 2 / (2 * θ ^ 2)) := by
      rw [Real.sqrt_eq_rpow, ← Real.exp_mul]; congr 1; ring
    rw [hsqrt_exp] at hsqrt_le
    exact hsqrt_le
  have hsum : Summable (fun k : ℕ => u ^ k / Real.sqrt (k.factorial : ℝ)) :=
    summable_of_sum_le (fun k => div_nonneg (pow_nonneg hu _) (Real.sqrt_nonneg _)) hbound_fin
  exact ⟨hsum, hsum.tsum_le_of_sum_le hbound_fin⟩

private lemma summable_mul_of_nonneg_real {ι κ : Type*} {f : ι → ℝ} {g : κ → ℝ}
    (hf0 : ∀ i, 0 ≤ f i) (hg0 : ∀ j, 0 ≤ g j) (hf : Summable f) (hg : Summable g) :
    Summable (fun p : ι × κ => f p.1 * g p.2) := by
  refine summable_of_sum_le (c := (∑' i, f i) * (∑' j, g j))
    (fun p => mul_nonneg (hf0 p.1) (hg0 p.2)) fun s => ?_
  classical
  have hsub : s ⊆ s.image Prod.fst ×ˢ s.image Prod.snd := fun p hp =>
    Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hp, Finset.mem_image_of_mem _ hp⟩
  calc ∑ p ∈ s, f p.1 * g p.2
      ≤ ∑ p ∈ s.image Prod.fst ×ˢ s.image Prod.snd, f p.1 * g p.2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun p _ _ => mul_nonneg (hf0 p.1) (hg0 p.2)
    _ = (∑ i ∈ s.image Prod.fst, f i) * (∑ j ∈ s.image Prod.snd, g j) := by
        rw [Finset.sum_product, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => by dsimp only; rw [← Finset.mul_sum]
    _ ≤ (∑' i, f i) * (∑' j, g j) :=
        mul_le_mul (hf.sum_le_tsum _ fun i _ => hf0 i) (hg.sum_le_tsum _ fun j _ => hg0 j)
          (Finset.sum_nonneg fun j _ => hg0 j) (tsum_nonneg hf0)

private lemma summable_and_tsum_fin_prod : ∀ {n : ℕ} (g : Fin n → ℕ → ℝ),
    (∀ j k, 0 ≤ g j k) → (∀ j, Summable (g j)) →
    Summable (fun α : Fin n → ℕ => ∏ j : Fin n, g j (α j)) ∧
      (∑' α : Fin n → ℕ, ∏ j : Fin n, g j (α j)) = ∏ j : Fin n, ∑' k : ℕ, g j k
  | 0, g, _, _ => ⟨(hasSum_fintype _).summable, by simp⟩
  | m + 1, g, hg0, hg_sum => by
    have ih := summable_and_tsum_fin_prod (fun j : Fin m => g j.succ)
      (fun j k => hg0 j.succ k) (fun j => hg_sum j.succ)
    let eqv : ℕ × (Fin m → ℕ) ≃ (Fin (m + 1) → ℕ) :=
      { toFun := fun p => Fin.cons p.1 p.2
        invFun := fun α => (α 0, Fin.tail α)
        left_inv := fun p => by ext <;> simp [Fin.tail]
        right_inv := fun α => by ext i; refine Fin.cases rfl (fun _ => rfl) i }
    have heqv_prod (k : ℕ) (α : Fin m → ℕ) :
        (∏ j : Fin (m + 1), g j (eqv (k, α) j)) = g 0 k * ∏ j : Fin m, g j.succ (α j) := by
      rw [Fin.prod_univ_succ]; rfl
    let gtail : (Fin m → ℕ) → ℝ := fun α => ∏ j : Fin m, g j.succ (α j)
    have hgtail0 : ∀ α, 0 ≤ gtail α := fun α => Finset.prod_nonneg fun j _ => hg0 j.succ (α j)
    have hprod_sum : Summable (fun p : ℕ × (Fin m → ℕ) => g 0 p.1 * gtail p.2) :=
      summable_mul_of_nonneg_real (f := g 0) (g := gtail) (hg0 0) hgtail0 (hg_sum 0) ih.1
    have h_eqv_sum : Summable (fun α : Fin (m + 1) → ℕ => ∏ j : Fin (m + 1), g j (α j)) := by
      rw [← eqv.summable_iff]; exact hprod_sum.congr fun p => (heqv_prod p.1 p.2).symm
    refine ⟨h_eqv_sum, ?_⟩
    rw [← eqv.tsum_eq (fun α : Fin (m + 1) → ℕ => ∏ j : Fin (m + 1), g j (α j))]
    have hcongr : (∑' p : ℕ × (Fin m → ℕ), ∏ j : Fin (m + 1), g j (eqv p j)) =
        ∑' p : ℕ × (Fin m → ℕ), g 0 p.1 * gtail p.2 :=
      tsum_congr fun p => heqv_prod p.1 p.2
    rw [hcongr, ← (hg_sum 0).tsum_mul_tsum ih.1 hprod_sum, ih.2, Fin.prod_univ_succ]

private lemma bargmann_series_bound {n : ℕ} {f : (Fin n → ℝ) → ℂ} (hf_l2 : MemLp f 2 volume)
    {b C θ : ℝ} (hC : 0 ≤ C) (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hcoeff : ∀ α : Fin n → ℕ,
      ‖∫ x : Fin n → ℝ, f x * (hermiteFun n α x : ℂ)‖ ≤
        C * Real.exp (-b * ((2 * multiIndexLen α + n : ℕ) : ℝ)))
    (w : Fin n → ℂ) :
    ‖∫ x : Fin n → ℝ, bargmannKernel n w x * f x‖ ≤
      C * Real.exp (-b * n) * (Real.sqrt (1 - θ ^ 2))⁻¹ ^ n *
        Real.exp (Real.exp (-4 * b) / (2 * θ ^ 2) * ∑ j : Fin n, ‖w j‖ ^ 2) := by
  rw [bargmann_hasSum hf_l2 w]
  let r : ℝ := Real.exp (-2 * b)
  let g1d : Fin n → ℕ → ℝ := fun j k => (r * ‖w j‖) ^ k / Real.sqrt (k.factorial : ℝ)
  have hg1d_nn (j : Fin n) (k : ℕ) : 0 ≤ g1d j k := by dsimp only [g1d]; positivity
  have hg1d_sum (j : Fin n) : Summable (g1d j) ∧
      (∑' k : ℕ, g1d j k) ≤
        (Real.sqrt (1 - θ ^ 2))⁻¹ * Real.exp ((r * ‖w j‖) ^ 2 / (2 * θ ^ 2)) :=
    sum_pow_div_sqrt_factorial_le hθ0 hθ1 (mul_nonneg (Real.exp_pos _).le (norm_nonneg _))
  have hfin := summable_and_tsum_fin_prod g1d hg1d_nn (fun j => (hg1d_sum j).1)
  have hprod_sum : Summable (fun α : Fin n → ℕ => ∏ j : Fin n, g1d j (α j)) := hfin.1
  have hbd_term (α : Fin n → ℕ) :
      ‖(∏ j : Fin n, (w j) ^ (α j) / (Real.sqrt ((α j).factorial : ℝ) : ℂ)) *
          ∫ x : Fin n → ℝ, f x * (hermiteFun n α x : ℂ)‖ ≤
        C * Real.exp (-b * n) * ∏ j : Fin n, g1d j (α j) := by
    rw [norm_mul, norm_prod]
    have hnorm_prod : ∏ j : Fin n, ‖(w j) ^ (α j) / (Real.sqrt ((α j).factorial : ℝ) : ℂ)‖ =
        ∏ j : Fin n, ‖w j‖ ^ (α j) / Real.sqrt ((α j).factorial : ℝ) :=
      Finset.prod_congr rfl fun j _ => by
        rw [norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    have hexp_eq : Real.exp (-b * ((2 * multiIndexLen α + n : ℕ) : ℝ)) =
        Real.exp (-b * n) * ∏ j : Fin n, r ^ (α j) := by
      have hr_prod : ∏ j : Fin n, r ^ (α j) =
          Real.exp (-2 * b * ∑ j : Fin n, (α j : ℝ)) := by
        dsimp only [r]; simp_rw [← Real.exp_nat_mul]; rw [← Real.exp_sum, Finset.mul_sum]
        congr 1; refine Finset.sum_congr rfl fun j _ => by ring
      rw [hr_prod, multiIndexLen_def, ← Real.exp_add]
      congr 1; push_cast; ring
    have hle := mul_le_mul (le_of_eq hnorm_prod) (hcoeff α) (norm_nonneg _)
      (Finset.prod_nonneg fun j _ => div_nonneg (pow_nonneg (norm_nonneg _) _)
        (Real.sqrt_nonneg _))
    refine hle.trans_eq ?_
    rw [hexp_eq]
    have hp : (∏ j : Fin n, ‖w j‖ ^ (α j) / Real.sqrt ((α j).factorial : ℝ)) *
        (∏ j : Fin n, r ^ (α j)) = ∏ j : Fin n, g1d j (α j) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ => by dsimp only [g1d]; rw [mul_pow]; ring
    calc (∏ j : Fin n, ‖w j‖ ^ (α j) / Real.sqrt ((α j).factorial : ℝ)) *
          (C * (Real.exp (-b * n) * ∏ j : Fin n, r ^ (α j)))
        = C * Real.exp (-b * n) *
            ((∏ j : Fin n, ‖w j‖ ^ (α j) / Real.sqrt ((α j).factorial : ℝ)) *
              (∏ j : Fin n, r ^ (α j))) := by ring
      _ = C * Real.exp (-b * n) * ∏ j : Fin n, g1d j (α j) := by rw [hp]
  have hsum_norm : Summable (fun α : Fin n → ℕ =>
      ‖(∏ j : Fin n, (w j) ^ (α j) / (Real.sqrt ((α j).factorial : ℝ) : ℂ)) *
          ∫ x : Fin n → ℝ, f x * (hermiteFun n α x : ℂ)‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hbd_term
      (hprod_sum.mul_left (C * Real.exp (-b * n)))
  calc ‖∑' α : Fin n → ℕ,
          (∏ j : Fin n, (w j) ^ (α j) / (Real.sqrt ((α j).factorial : ℝ) : ℂ)) *
            ∫ x : Fin n → ℝ, f x * (hermiteFun n α x : ℂ)‖
      ≤ ∑' α : Fin n → ℕ,
          ‖(∏ j : Fin n, (w j) ^ (α j) / (Real.sqrt ((α j).factorial : ℝ) : ℂ)) *
            ∫ x : Fin n → ℝ, f x * (hermiteFun n α x : ℂ)‖ :=
        norm_tsum_le_tsum_norm hsum_norm
    _ ≤ ∑' α : Fin n → ℕ, C * Real.exp (-b * n) * ∏ j : Fin n, g1d j (α j) :=
        hsum_norm.tsum_le_tsum hbd_term (hprod_sum.mul_left (C * Real.exp (-b * n)))
    _ = C * Real.exp (-b * n) * ∑' α : Fin n → ℕ, ∏ j : Fin n, g1d j (α j) := tsum_mul_left
    _ = C * Real.exp (-b * n) * ∏ j : Fin n, ∑' k : ℕ, g1d j k := by rw [hfin.2]
    _ ≤ C * Real.exp (-b * n) *
          ∏ j : Fin n, ((Real.sqrt (1 - θ ^ 2))⁻¹ * Real.exp ((r * ‖w j‖) ^ 2 / (2 * θ ^ 2))) := by
        refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hC (Real.exp_pos _).le)
        refine Finset.prod_le_prod₀ (fun j _ => tsum_nonneg (hg1d_nn j))
          (fun j _ => (hg1d_sum j).2)
    _ = C * Real.exp (-b * n) * (Real.sqrt (1 - θ ^ 2))⁻¹ ^ n *
          Real.exp (Real.exp (-4 * b) / (2 * θ ^ 2) * ∑ j : Fin n, ‖w j‖ ^ 2) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          ← Real.exp_sum, Finset.mul_sum]
        have hr2 : r ^ 2 = Real.exp (-4 * b) := by
          dsimp only [r]; rw [← Real.exp_nat_mul]; congr 1; ring
        rw [← mul_assoc]; congr 2
        refine Finset.sum_congr rfl fun j _ => by rw [mul_pow, hr2]; ring

private lemma bargmann_real_bound {n : ℕ} {f : (Fin n → ℝ) → ℂ} {a C : ℝ}
    (ha : 0 < a) (_hC : 0 ≤ C)
    (hf : ∀ x : Fin n → ℝ, ‖f x‖ ≤ C * Real.exp (-a * ∑ j : Fin n, (x j) ^ 2))
    (u : Fin n → ℝ) :
    ‖∫ x : Fin n → ℝ, bargmannKernel n (fun j => (u j : ℂ)) x * f x‖ ≤
      C * ((Real.sqrt (Real.sqrt Real.pi))⁻¹ * Real.sqrt (Real.pi / (a + 1 / 2))) ^ n *
        Real.exp (-((2 * a - 1) / (2 * (2 * a + 1))) * ∑ j : Fin n, (u j) ^ 2) := by
  have ha12 : 0 < a + 1 / 2 := by positivity
  have h1d (uj : ℝ) :
      ∫ t : ℝ, Real.exp (-(t ^ 2 / 2) + Real.sqrt 2 * uj * t - uj ^ 2 / 2) *
          Real.exp (-a * t ^ 2) =
        Real.sqrt (Real.pi / (a + 1 / 2)) *
          Real.exp (-((2 * a - 1) / (2 * (2 * a + 1))) * uj ^ 2) := by
    let x0 : ℝ := Real.sqrt 2 * uj / (2 * (a + 1 / 2))
    have hsq (t : ℝ) : -(t ^ 2 / 2) + Real.sqrt 2 * uj * t - uj ^ 2 / 2 + (-a * t ^ 2) =
        -(a + 1 / 2) * (t - x0) ^ 2 + (-((2 * a - 1) / (2 * (2 * a + 1))) * uj ^ 2) := by
      dsimp only [x0]; have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      field_simp [ha12.ne']; nlinarith [hs2]
    have heq : (fun t : ℝ => Real.exp (-(t ^ 2 / 2) + Real.sqrt 2 * uj * t - uj ^ 2 / 2) *
          Real.exp (-a * t ^ 2)) =
        fun t : ℝ => Real.exp (-((2 * a - 1) / (2 * (2 * a + 1))) * uj ^ 2) *
          Real.exp (-(a + 1 / 2) * (t - x0) ^ 2) := by
      ext t; rw [← Real.exp_add, hsq t, add_comm, Real.exp_add]
    rw [heq, integral_const_mul, integral_sub_right_eq_self (fun t : ℝ =>
      Real.exp (-(a + 1 / 2) * t ^ 2)), integral_gaussian]; ring
  have hprod_int : Integrable (fun x : Fin n → ℝ =>
      C * ∏ j : Fin n, ((Real.sqrt (Real.sqrt Real.pi))⁻¹ *
        (Real.exp (-(x j ^ 2 / 2) + Real.sqrt 2 * u j * x j - u j ^ 2 / 2) *
          Real.exp (-a * (x j) ^ 2)))) volume := by
    refine Integrable.const_mul (Integrable.fintype_prod (f := fun j (t : ℝ) =>
      (Real.sqrt (Real.sqrt Real.pi))⁻¹ *
        (Real.exp (-(t ^ 2 / 2) + Real.sqrt 2 * u j * t - u j ^ 2 / 2) *
          Real.exp (-a * t ^ 2))) fun j => ?_) C
    let x0 : ℝ := Real.sqrt 2 * u j / (2 * (a + 1 / 2))
    have heq : (fun t : ℝ => (Real.sqrt (Real.sqrt Real.pi))⁻¹ *
          (Real.exp (-(t ^ 2 / 2) + Real.sqrt 2 * u j * t - u j ^ 2 / 2) *
            Real.exp (-a * t ^ 2))) =
        fun t : ℝ => ((Real.sqrt (Real.sqrt Real.pi))⁻¹ *
          Real.exp (-((2 * a - 1) / (2 * (2 * a + 1))) * (u j) ^ 2)) *
          Real.exp (-(a + 1 / 2) * (t - x0) ^ 2) := by
      ext t; have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      rw [← Real.exp_add, show -(t ^ 2 / 2) + Real.sqrt 2 * u j * t - (u j) ^ 2 / 2 + -a * t ^ 2 =
        -(a + 1 / 2) * (t - x0) ^ 2 + (-((2 * a - 1) / (2 * (2 * a + 1))) * (u j) ^ 2) by
          dsimp only [x0]; field_simp [ha12.ne']; nlinarith [hs2]]
      rw [add_comm, Real.exp_add]; ring
    rw [heq]
    have hg : Integrable (fun t : ℝ => Real.exp (-(a + 1 / 2) * (t - x0) ^ 2)) volume := by
      have h0 := (measurePreserving_add_right volume (-x0)).integrable_comp_of_integrable
        (integrable_exp_neg_mul_sq ha12)
      exact h0.congr (.of_forall fun t => by simp [sub_eq_add_neg])
    exact hg.const_mul _
  have hle : ‖∫ x : Fin n → ℝ, bargmannKernel n (fun j => (u j : ℂ)) x * f x‖ ≤
      ∫ x : Fin n → ℝ, C * ∏ j : Fin n, ((Real.sqrt (Real.sqrt Real.pi))⁻¹ *
        (Real.exp (-(x j ^ 2 / 2) + Real.sqrt 2 * u j * x j - u j ^ 2 / 2) *
          Real.exp (-a * (x j) ^ 2))) := by
    refine (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg
      (.of_forall fun _ => norm_nonneg _) hprod_int (.of_forall fun x => ?_))
    dsimp only [bargmannKernel]
    rw [norm_mul, norm_prod]
    have hK : ∏ j : Fin n, ‖bargmann1D (u j : ℂ) (x j)‖ =
        ∏ j : Fin n, (Real.sqrt (Real.sqrt Real.pi))⁻¹ *
          Real.exp (-(x j ^ 2 / 2) + Real.sqrt 2 * u j * x j - u j ^ 2 / 2) := by
      refine Finset.prod_congr rfl fun j _ => ?_
      dsimp only [bargmann1D]
      rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity),
        Complex.norm_exp]
      congr 2; simp [Complex.mul_re, sq]
    rw [hK]
    have hfx : ‖f x‖ ≤ C * ∏ j : Fin n, Real.exp (-a * (x j) ^ 2) := by
      refine (hf x).trans_eq ?_; rw [Finset.mul_sum, Real.exp_sum]
    refine (mul_le_mul_of_nonneg_left hfx (Finset.prod_nonneg fun _ _ =>
      mul_nonneg (by positivity) (Real.exp_pos _).le)).trans_eq ?_
    rw [← mul_assoc, mul_comm _ C, mul_assoc, ← Finset.prod_mul_distrib]
    congr 1; refine Finset.prod_congr rfl fun j _ => by ring
  refine hle.trans_eq ?_
  rw [integral_const_mul, integral_fintype_prod_volume_eq_prod (fun j t =>
    (Real.sqrt (Real.sqrt Real.pi))⁻¹ *
      (Real.exp (-(t ^ 2 / 2) + Real.sqrt 2 * u j * t - u j ^ 2 / 2) * Real.exp (-a * t ^ 2)))]
  simp_rw [integral_const_mul, h1d, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, ← Real.exp_sum, Finset.mul_sum]; ring

/-! ### 3. Phragmén–Lindelöf Vanishing Principle and Proof of Theorem 2.2 -/

private lemma differentiable_conj_comp {h : ℂ → ℂ} (hh : Differentiable ℂ h) :
    Differentiable ℂ (fun z : ℂ => starRingEnd ℂ (h (starRingEnd ℂ z))) := by
  intro z
  have hz := (hh (starRingEnd ℂ z)).hasDerivAt
  rw [hasDerivAt_iff_tendsto_slope] at hz
  have hcomp : ContinuousAt (starRingEnd ℂ) z := Complex.continuous_conj.continuousAt
  have htend : Tendsto (starRingEnd ℂ) (𝓝[≠] z) (𝓝[≠] (starRingEnd ℂ z)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hcomp.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with w hw
    exact fun he => hw (star_injective he)
  have hconj := Complex.continuous_conj.continuousAt.tendsto.comp (hz.comp htend)
  have hd : HasDerivAt (fun w : ℂ => starRingEnd ℂ (h (starRingEnd ℂ w)))
      (starRingEnd ℂ (deriv h (starRingEnd ℂ z))) z := by
    rw [hasDerivAt_iff_tendsto_slope]; refine hconj.congr (fun w => by simp [slope_def_field])
  exact hd.differentiableAt

private lemma entire_phragmen_lindelof_vanish {h : ℂ → ℂ} (hh : Differentiable ℂ h)
    {M1 M2 p q : ℝ} (hM1 : 0 ≤ M1) (hM2 : 0 ≤ M2) (hq0 : 0 ≤ q) (hqp : q < p)
    (hreal : ∀ x : ℝ, ‖h (x : ℂ)‖ ≤ M1 * Real.exp (-p * x ^ 2))
    (hall : ∀ z : ℂ, ‖h z‖ ≤ M2 * Real.exp (q * ‖z‖ ^ 2)) :
    ∀ z : ℂ, h z = 0 := by
  let lam : ℝ := (p + q) / 2
  have hlam_pos : 0 < lam := by dsimp only [lam]; linarith
  have hq_lt : q < lam := by dsimp only [lam]; linarith
  have hlam_lt : lam < p := by dsimp only [lam]; linarith
  let K : ℝ := max M1 M2
  have hK1 : M1 ≤ K := le_max_left _ _
  have hK2 : M2 ≤ K := le_max_right _ _
  have h_quadI (g : ℂ → ℂ) (hg_diff : Differentiable ℂ g)
      (hg_real : ∀ x : ℝ, ‖g (x : ℂ)‖ ≤ M1 * Real.exp (-p * x ^ 2))
      (hg_all : ∀ z : ℂ, ‖g z‖ ≤ M2 * Real.exp (q * ‖z‖ ^ 2))
      {z : ℂ} (hz_re : 0 ≤ z.re) (hz_im : 0 ≤ z.im) :
      ‖Complex.exp ((lam : ℂ) * z ^ 2) * g z‖ ≤ K := by
    have h_sector (δ : ℝ) (hδ_pos : 0 < δ) (hδ_lt : δ < Real.pi / 2)
        (w : ℂ) (hw_re : 0 < w.re) (hw_im : 0 ≤ w.im) (hw_arg : w.arg ≤ Real.pi / 2 - δ) :
        ‖Complex.exp ((lam : ℂ) * (1 + Complex.I * (Real.tan δ : ℂ)) * w ^ 2) * g w‖ ≤ K := by
      let c₀ : ℂ := 1 + Complex.I * (Real.tan δ : ℂ)
      let G : ℂ → ℂ := fun ζ => Complex.exp ((lam : ℂ) * c₀ * ζ ^ 2) * g ζ
      have hG_diff : Differentiable ℂ G := (Differentiable.cexp (by fun_prop)).mul hg_diff
      have hw_ne : w ≠ 0 := fun he => by simp [he] at hw_re
      let ζ : ℂ := Complex.log w
      have hζ0 : 0 ≤ ζ.im := by rw [Complex.log_im]; exact Complex.arg_nonneg_iff.mpr hw_im
      have hζ1 : ζ.im ≤ Real.pi / 2 - δ := by simpa [ζ, Complex.log_im] using hw_arg
      have hstrip : ‖(G ∘ Complex.exp) ζ‖ ≤ K := by
        refine PhragmenLindelof.horizontal_strip
          ((hG_diff.comp Complex.differentiable_exp).diffContOnCl) ?_ ?_ ?_ hζ0 hζ1
        · refine ⟨2, ?_, lam * ‖c₀‖ + q, Asymptotics.IsBigO.of_bound M2 (.of_forall fun η => ?_)⟩
          · calc (2 : ℝ) = Real.pi / (Real.pi / 2) := by field_simp [Real.pi_ne_zero]
              _ < Real.pi / (Real.pi / 2 - δ - 0) := by
                  rw [sub_zero]
                  exact div_lt_div_of_pos_left Real.pi_pos (sub_pos.mpr hδ_lt)
                    (sub_lt_self _ hδ_pos)
          · have hexp_2 : (Real.exp η.re) ^ 2 ≤ Real.exp (2 * |η.re|) := by
              rw [← Real.exp_nat_mul]; simp only [Nat.cast_ofNat, Real.exp_le_exp]
              exact mul_le_mul_of_nonneg_left (le_abs_self _) zero_le_two
            have hre_bd : ((lam : ℂ) * c₀ * (Complex.exp η) ^ 2).re ≤
                lam * ‖c₀‖ * Real.exp (2 * |η.re|) := by
              refine (Complex.re_le_norm _).trans ?_
              rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hlam_pos.le, norm_pow,
                Complex.norm_exp]
              exact mul_le_mul_of_nonneg_left hexp_2 (mul_nonneg hlam_pos.le (norm_nonneg c₀))
            have hg_bd : ‖g (Complex.exp η)‖ ≤ M2 * Real.exp (q * Real.exp (2 * |η.re|)) := by
              refine (hg_all (Complex.exp η)).trans ?_
              rw [Complex.norm_exp]
              gcongr
            rw [Function.comp_apply, Real.norm_of_nonneg (Real.exp_pos _).le]
            dsimp only [G]; rw [norm_mul, Complex.norm_exp]
            calc Real.exp ((lam : ℂ) * c₀ * (Complex.exp η) ^ 2).re * ‖g (Complex.exp η)‖
                ≤ Real.exp (lam * ‖c₀‖ * Real.exp (2 * |η.re|)) *
                    (M2 * Real.exp (q * Real.exp (2 * |η.re|))) := by gcongr
              _ = M2 * Real.exp ((lam * ‖c₀‖ + q) * Real.exp (2 * |η.re|)) := by
                  rw [mul_left_comm _ M2, ← Real.exp_add]; congr 2; ring
        · intro η hη
          have hη_eq : Complex.exp η = (Real.exp η.re : ℂ) := by
            rw [← Complex.re_add_im η, hη]; simp [Complex.ofReal_exp]
          rw [Function.comp_apply, hη_eq]; dsimp only [G]; rw [norm_mul, Complex.norm_exp]
          have hre0 : ((lam : ℂ) * c₀ * ((Real.exp η.re : ℂ) ^ 2)).re =
              lam * (Real.exp η.re) ^ 2 := by
            rw [mul_right_comm (lam : ℂ) c₀, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
              Complex.re_ofReal_mul]
            dsimp only [c₀]; simp
          rw [hre0]
          calc Real.exp (lam * (Real.exp η.re) ^ 2) * ‖g (Real.exp η.re : ℂ)‖
              ≤ Real.exp (lam * (Real.exp η.re) ^ 2) *
                  (M1 * Real.exp (-p * (Real.exp η.re) ^ 2)) := by
                gcongr; exact hg_real (Real.exp η.re)
            _ = M1 * Real.exp ((lam - p) * (Real.exp η.re) ^ 2) := by
                rw [mul_left_comm _ M1, ← Real.exp_add]; congr 2; ring
            _ ≤ M1 * Real.exp 0 := by
                gcongr; exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)
            _ ≤ K := by rw [Real.exp_zero, mul_one]; exact hK1
        · intro η hη
          let r : ℝ := Real.exp η.re
          have hcos_pos : 0 < Real.cos δ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hδ_lt⟩
          have hη_exp : Complex.exp η =
              (r : ℂ) * ((Real.sin δ : ℂ) + Complex.I * (Real.cos δ : ℂ)) := by
            rw [← Complex.re_add_im η, hη, Complex.exp_add, Complex.ofReal_exp, Complex.exp_mul_I,
              ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_two_sub,
              Real.sin_pi_div_two_sub, mul_comm _ Complex.I]
          have hre_quad : ((lam : ℂ) * c₀ * (Complex.exp η) ^ 2).re = -lam * r ^ 2 := by
            rw [hη_exp]
            have hc0_re : (c₀ * (((Real.sin δ : ℂ) + Complex.I * (Real.cos δ : ℂ)) ^ 2)).re =
                -1 := by
              dsimp only [c₀]
              simp only [sq, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
                Complex.one_re, Complex.one_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
                Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero, zero_add]
              rw [Real.tan_eq_sin_div_cos]
              have hsc : Real.sin δ ^ 2 + Real.cos δ ^ 2 = 1 := Real.sin_sq_add_cos_sq δ
              field_simp [hcos_pos.ne']; linarith
            have hpull : (lam : ℂ) * c₀ *
                (((r : ℂ) * ((Real.sin δ : ℂ) + Complex.I * (Real.cos δ : ℂ))) ^ 2) =
                ((lam * r ^ 2 : ℝ) : ℂ) *
                  (c₀ * (((Real.sin δ : ℂ) + Complex.I * (Real.cos δ : ℂ)) ^ 2)) := by
              push_cast; ring
            rw [hpull, Complex.re_ofReal_mul, hc0_re]; ring
          have hnorm_quad : ‖Complex.exp η‖ ^ 2 = r ^ 2 := by
            rw [Complex.norm_exp]
          rw [Function.comp_apply]; dsimp only [G]; rw [norm_mul, Complex.norm_exp, hre_quad]
          have hg_bd : ‖g (Complex.exp η)‖ ≤ M2 * Real.exp (q * r ^ 2) := by
            refine (hg_all (Complex.exp η)).trans_eq ?_
            rw [hnorm_quad]
          calc Real.exp (-lam * r ^ 2) * ‖g (Complex.exp η)‖
              ≤ Real.exp (-lam * r ^ 2) * (M2 * Real.exp (q * r ^ 2)) := by gcongr
            _ = M2 * Real.exp ((q - lam) * r ^ 2) := by
                rw [mul_left_comm _ M2, ← Real.exp_add]; congr 2; ring
            _ ≤ M2 * Real.exp 0 := by
                gcongr; exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)
            _ ≤ K := by rw [Real.exp_zero, mul_one]; exact hK2
      have hζ_exp : Complex.exp ζ = w := Complex.exp_log hw_ne
      simpa [G, c₀, Function.comp_apply, hζ_exp] using hstrip
    have h_open (w : ℂ) (hw_re : 0 < w.re) (hw_im : 0 < w.im) :
        ‖Complex.exp ((lam : ℂ) * w ^ 2) * g w‖ ≤ K := by
      have hw_arg_lt : w.arg < Real.pi / 2 := Complex.arg_lt_pi_div_two_iff.mpr (Or.inl hw_re)
      let δ₀ : ℝ := (Real.pi / 2 - w.arg) / 2
      have htan : ContinuousAt Real.tan 0 := Real.continuousAt_tan.mpr (by simp [Real.cos_zero])
      have hcont : ContinuousAt (fun δ : ℝ =>
          ‖Complex.exp ((lam : ℂ) * (1 + Complex.I * (Real.tan δ : ℂ)) * w ^ 2) * g w‖) 0 :=
        (((continuousAt_const.mul (continuousAt_const.add (continuousAt_const.mul
          (Complex.continuous_ofReal.continuousAt.comp htan)))).mul continuousAt_const).cexp.mul
          continuousAt_const).norm
      have hlim : Tendsto (fun δ : ℝ =>
          ‖Complex.exp ((lam : ℂ) * (1 + Complex.I * (Real.tan δ : ℂ)) * w ^ 2) * g w‖)
          (𝓝[>] 0) (𝓝 ‖Complex.exp ((lam : ℂ) * w ^ 2) * g w‖) := by
        simpa [Real.tan_zero] using hcont.tendsto.mono_left nhdsWithin_le_nhds
      refine le_of_tendsto hlim ?_
      filter_upwards [Ioo_mem_nhdsGT (by dsimp only [δ₀]; linarith : 0 < δ₀)] with δ hδ
      have hw_arg_nn : 0 ≤ w.arg := Complex.arg_nonneg_iff.mpr hw_im.le
      exact h_sector δ hδ.1 (by dsimp only [δ₀] at hδ; linarith [hδ.1, hδ.2, hw_arg_nn])
        w hw_re hw_im.le (by dsimp only [δ₀] at hδ; linarith [hδ.1, hδ.2])
    have hΦ_cont : Continuous (fun w : ℂ => ‖Complex.exp ((lam : ℂ) * w ^ 2) * g w‖) :=
      Continuous.norm ((Continuous.cexp (by fun_prop)).mul hg_diff.continuous)
    have hcl : z ∈ closure (Ioi (0 : ℝ) ×ℂ Ioi (0 : ℝ)) := by
      rw [Complex.closure_reProdIm, closure_Ioi]; exact ⟨hz_re, hz_im⟩
    refine closure_minimal ?_ (isClosed_Iic.preimage hΦ_cont) hcl
    intro w hw
    exact h_open w hw.1 hw.2
  have h_right (g : ℂ → ℂ) (hg_diff : Differentiable ℂ g)
      (hg_real : ∀ x : ℝ, ‖g (x : ℂ)‖ ≤ M1 * Real.exp (-p * x ^ 2))
      (hg_all : ∀ z : ℂ, ‖g z‖ ≤ M2 * Real.exp (q * ‖z‖ ^ 2))
      {z : ℂ} (hz_re : 0 ≤ z.re) :
      ‖Complex.exp ((lam : ℂ) * z ^ 2) * g z‖ ≤ K := by
    rcases le_total 0 z.im with hz_im | hz_im
    · exact h_quadI g hg_diff hg_real hg_all hz_re hz_im
    · let g' : ℂ → ℂ := fun w => starRingEnd ℂ (g (starRingEnd ℂ w))
      have hg'_diff : Differentiable ℂ g' := differentiable_conj_comp hg_diff
      have hq := h_quadI g' hg'_diff
        (fun x => by dsimp only [g']; simpa [Complex.norm_conj] using hg_real x)
        (fun w => by dsimp only [g']; simpa [Complex.norm_conj] using hg_all (starRingEnd ℂ w))
        (show 0 ≤ (starRingEnd ℂ z).re by simpa using hz_re)
        (show 0 ≤ (starRingEnd ℂ z).im by simpa using hz_im)
      have hconj : ‖Complex.exp ((lam : ℂ) * z ^ 2) * g z‖ =
          ‖Complex.exp ((lam : ℂ) * (starRingEnd ℂ z) ^ 2) * g' (starRingEnd ℂ z)‖ := by
        dsimp only [g']
        rw [Complex.conj_conj, ← Complex.norm_conj (Complex.exp ((lam : ℂ) * z ^ 2) * g z),
          map_mul, ← Complex.exp_conj, map_mul, map_pow, Complex.conj_ofReal]
      exact hconj ▸ hq
  have h_all (z : ℂ) : ‖Complex.exp ((lam : ℂ) * z ^ 2) * h z‖ ≤ K := by
    rcases le_total 0 z.re with hz_re | hz_re
    · exact h_right h hh hreal hall hz_re
    · let h' : ℂ → ℂ := fun w => h (-w)
      have hh'_diff : Differentiable ℂ h' := hh.comp differentiable_neg
      have hq := h_right h' hh'_diff
        (fun x => by
          dsimp only [h']
          rw [show -((x : ℂ)) = ((-x : ℝ) : ℂ) by push_cast; ring]
          simpa using hreal (-x))
        (fun w => by dsimp only [h']; simpa [norm_neg] using hall (-w))
        (show 0 ≤ (-z).re by simp [hz_re])
      simpa [h'] using hq
  let H : ℂ → ℂ := fun z => Complex.exp ((lam : ℂ) * z ^ 2) * h z
  have hH_diff : Differentiable ℂ H := (Differentiable.cexp (by fun_prop)).mul hh
  have hH_const : ∀ z : ℂ, H z = H 0 := fun z =>
    hH_diff.apply_eq_apply_of_bounded (Metric.isBounded_iff.mpr ⟨2 * K, fun x hx y hy => by
      rcases hx with ⟨z1, rfl⟩
      rcases hy with ⟨z2, rfl⟩
      rw [dist_eq_norm]
      exact (norm_sub_le _ _).trans (by linarith [h_all z1, h_all z2])⟩) z 0
  have hH0 : H 0 = 0 := by
    have hlim : Tendsto (fun x : ℝ => M1 * Real.exp ((lam - p) * x ^ 2)) atTop (𝓝 0) := by
      simpa using (Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg
        (by linarith) (tendsto_pow_atTop two_ne_zero))).const_mul M1
    have hbd (x : ℝ) : ‖H 0‖ ≤ M1 * Real.exp ((lam - p) * x ^ 2) := by
      rw [← hH_const (x : ℂ)]
      dsimp only [H]
      rw [norm_mul, Complex.norm_exp, show ((lam : ℂ) * (x : ℂ) ^ 2).re = lam * x ^ 2 by
        norm_cast]
      calc Real.exp (lam * x ^ 2) * ‖h (x : ℂ)‖
          ≤ Real.exp (lam * x ^ 2) * (M1 * Real.exp (-p * x ^ 2)) := by gcongr; exact hreal x
        _ = M1 * Real.exp ((lam - p) * x ^ 2) := by
            rw [mul_left_comm _ M1, ← Real.exp_add]; congr 2; ring
    have hle : ‖H 0‖ ≤ 0 := ge_of_tendsto hlim (.of_forall hbd)
    exact norm_eq_zero.mp (le_antisymm hle (norm_nonneg _))
  intro z
  have hHz := (hH_const z).trans hH0
  dsimp only [H] at hHz
  exact (mul_eq_zero.mp hHz).resolve_left (Complex.exp_ne_zero _)

private lemma bargmann_differentiable_slice {n : ℕ} {f : (Fin n → ℝ) → ℂ}
    (hf_meas : AEStronglyMeasurable f volume) {a C : ℝ} (ha : 0 < a)
    (hf : ∀ x : Fin n → ℝ, ‖f x‖ ≤ C * Real.exp (-a * ∑ j : Fin n, (x j) ^ 2))
    (w : Fin n → ℂ) (j0 : Fin n) :
    Differentiable ℂ (fun z : ℂ =>
      ∫ x : Fin n → ℝ, bargmannKernel n (Function.update w j0 z) x * f x) := by
  intro z0
  have hC : 0 ≤ C := by
    have h0 := hf 0
    simp only [Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      Finset.sum_const_zero, mul_zero, Real.exp_zero, mul_one] at h0
    exact (norm_nonneg _).trans h0
  let F : ℂ → (Fin n → ℝ) → ℂ := fun z x =>
    bargmannKernel n (Function.update w j0 z) x * f x
  let d1D : ℂ → ℝ → ℂ := fun z t =>
    ((Real.sqrt 2 : ℂ) * (t : ℂ) - z) * bargmann1D z t
  let F' : ℂ → (Fin n → ℝ) → ℂ := fun z x =>
    (d1D z (x j0) * ∏ i ∈ Finset.univ.erase j0, bargmann1D (w i) (x i)) * f x
  have hF_split (z : ℂ) (x : Fin n → ℝ) :
      bargmannKernel n (Function.update w j0 z) x =
        bargmann1D z (x j0) * ∏ i ∈ Finset.univ.erase j0, bargmann1D (w i) (x i) := by
    dsimp only [bargmannKernel]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j0), Function.update_self]
    congr 1
    refine Finset.prod_congr rfl fun i hi => ?_
    rw [Function.update_of_ne (Finset.mem_erase.mp hi).1]
  let R : ℝ := Real.sqrt 2 * (‖z0‖ + 1)
  have hbd_1d_deriv (z : ℂ) (hz : z ∈ Metric.ball z0 1) (t : ℝ) :
      ‖d1D z t‖ ≤ (Real.sqrt 2 * |t| + (‖z0‖ + 1)) * (Real.sqrt (Real.sqrt Real.pi))⁻¹ *
        Real.exp ((‖z0‖ + 1) ^ 2 / 2) * Real.exp (-(t ^ 2 / 2) + R * |t|) := by
    have hz_norm : ‖z‖ ≤ ‖z0‖ + 1 := by
      have hdist : ‖z - z0‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hz
      calc ‖z‖ = ‖(z - z0) + z0‖ := by simp
        _ ≤ ‖z - z0‖ + ‖z0‖ := norm_add_le _ _
        _ ≤ ‖z0‖ + 1 := by linarith
    dsimp only [d1D, bargmann1D]
    rw [norm_mul, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      Complex.norm_exp]
    have hlin : ‖(Real.sqrt 2 : ℂ) * (t : ℂ) - z‖ ≤ Real.sqrt 2 * |t| + (‖z0‖ + 1) := by
      calc ‖(Real.sqrt 2 : ℂ) * (t : ℂ) - z‖
          ≤ ‖(Real.sqrt 2 : ℂ) * (t : ℂ)‖ + ‖z‖ := norm_sub_le _ _
        _ ≤ Real.sqrt 2 * |t| + (‖z0‖ + 1) := by
            rw [norm_mul, Complex.norm_real, Complex.norm_real,
              Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_eq_abs]
            linarith
    have hre : (-((t ^ 2 / 2 : ℝ) : ℂ) + (Real.sqrt 2 : ℂ) * z * (t : ℂ) - z ^ 2 / 2).re ≤
        ((‖z0‖ + 1) ^ 2 / 2) + (-(t ^ 2 / 2) + R * |t|) := by
      have h1 : (-((t ^ 2 / 2 : ℝ) : ℂ) + (Real.sqrt 2 : ℂ) * z * (t : ℂ) - z ^ 2 / 2).re =
          -(t ^ 2 / 2) + Real.sqrt 2 * z.re * t - (z.re ^ 2 - z.im ^ 2) / 2 := by
        simp [Complex.mul_re, sq]
      rw [h1]
      have h2 : Real.sqrt 2 * z.re * t ≤ R * |t| := by
        calc Real.sqrt 2 * z.re * t ≤ |Real.sqrt 2 * z.re * t| := le_abs_self _
          _ = Real.sqrt 2 * |z.re| * |t| := by
              rw [abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
          _ ≤ R * |t| := by
              dsimp only [R]; gcongr; exact (Complex.abs_re_le_norm z).trans hz_norm
      have h3 : -(z.re ^ 2 - z.im ^ 2) / 2 ≤ (‖z0‖ + 1) ^ 2 / 2 := by
        have hzim : z.im ^ 2 ≤ ‖z‖ ^ 2 := by
          rw [← sq_abs z.im]
          exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_im_le_norm z) 2
        have hzn : ‖z‖ ^ 2 ≤ (‖z0‖ + 1) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hz_norm 2
        linarith [sq_nonneg z.re]
      linarith
    calc ‖(Real.sqrt 2 : ℂ) * (t : ℂ) - z‖ *
          ((Real.sqrt (Real.sqrt Real.pi))⁻¹ *
            Real.exp (-((t ^ 2 / 2 : ℝ) : ℂ) + (Real.sqrt 2 : ℂ) * z * (t : ℂ) - z ^ 2 / 2).re)
        ≤ (Real.sqrt 2 * |t| + (‖z0‖ + 1)) *
            ((Real.sqrt (Real.sqrt Real.pi))⁻¹ *
              Real.exp ((‖z0‖ + 1) ^ 2 / 2 + (-(t ^ 2 / 2) + R * |t|))) := by gcongr
      _ = (Real.sqrt 2 * |t| + (‖z0‖ + 1)) * (Real.sqrt (Real.sqrt Real.pi))⁻¹ *
            Real.exp ((‖z0‖ + 1) ^ 2 / 2) * Real.exp (-(t ^ 2 / 2) + R * |t|) := by
          rw [Real.exp_add]; ring
  let b1D : Fin n → ℝ → ℝ := fun i t =>
    if i = j0 then
      (Real.sqrt 2 * |t| + (‖z0‖ + 1)) * (Real.sqrt (Real.sqrt Real.pi))⁻¹ *
        Real.exp ((‖z0‖ + 1) ^ 2 / 2) * Real.exp (-(t ^ 2 / 2) + R * |t|) *
        Real.exp (-a * t ^ 2)
    else ‖bargmann1D (w i) t‖ * Real.exp (-a * t ^ 2)
  have hb1D_int (i : Fin n) : Integrable (b1D i) volume := by
    by_cases hi : i = j0
    · have h_eq : b1D i = fun t : ℝ =>
          (Real.sqrt 2 * |t| + (‖z0‖ + 1)) * (Real.sqrt (Real.sqrt Real.pi))⁻¹ *
            Real.exp ((‖z0‖ + 1) ^ 2 / 2) * Real.exp (-(t ^ 2 / 2) + R * |t|) *
            Real.exp (-a * t ^ 2) := funext fun t => by simp [b1D, hi]
      rw [h_eq]
      have h_abs : Integrable (fun t : ℝ => |t| * Real.exp (-a * t ^ 2)) volume := by
        have hpow : Integrable (fun t : ℝ => t ^ (1 : ℝ) * Real.exp (-a * t ^ 2)) volume :=
          integrable_rpow_mul_exp_neg_mul_sq ha (by norm_num : (-1 : ℝ) < 1)
        have hpos : IntegrableOn (fun t : ℝ => |t| * Real.exp (-a * t ^ 2)) (Set.Ici 0) volume := by
          refine hpow.integrableOn.congr_fun (fun t ht => ?_) measurableSet_Ici
          dsimp only; rw [abs_of_nonneg ht, Real.rpow_one]
        have hneg : IntegrableOn (fun t : ℝ => |t| * Real.exp (-a * t ^ 2)) (Set.Iio 0) volume := by
          rw [← (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
            (Homeomorph.neg ℝ).measurableEmbedding]
          simp only [Function.comp_def, neg_sq, abs_neg, Set.neg_preimage, Set.neg_Iio, neg_zero]
          exact hpos.mono_set Set.Ioi_subset_Ici_self
        rw [← integrableOn_univ, ← @Set.Iio_union_Ici _ _ (0 : ℝ)]
        exact hneg.union hpos
      have h_exp : Integrable (fun t : ℝ => Real.exp (-a * t ^ 2)) volume :=
        integrable_exp_neg_mul_sq ha
      have h_base : Integrable (fun t : ℝ =>
          (Real.sqrt 2 * |t| + (‖z0‖ + 1)) * Real.exp (-a * t ^ 2)) volume := by
        have heq : (fun t : ℝ => (Real.sqrt 2 * |t| + (‖z0‖ + 1)) * Real.exp (-a * t ^ 2)) =
            fun t => Real.sqrt 2 * (|t| * Real.exp (-a * t ^ 2)) +
              (‖z0‖ + 1) * Real.exp (-a * t ^ 2) := funext fun t => by ring
        rw [heq]
        exact (h_abs.const_mul _).add (h_exp.const_mul _)
      let C1 : ℝ := (Real.sqrt (Real.sqrt Real.pi))⁻¹ * Real.exp ((‖z0‖ + 1) ^ 2 / 2) *
        Real.exp (R ^ 2 / 2)
      have hm : AEStronglyMeasurable (fun t : ℝ =>
          (Real.sqrt 2 * |t| + (‖z0‖ + 1)) * (Real.sqrt (Real.sqrt Real.pi))⁻¹ *
            Real.exp ((‖z0‖ + 1) ^ 2 / 2) * Real.exp (-(t ^ 2 / 2) + R * |t|) *
            Real.exp (-a * t ^ 2)) volume := by
        have hc : Continuous (fun t : ℝ =>
            (Real.sqrt 2 * |t| + (‖z0‖ + 1)) * (Real.sqrt (Real.sqrt Real.pi))⁻¹ *
              Real.exp ((‖z0‖ + 1) ^ 2 / 2) * Real.exp (-(t ^ 2 / 2) + R * |t|) *
              Real.exp (-a * t ^ 2)) := by fun_prop
        exact hc.aestronglyMeasurable
      refine (h_base.const_mul C1).mono' hm (.of_forall fun t => ?_)
      have hnn : 0 ≤ (Real.sqrt 2 * |t| + (‖z0‖ + 1)) * (Real.sqrt (Real.sqrt Real.pi))⁻¹ *
          Real.exp ((‖z0‖ + 1) ^ 2 / 2) * Real.exp (-(t ^ 2 / 2) + R * |t|) *
          Real.exp (-a * t ^ 2) := by positivity
      rw [Real.norm_of_nonneg hnn]
      have hquad : -(t ^ 2 / 2) + R * |t| ≤ R ^ 2 / 2 := by
        nlinarith [sq_nonneg (|t| - R), sq_abs t]
      calc (Real.sqrt 2 * |t| + (‖z0‖ + 1)) * (Real.sqrt (Real.sqrt Real.pi))⁻¹ *
            Real.exp ((‖z0‖ + 1) ^ 2 / 2) * Real.exp (-(t ^ 2 / 2) + R * |t|) *
            Real.exp (-a * t ^ 2)
          ≤ (Real.sqrt 2 * |t| + (‖z0‖ + 1)) * (Real.sqrt (Real.sqrt Real.pi))⁻¹ *
              Real.exp ((‖z0‖ + 1) ^ 2 / 2) * Real.exp (R ^ 2 / 2) * Real.exp (-a * t ^ 2) := by
            gcongr
        _ = C1 * ((Real.sqrt 2 * |t| + (‖z0‖ + 1)) * Real.exp (-a * t ^ 2)) := by
            dsimp only [C1]; ring
    · have h_eq : b1D i = fun t : ℝ => ‖bargmann1D (w i) t‖ * Real.exp (-a * t ^ 2) :=
        funext fun t => by simp [b1D, hi]
      rw [h_eq]
      have hg_l2 : MemLp (fun t : ℝ => Real.exp (-a * t ^ 2)) 2 volume := by
        refine (memLp_two_iff_integrable_sq_norm (by fun_prop : Continuous fun t : ℝ =>
          Real.exp (-a * t ^ 2)).aestronglyMeasurable).mpr ?_
        have heq : (fun t : ℝ => ‖Real.exp (-a * t ^ 2)‖ ^ 2) =
            fun t => Real.exp (-(2 * a) * t ^ 2) := by
          ext t
          rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_nat_mul]
          congr 1; push_cast; ring
        rw [heq]
        exact integrable_exp_neg_mul_sq (by linarith)
      have hb_l2 : MemLp (fun t : ℝ => ‖bargmann1D (w i) t‖) 2 volume :=
        (bargmann1D_memLp (w i)).norm
      exact (hb_l2.integrable_mul hg_l2).congr (.of_forall fun _ => rfl)
  let bound : (Fin n → ℝ) → ℝ := fun x => C * ∏ i : Fin n, b1D i (x i)
  have hbound_int : Integrable bound volume :=
    (Integrable.fintype_prod (f := b1D) hb1D_int).const_mul C
  have hF_meas : ∀ᶠ z in 𝓝 z0, AEStronglyMeasurable (F z) volume := .of_forall fun z => by
    have hc : Continuous (bargmannKernel n (Function.update w j0 z)) := by
      unfold bargmannKernel
      exact continuous_fintype_prod_C fun j =>
        (by unfold bargmann1D; fun_prop :
          Continuous (bargmann1D (Function.update w j0 z j))).comp (continuous_apply j)
    exact hc.aestronglyMeasurable.mul hf_meas
  have hF_int : Integrable (F z0) volume := by
    have hf_l2 : MemLp f 2 volume := by
      refine (memLp_two_iff_integrable_sq_norm hf_meas).mpr ?_
      have hprod : Integrable (fun x : Fin n → ℝ =>
          C ^ 2 * ∏ j : Fin n, Real.exp (-(2 * a) * (x j) ^ 2)) volume :=
        (Integrable.fintype_prod (f := fun (_ : Fin n) (t : ℝ) =>
          Real.exp (-(2 * a) * t ^ 2)) fun _ =>
          integrable_exp_neg_mul_sq (by linarith)).const_mul (C ^ 2)
      refine hprod.mono' (hf_meas.norm.pow 2) (.of_forall fun x => ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have hle := pow_le_pow_left₀ (norm_nonneg _) (hf x) 2
      refine hle.trans_eq ?_
      rw [mul_pow, ← Real.exp_nat_mul, ← Real.exp_sum]
      congr 2
      push_cast
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    exact ((bargmannKernel_memLp n (Function.update w j0 z0)).integrable_mul hf_l2).congr
      (.of_forall fun _ => rfl)
  have hF'_meas : AEStronglyMeasurable (F' z0) volume := by
    have hc1 : Continuous (fun x : Fin n → ℝ => d1D z0 (x j0)) :=
      (by unfold d1D bargmann1D; fun_prop : Continuous (d1D z0)).comp (continuous_apply j0)
    have hc2 : Continuous (fun x : Fin n → ℝ =>
        ∏ i ∈ Finset.univ.erase j0, bargmann1D (w i) (x i)) := by
      classical
      have hset (s : Finset (Fin n)) :
          Continuous (fun x : Fin n → ℝ => ∏ i ∈ s, bargmann1D (w i) (x i)) := by
        induction s using Finset.induction_on with
        | empty => simpa using continuous_const
        | @insert i s hi hs =>
          have hmul : (fun x : Fin n → ℝ => ∏ j ∈ insert i s, bargmann1D (w j) (x j)) =
              fun x => bargmann1D (w i) (x i) * ∏ j ∈ s, bargmann1D (w j) (x j) :=
            funext fun x => Finset.prod_insert hi
          rw [hmul]
          exact ((by unfold bargmann1D; fun_prop :
            Continuous (bargmann1D (w i))).comp (continuous_apply i)).mul hs
      exact hset (Finset.univ.erase j0)
    exact (hc1.mul hc2).aestronglyMeasurable.mul hf_meas
  have hdom : ∀ᵐ x ∂volume, ∀ z ∈ Metric.ball z0 1, ‖F' z x‖ ≤ bound x := by
    refine .of_forall fun x z hz => ?_
    dsimp only [F', bound]
    rw [norm_mul, norm_mul, norm_prod]
    have hprod_split : ∏ i : Fin n, b1D i (x i) =
        b1D j0 (x j0) * ∏ i ∈ Finset.univ.erase j0, b1D i (x i) :=
      (Finset.mul_prod_erase Finset.univ (fun i => b1D i (x i)) (Finset.mem_univ j0)).symm
    have h1 : ‖d1D z (x j0)‖ *
        (∏ i ∈ Finset.univ.erase j0, ‖bargmann1D (w i) (x i)‖) * ‖f x‖ ≤
        ((Real.sqrt 2 * |x j0| + (‖z0‖ + 1)) * (Real.sqrt (Real.sqrt Real.pi))⁻¹ *
          Real.exp ((‖z0‖ + 1) ^ 2 / 2) * Real.exp (-(x j0 ^ 2 / 2) + R * |x j0|)) *
          (∏ i ∈ Finset.univ.erase j0, ‖bargmann1D (w i) (x i)‖) *
          (C * ∏ i : Fin n, Real.exp (-a * (x i) ^ 2)) := by
      gcongr
      · exact hbd_1d_deriv z hz (x j0)
      · refine (hf x).trans_eq ?_
        rw [Finset.mul_sum, Real.exp_sum]
    refine h1.trans_eq ?_
    have hexp_split : ∏ i : Fin n, Real.exp (-a * (x i) ^ 2) =
        Real.exp (-a * (x j0) ^ 2) * ∏ i ∈ Finset.univ.erase j0, Real.exp (-a * (x i) ^ 2) :=
      (Finset.mul_prod_erase Finset.univ (fun i => Real.exp (-a * (x i) ^ 2))
        (Finset.mem_univ j0)).symm
    rw [hexp_split, hprod_split]
    have hb_j0 : b1D j0 (x j0) =
        (Real.sqrt 2 * |x j0| + (‖z0‖ + 1)) * (Real.sqrt (Real.sqrt Real.pi))⁻¹ *
          Real.exp ((‖z0‖ + 1) ^ 2 / 2) * Real.exp (-(x j0 ^ 2 / 2) + R * |x j0|) *
          Real.exp (-a * (x j0) ^ 2) := by simp [b1D]
    have hb_erase : ∏ i ∈ Finset.univ.erase j0, b1D i (x i) =
        (∏ i ∈ Finset.univ.erase j0, ‖bargmann1D (w i) (x i)‖) *
          (∏ i ∈ Finset.univ.erase j0, Real.exp (-a * (x i) ^ 2)) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i hi => ?_
      simp [b1D, (Finset.mem_erase.mp hi).1]
    rw [hb_j0, hb_erase]
    ring
  have hdiff : ∀ᵐ x ∂volume, ∀ z ∈ Metric.ball z0 1, HasDerivAt (F · x) (F' z x) z := by
    refine .of_forall fun x z _ => ?_
    have hfun : (fun ζ : ℂ => F ζ x) =
        fun ζ => (bargmann1D ζ (x j0) * ∏ i ∈ Finset.univ.erase j0, bargmann1D (w i) (x i)) *
          f x := funext fun ζ => by dsimp only [F]; rw [hF_split]
    rw [hfun]
    have hquad : HasDerivAt
        (fun ζ : ℂ => -((x j0 ^ 2 / 2 : ℝ) : ℂ) + (Real.sqrt 2 : ℂ) * ζ * (x j0 : ℂ) -
          ζ ^ 2 / 2)
        ((Real.sqrt 2 : ℂ) * (x j0 : ℂ) - z) z := by
      have h1 : HasDerivAt (fun ζ : ℂ => (Real.sqrt 2 : ℂ) * ζ * (x j0 : ℂ))
          ((Real.sqrt 2 : ℂ) * (x j0 : ℂ)) z :=
        (((hasDerivAt_id z).const_mul (Real.sqrt 2 : ℂ)).mul_const (x j0 : ℂ)).congr_deriv
          (by ring)
      have h2 : HasDerivAt (fun ζ : ℂ => ζ ^ 2 / 2) z z := by
        simpa using ((hasDerivAt_pow 2 z).div_const 2).congr_deriv (by ring)
      exact ((h1.const_add _).sub h2).congr_deriv (by ring)
    have hd_1d : HasDerivAt (fun ζ : ℂ => bargmann1D ζ (x j0)) (d1D z (x j0)) z := by
      have hmul := (hquad.cexp.const_mul ((Real.sqrt (Real.sqrt Real.pi))⁻¹ : ℂ))
      exact hmul.congr_deriv (by dsimp only [d1D, bargmann1D]; ring)
    exact ((hd_1d.mul_const _).mul_const _).congr_deriv (by dsimp only [F'])
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds z0 zero_lt_one)
    hF_meas hF_int hF'_meas hdom hbound_int hdiff).2.differentiableAt

private lemma memLp_of_gaussian_decay {n : ℕ} {f : (Fin n → ℝ) → ℂ}
    (hf_meas : AEStronglyMeasurable f volume) {a C : ℝ} (ha : 0 < a)
    (hf : ∀ x : Fin n → ℝ, ‖f x‖ ≤ C * Real.exp (-a * ∑ j : Fin n, (x j) ^ 2)) :
    MemLp f 2 volume := by
  refine (memLp_two_iff_integrable_sq_norm hf_meas).mpr ?_
  have hprod : Integrable (fun x : Fin n → ℝ =>
      C ^ 2 * ∏ j : Fin n, Real.exp (-(2 * a) * (x j) ^ 2)) volume :=
    (Integrable.fintype_prod (f := fun (_ : Fin n) (t : ℝ) =>
      Real.exp (-(2 * a) * t ^ 2)) fun _ =>
      integrable_exp_neg_mul_sq (by linarith)).const_mul (C ^ 2)
  refine hprod.mono' (hf_meas.norm.pow 2) (.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have hle := pow_le_pow_left₀ (norm_nonneg _) (hf x) 2
  refine hle.trans_eq ?_
  rw [mul_pow, ← Real.exp_nat_mul, ← Real.exp_sum]
  congr 2
  push_cast
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => by ring

/-- **Theorem 2.2** (`main.tex:317-321`, Hardy's theorem for Hermite expansions):
If $f$ is measurable on $\mathbb{R}^n$ with $|f(x)| \le C e^{-a|x|^2}$ and
$|\langle f, \Phi_\alpha \rangle| \le C e^{-b(2|\alpha|+n)}$ for all $\alpha \in \mathbb{N}^n$,
and if $a \tanh(b) > 1/2$, then $f = 0$ almost everywhere. -/
theorem theorem_2_2 {n : ℕ} (hn : 0 < n) {f : (Fin n → ℝ) → ℂ}
    (hf_meas : AEStronglyMeasurable f volume)
    {a b C : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : 1 / 2 < a * Real.tanh b)
    (hf : ∀ x : Fin n → ℝ, ‖f x‖ ≤ C * Real.exp (-a * ∑ j : Fin n, (x j) ^ 2))
    (hcoeff : ∀ α : Fin n → ℕ,
      ‖∫ x : Fin n → ℝ, f x * (hermiteFun n α x : ℂ)‖ ≤
        C * Real.exp (-b * ((2 * multiIndexLen α + n : ℕ) : ℝ))) :
    f =ᵐ[volume] 0 := by
  have hC : 0 ≤ C := by
    have h0 := hf 0
    simp only [Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      Finset.sum_const_zero, mul_zero, Real.exp_zero, mul_one] at h0
    exact (norm_nonneg _).trans h0
  have hf_l2 : MemLp f 2 volume := memLp_of_gaussian_decay hf_meas ha hf
  let p : ℝ := (2 * a - 1) / (2 * (2 * a + 1))
  have htanh_eq : Real.tanh b = (1 - Real.exp (-2 * b)) / (1 + Real.exp (-2 * b)) := by
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
    have hpos : Real.exp b ≠ 0 := Real.exp_ne_zero b
    have hexp2 : Real.exp (-2 * b) = Real.exp (-b) / Real.exp b := by
      rw [← Real.exp_sub]; congr 1; ring
    rw [hexp2]
    field_simp [hpos]
  let t : ℝ := Real.exp (-2 * b)
  have ht0 : 0 < t := Real.exp_pos _
  have ht1 : t < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have h1t : 0 < 1 + t := by linarith
  have h2a_gt : 1 < 2 * a := by
    rw [htanh_eq] at hab
    have hlt : 1 + t < 2 * a * (1 - t) := by
      have h1 := mul_lt_mul_of_pos_right hab h1t
      have h2 : a * ((1 - t) / (1 + t)) * (1 + t) = a * (1 - t) := by
        field_simp [h1t.ne']
      linarith
    have h1mt : 0 < 1 - t := by linarith
    nlinarith
  have hp_pos : 0 < p := by dsimp only [p]; positivity
  have ht_lt : t < 2 * p := by
    rw [htanh_eq] at hab
    have hlt : 1 + t < 2 * a * (1 - t) := by
      have h1 := mul_lt_mul_of_pos_right hab h1t
      have h2 : a * ((1 - t) / (1 + t)) * (1 + t) = a * (1 - t) := by
        field_simp [h1t.ne']
      linarith
    have h2p : 2 * p = (2 * a - 1) / (2 * a + 1) := by dsimp only [p]; field_simp
    rw [h2p, lt_div_iff₀ (by linarith)]
    linarith
  have hexp4_lt : Real.exp (-4 * b) < 2 * p := by
    have hsq : Real.exp (-4 * b) = t ^ 2 := by
      dsimp only [t]; rw [← Real.exp_nat_mul]; congr 1; ring
    rw [hsq]
    exact lt_of_le_of_lt (by nlinarith) ht_lt
  let r0 : ℝ := max (1 / 2) (Real.exp (-4 * b) / (2 * p))
  have hr0_pos : 0 < r0 := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hr0_lt : r0 < 1 := max_lt (by norm_num) ((div_lt_one (by linarith)).mpr hexp4_lt)
  let s : ℝ := (1 + r0) / 2
  have hs_pos : 0 < s := by dsimp only [s]; linarith
  have hr0_lt_s : r0 < s := by dsimp only [s]; linarith
  have hs_lt : s < 1 := by dsimp only [s]; linarith
  let θ : ℝ := Real.sqrt s
  have hθ0 : 0 < θ := Real.sqrt_pos.mpr hs_pos
  have hθ1 : θ < 1 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt hs_pos.le hs_lt
  have hθ_sq : θ ^ 2 = s := Real.sq_sqrt hs_pos.le
  let q : ℝ := Real.exp (-4 * b) / (2 * θ ^ 2)
  have hq0 : 0 ≤ q := by dsimp only [q]; positivity
  have hqp : q < p := by
    dsimp only [q]
    rw [hθ_sq, div_lt_iff₀ (by linarith)]
    have hr0_le : Real.exp (-4 * b) / (2 * p) ≤ r0 := le_max_right _ _
    have hexp_le : Real.exp (-4 * b) ≤ r0 * (2 * p) := (div_le_iff₀ (by linarith)).mp hr0_le
    nlinarith
  let F : (Fin n → ℂ) → ℂ := fun w => ∫ x : Fin n → ℝ, bargmannKernel n w x * f x
  have hF_real (u : Fin n → ℝ) : F (fun j => (u j : ℂ)) = 0 := by
    let j0 : Fin n := ⟨0, hn⟩
    let h : ℂ → ℂ := fun z => F (Function.update (fun j => (u j : ℂ)) j0 z)
    have hh_diff : Differentiable ℂ h := bargmann_differentiable_slice hf_meas ha hf _ j0
    let M1 : ℝ := C * ((Real.sqrt (Real.sqrt Real.pi))⁻¹ * Real.sqrt (Real.pi / (a + 1 / 2))) ^ n
    have hM1 : 0 ≤ M1 := by positivity
    have hreal (x : ℝ) : ‖h (x : ℂ)‖ ≤ M1 * Real.exp (-p * x ^ 2) := by
      let u' : Fin n → ℝ := Function.update u j0 x
      have hu'_eq : Function.update (fun j => (u j : ℂ)) j0 (x : ℂ) = fun j => (u' j : ℂ) := by
        ext j
        by_cases hj : j = j0
        · simp [hj, u']
        · simp [hj, u']
      have hbd := bargmann_real_bound ha hC hf u'
      have hsum_le : x ^ 2 ≤ ∑ j : Fin n, (u' j) ^ 2 := by
        have hmem : j0 ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ j0
        have hle := Finset.single_le_sum (f := fun j : Fin n => (u' j) ^ 2)
          (fun _ _ => sq_nonneg _) hmem
        simpa [u'] using hle
      calc ‖h (x : ℂ)‖
          = ‖F (fun j => (u' j : ℂ))‖ := by dsimp only [h]; rw [hu'_eq]
        _ ≤ M1 * Real.exp (-p * ∑ j : Fin n, (u' j) ^ 2) := hbd
        _ ≤ M1 * Real.exp (-p * x ^ 2) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) hM1
    let S_rest : ℝ := ∑ j ∈ Finset.univ.erase j0, ‖(u j : ℂ)‖ ^ 2
    let M2 : ℝ := C * Real.exp (-b * n) * (Real.sqrt (1 - θ ^ 2))⁻¹ ^ n * Real.exp (q * S_rest)
    have hM2 : 0 ≤ M2 := by
      have h1 : 0 ≤ (Real.sqrt (1 - θ ^ 2))⁻¹ ^ n :=
        pow_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) _
      positivity
    have hall (z : ℂ) : ‖h z‖ ≤ M2 * Real.exp (q * ‖z‖ ^ 2) := by
      have hbd := bargmann_series_bound hf_l2 hC hθ0 hθ1 hcoeff
        (Function.update (fun j => (u j : ℂ)) j0 z)
      have hsum : ∑ j : Fin n, ‖Function.update (fun j => (u j : ℂ)) j0 z j‖ ^ 2 =
          ‖z‖ ^ 2 + S_rest := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j0), Function.update_self]
        congr 1
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
      refine hbd.trans_eq ?_
      dsimp only [M2, q]
      rw [hsum, mul_add, Real.exp_add]
      ring
    have hz_all := entire_phragmen_lindelof_vanish hh_diff hM1 hM2 hq0 hqp hreal hall
    have h0 := hz_all (u j0 : ℂ)
    simpa [h, Function.update_eq_self] using h0
  have hF_ind : ∀ k : ℕ, ∀ w : Fin n → ℂ,
      (∀ j : Fin n, k ≤ j.1 → ∃ r : ℝ, w j = (r : ℂ)) → F w = 0 := by
    intro k
    induction k with
    | zero =>
      intro w hw
      choose u hu using fun j : Fin n => hw j (Nat.zero_le j.1)
      have hw_eq : w = fun j => (u j : ℂ) := funext hu
      rw [hw_eq]
      exact hF_real u
    | succ k ih =>
      intro w hw
      by_cases hk : k < n
      · let j0 : Fin n := ⟨k, hk⟩
        let g : ℂ → ℂ := fun z => F (Function.update w j0 z)
        have hg_diff : Differentiable ℂ g := bargmann_differentiable_slice hf_meas ha hf w j0
        have hg_real (r : ℝ) : g (r : ℂ) = 0 := by
          refine ih (Function.update w j0 (r : ℂ)) fun j hj => ?_
          by_cases hjj : j = j0
          · exact ⟨r, by simp [hjj]⟩
          · have hne : j.1 ≠ k := fun h => hjj (Fin.ext h)
            have hj1 : k + 1 ≤ j.1 := Nat.lt_of_le_of_ne hj hne.symm
            simpa [hjj] using hw j hj1
        have hg_freq : ∃ᶠ z in 𝓝[≠] (0 : ℂ), g z = 0 := by
          rw [Filter.frequently_iff]
          intro U hU
          rw [mem_nhdsWithin_iff_exists_mem_nhds_inter] at hU
          rcases hU with ⟨V, hV, hVU⟩
          rw [Metric.mem_nhds_iff] at hV
          rcases hV with ⟨ε, hε, hVball⟩
          refine ⟨((ε / 2 : ℝ) : ℂ), hVU ⟨hVball ?_, ?_⟩, hg_real (ε / 2)⟩
          · rw [Metric.mem_ball, dist_zero_right, Complex.norm_real,
              Real.norm_of_nonneg (by positivity)]
            linarith
          · simp only [Set.mem_compl_iff, Set.mem_singleton_iff, Complex.ofReal_eq_zero]
            linarith
        have hg_zero : Set.EqOn g 0 Set.univ :=
          (Complex.analyticOnNhd_univ_iff_differentiable.mpr
            hg_diff).eqOn_zero_of_preconnected_of_frequently_eq_zero
            isPreconnected_univ (Set.mem_univ 0) hg_freq
        have h0 := hg_zero (Set.mem_univ (w j0))
        simpa [g, Function.update_eq_self] using h0
      · refine ih w fun j hj => hw j (by omega)
  have hF_zero (w : Fin n → ℂ) : F w = 0 :=
    hF_ind n w fun j hj => absurd hj (not_le_of_gt j.isLt)
  let h : (Fin n → ℝ) → ℂ := fun x =>
    Complex.exp (-((∑ j : Fin n, (x j) ^ 2 / 2 : ℝ) : ℂ)) * f x
  have hh_meas : AEStronglyMeasurable h volume :=
    (by fun_prop : Continuous fun x : Fin n → ℝ =>
      Complex.exp (-((∑ j : Fin n, (x j) ^ 2 / 2 : ℝ) : ℂ))).aestronglyMeasurable.mul hf_meas
  have hh_bd (x : Fin n → ℝ) : ‖h x‖ ≤ C * Real.exp (-a * ∑ j : Fin n, (x j) ^ 2) := by
    dsimp only [h]
    rw [norm_mul, Complex.norm_exp]
    have hre : (-((∑ j : Fin n, (x j) ^ 2 / 2 : ℝ) : ℂ)).re = -∑ j : Fin n, (x j) ^ 2 / 2 := by
      norm_cast
    rw [hre]
    have hexp_le : Real.exp (-∑ j : Fin n, (x j) ^ 2 / 2) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Finset.sum_nonneg fun _ _ => by positivity))
    calc Real.exp (-∑ j : Fin n, (x j) ^ 2 / 2) * ‖f x‖
        ≤ 1 * ‖f x‖ := mul_le_mul_of_nonneg_right hexp_le (norm_nonneg _)
      _ = ‖f x‖ := one_mul _
      _ ≤ C * Real.exp (-a * ∑ j : Fin n, (x j) ^ 2) := hf x
  have hh_l2 : MemLp h 2 volume := memLp_of_gaussian_decay hh_meas ha hh_bd
  have hh_int : Integrable h volume := by
    have hprod : Integrable (fun x : Fin n → ℝ =>
        C * ∏ j : Fin n, Real.exp (-a * (x j) ^ 2)) volume :=
      (Integrable.fintype_prod (f := fun (_ : Fin n) (t : ℝ) =>
        Real.exp (-a * t ^ 2)) fun _ => integrable_exp_neg_mul_sq ha).const_mul C
    refine hprod.mono' hh_meas (.of_forall fun x => ?_)
    refine (hh_bd x).trans_eq ?_
    rw [Finset.mul_sum, Real.exp_sum]
  let eLp : (Fin n → ℝ) ≃ᵐ EuclideanSpace ℝ (Fin n) := MeasurableEquiv.toLp 2 (Fin n → ℝ)
  have hmpLp : MeasurePreserving eLp volume volume :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin n)).symm
  let hE : EuclideanSpace ℝ (Fin n) → ℂ := fun y => h (eLp.symm y)
  have hhE_int : Integrable hE volume :=
    (hmpLp.symm.integrable_comp_emb eLp.symm.measurableEmbedding).mpr hh_int
  have hhE_l2 : MemLp hE 2 volume := hh_l2.comp_measurePreserving hmpLp.symm
  have hhE_fourier (ξE : EuclideanSpace ℝ (Fin n)) : 𝓕 hE ξE = 0 := by
    let ξ : Fin n → ℝ := fun j => -2 * Real.pi * ξE j
    let w : Fin n → ℂ := fun j => Complex.I * ((ξ j / Real.sqrt 2 : ℝ) : ℂ)
    have hFw := hF_zero w
    let c0 : ℂ := ((Real.sqrt (Real.sqrt Real.pi))⁻¹ : ℂ) ^ n *
      Complex.exp (∑ j : Fin n, -(w j ^ 2 / 2))
    have hc0_ne : c0 ≠ 0 := by
      refine mul_ne_zero (pow_ne_zero _ ?_) (Complex.exp_ne_zero _)
      exact_mod_cast inv_ne_zero (Real.sqrt_ne_zero'.mpr (Real.sqrt_pos.mpr Real.pi_pos))
    have hker (x : Fin n → ℝ) :
        bargmannKernel n w x * f x =
          c0 * (Complex.exp (-Complex.I * (2 * Real.pi * (∑ j : Fin n, x j * ξE j : ℝ) : ℂ)) *
            h x) := by
      dsimp only [bargmannKernel, bargmann1D, c0, h]
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        ← Complex.exp_sum]
      have hterm (j : Fin n) :
          -((x j ^ 2 / 2 : ℝ) : ℂ) + (Real.sqrt 2 : ℂ) * w j * (x j : ℂ) - w j ^ 2 / 2 =
            -(w j ^ 2 / 2) +
              (-Complex.I * (2 * Real.pi * ((x j * ξE j : ℝ) : ℂ))) +
              -((x j ^ 2 / 2 : ℝ) : ℂ) := by
        dsimp only [w, ξ]
        have hs2 : (Real.sqrt 2 : ℂ) ≠ 0 := by
          exact_mod_cast Real.sqrt_ne_zero'.mpr (by norm_num)
        push_cast
        field_simp [hs2]
        ring
      simp_rw [hterm, Finset.sum_add_distrib]
      rw [Complex.exp_add, Complex.exp_add]
      have hsum_inner : ∑ j : Fin n, (-Complex.I * (2 * Real.pi * ((x j * ξE j : ℝ) : ℂ))) =
          -Complex.I * (2 * Real.pi * (∑ j : Fin n, x j * ξE j : ℝ) : ℂ) := by
        rw [← Finset.mul_sum, ← Finset.mul_sum]
        push_cast; rfl
      have hsum_sq : ∑ j : Fin n, -((x j ^ 2 / 2 : ℝ) : ℂ) =
          -((∑ j : Fin n, x j ^ 2 / 2 : ℝ) : ℂ) := by
        push_cast; simp only [Finset.sum_neg_distrib]
      rw [hsum_inner, hsum_sq]
      ring
    have hF_eq : F w = c0 * 𝓕 hE ξE := by
      dsimp only [F]
      simp_rw [hker]
      rw [integral_const_mul, ← hmpLp.symm.integral_comp', Real.fourier_eq']
      congr 1
      refine integral_congr_ae (.of_forall fun y => ?_)
      dsimp only [hE]
      rw [smul_eq_mul]
      congr 2
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
      have hy_eq : ∀ j, (eLp.symm y) j = y.ofLp j := fun _ => rfl
      have hsum_swap : ∑ j : Fin n, (eLp.symm y) j * ξE j = ∑ j : Fin n, ξE.ofLp j * y.ofLp j :=
        Finset.sum_congr rfl fun j _ => by rw [hy_eq j, mul_comm]
      rw [hsum_swap]
      push_cast; ring
    rw [hFw] at hF_eq
    exact (mul_eq_zero.mp hF_eq.symm).resolve_left hc0_ne
  have hhE_zero : hE =ᵐ[volume] 0 :=
    ae_eq_zero_of_integrable_of_memLp_of_fourier_eq_zero hhE_int hhE_l2 hhE_fourier
  have hh_zero : h =ᵐ[volume] 0 := by
    have hcomp := hmpLp.quasiMeasurePreserving.ae_eq_comp hhE_zero
    filter_upwards [hcomp] with x hx
    simpa [hE] using hx
  filter_upwards [hh_zero] with x hx
  have hexp_ne : Complex.exp (-((∑ j : Fin n, (x j) ^ 2 / 2 : ℝ) : ℂ)) ≠ 0 :=
    Complex.exp_ne_zero _
  simpa [h, hexp_ne] using hx

end Papers.thangavelu_hardys_theorem_heisenberg_group_2001

end
