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
public import Papers.thangavelu_hardys_theorem_heisenberg_group_2001.ClassicalHardy
public import Papers.thangavelu_hardys_theorem_heisenberg_group_2001.Defs

import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.RingTheory.Polynomial.Hermite.Gaussian
import Mathlib.Tactic.Linter.Style

/-!
# Hermite Functions, Completeness, and `HilbertBasis`

This module develops the $L^2(\mathbb{R}^n)$ Hermite orthonormal basis $\{\Phi_\alpha^\lambda\}$
(`main.tex:295-297`):

* 1D raising identity `(x - d/dx) \Phi_k = \sqrt{2(k+1)} \Phi_{k+1}`, Rodrigues formula,
  orthonormality, and Fourier eigenfunction identity
  $\int_{\mathbb{R}} e^{i x y} \Phi_k(x)\,dx = \sqrt{2\pi}\, i^k \Phi_k(y)$.
* Completeness of `hermiteFun1D` in $L^2(\mathbb{R})$ and `hermiteFunScaled n lam` in
  $L^2(\mathbb{R}^n)$ ($\lambda \neq 0$), yielding the `HilbertBasis (Fin n → ℕ) ℂ (L2Rn n)`
  `hermiteBasis`.
* `fourierTransform_hermiteFun`: the $n$-dimensional Fourier transform eigenfunction identity.
-/

public section

noncomputable section

open MeasureTheory Complex Real Set Filter Topology Polynomial
open scoped ENNReal FourierTransform InnerProductSpace ComplexInnerProductSpace

namespace Papers.thangavelu_hardys_theorem_heisenberg_group_2001

/-! ### 1. Polynomial–Gaussian Integrability and One-Dimensional Hermite Functions -/

private noncomputable def hermiteReal (k : ℕ) : Polynomial ℝ :=
  (Polynomial.hermite k).map (Int.castRingHom ℝ)

private lemma hermiteReal_eval (k : ℕ) (x : ℝ) :
    (hermiteReal k).eval x = Polynomial.aeval x (Polynomial.hermite k) := by
  simp only [hermiteReal, eval_map]
  rfl

private lemma hermiteReal_natDegree (k : ℕ) : (hermiteReal k).natDegree = k := by
  dsimp only [hermiteReal]
  rw [Polynomial.natDegree_map_eq_of_injective Int.cast_injective,
    Polynomial.natDegree_hermite]

private lemma hermiteReal_leadingCoeff (k : ℕ) : (hermiteReal k).leadingCoeff = 1 := by
  dsimp only [hermiteReal]
  rw [Polynomial.leadingCoeff_map_of_injective Int.cast_injective,
    Polynomial.leadingCoeff_hermite]
  simp

private lemma hermiteFun1D_eq_eval (k : ℕ) (x : ℝ) :
    hermiteFun1D k x =
      (Real.sqrt ((k.factorial : ℝ) * Real.sqrt Real.pi))⁻¹ *
        (hermiteReal k).eval (Real.sqrt 2 * x) * Real.exp (-(x ^ 2 / 2)) := by
  rw [hermiteFun1D_def, hermiteReal_eval]

private lemma continuous_poly_eval (P : Polynomial ℝ) : Continuous (fun x : ℝ => P.eval x) := by
  induction P using Polynomial.induction_on with
  | C r => simpa using continuous_const
  | add p q hp hq =>
    have hadd : (fun x : ℝ => (p + q).eval x) = fun x => p.eval x + q.eval x :=
      funext fun x => eval_add
    rw [hadd]
    exact hp.add hq
  | monomial n r _ =>
    have hm : (fun x : ℝ => (C r * X ^ (n + 1)).eval x) = fun x => r * x ^ (n + 1) :=
      funext fun x => by simp
    rw [hm]
    exact continuous_const.mul (continuous_pow (n + 1))

private lemma differentiable_poly_eval (P : Polynomial ℝ) :
    Differentiable ℝ (fun x : ℝ => P.eval x) :=
  fun _ => Polynomial.differentiableAt P

private lemma memLp_two_integrable_sq_norm {E : Type*} [NormedAddCommGroup E]
    {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → E} (hf : MemLp f 2 μ) :
    Integrable (fun x => ‖f x‖ ^ 2) μ :=
  (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf

private lemma integrable_poly_mul_rexp_neg_mul_sq (P : Polynomial ℝ) {c : ℝ} (hc : 0 < c) :
    Integrable (fun x : ℝ => P.eval x * Real.exp (-c * x ^ 2)) volume := by
  have hnorm : ∀ n : ℕ, Integrable (fun x : ℝ => x ^ n * Real.exp (-c * x ^ 2)) volume := by
    intro n
    have hpow : Integrable (fun x : ℝ => x ^ (n : ℝ) * Real.exp (-c * x ^ 2)) volume :=
      integrable_rpow_mul_exp_neg_mul_sq hc (by linarith : (-1 : ℝ) < (n : ℝ))
    have hpos : IntegrableOn (fun x : ℝ => |x| ^ n * Real.exp (-c * x ^ 2)) (Set.Ici 0) volume := by
      refine hpow.integrableOn.congr_fun (fun x hx => ?_) measurableSet_Ici
      dsimp only
      rw [abs_of_nonneg hx, Real.rpow_natCast]
    have hneg : IntegrableOn (fun x : ℝ => |x| ^ n * Real.exp (-c * x ^ 2)) (Set.Iio 0) volume := by
      rw [← (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
        (Homeomorph.neg ℝ).measurableEmbedding]
      simp only [Function.comp_def, neg_sq, abs_neg, Set.neg_preimage, Set.neg_Iio, neg_zero]
      exact hpos.mono_set Set.Ioi_subset_Ici_self
    have habs : Integrable (fun x : ℝ => |x| ^ n * Real.exp (-c * x ^ 2)) volume := by
      rw [← integrableOn_univ, ← @Set.Iio_union_Ici _ _ (0 : ℝ)]
      exact hneg.union hpos
    refine habs.mono' ((continuous_pow n).mul (by fun_prop)).aestronglyMeasurable
      (.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), abs_pow]
  induction P using Polynomial.induction_on with
  | C r => simpa using (hnorm 0).const_mul r
  | add p q hp hq =>
    have hadd : (fun x : ℝ => (p + q).eval x * Real.exp (-c * x ^ 2)) =
        fun x : ℝ => p.eval x * Real.exp (-c * x ^ 2) + q.eval x * Real.exp (-c * x ^ 2) := by
      ext x; simp [add_mul]
    rw [hadd]
    exact hp.add hq
  | monomial n r _ =>
    have h1 : (fun x : ℝ => (C r * X ^ (n + 1)).eval x * Real.exp (-c * x ^ 2)) =
        fun x : ℝ => r * (x ^ (n + 1) * Real.exp (-c * x ^ 2)) := by
      ext x; simp [mul_assoc]
    rw [h1]
    exact (hnorm (n + 1)).const_mul r

private lemma integrable_abs_pow_mul_rexp_neg_mul_sq_add_mul_abs
    {α : ℝ} (hα : 0 < α) (R : ℝ) (k : ℕ) :
    Integrable (fun x : ℝ => |x| ^ k * Real.exp (-α * x ^ 2 + R * |x|)) volume := by
  have hbase : Integrable (fun x : ℝ => |x| ^ k * Real.exp (-(α / 2) * x ^ 2)) volume := by
    have h1 := (integrable_poly_mul_rexp_neg_mul_sq (X ^ k) (by positivity : 0 < α / 2)).norm
    refine h1.congr (.of_forall fun x => ?_)
    dsimp only
    rw [Real.norm_eq_abs, eval_pow, eval_X, abs_mul, abs_pow, abs_of_pos (Real.exp_pos _)]
  refine (hbase.const_mul (Real.exp (R ^ 2 / (2 * α)))).mono' (by fun_prop)
    (.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (abs_nonneg _) _) (Real.exp_pos _).le)]
  have hquad : R * |x| ≤ (α / 2) * x ^ 2 + R ^ 2 / (2 * α) := by
    have h1 : R * |x| ≤ |R| * |x| := mul_le_mul_of_nonneg_right (le_abs_self R) (abs_nonneg x)
    have h2 : 0 ≤ (α * |x| - |R|) ^ 2 := sq_nonneg _
    have h3 : 2 * α * (|R| * |x|) ≤ α ^ 2 * x ^ 2 + R ^ 2 := by
      rw [← sq_abs x, ← sq_abs R]
      nlinarith [sq_abs x, sq_abs R]
    have h4 : |R| * |x| ≤ (α / 2) * x ^ 2 + R ^ 2 / (2 * α) := by
      have := div_le_div_of_nonneg_right h3 (by positivity : 0 ≤ 2 * α)
      refine this.trans_eq' ?_ |>.trans_eq ?_
      · field_simp [hα.ne']
      · field_simp [hα.ne']
    exact h1.trans h4
  calc |x| ^ k * Real.exp (-α * x ^ 2 + R * |x|)
      ≤ |x| ^ k * Real.exp (-α * x ^ 2 + ((α / 2) * x ^ 2 + R ^ 2 / (2 * α))) := by
        gcongr
    _ = Real.exp (R ^ 2 / (2 * α)) * (|x| ^ k * Real.exp (-(α / 2) * x ^ 2)) := by
        rw [show -α * x ^ 2 + (α / 2 * x ^ 2 + R ^ 2 / (2 * α)) =
          R ^ 2 / (2 * α) + -(α / 2) * x ^ 2 by ring, Real.exp_add]
        ring

lemma continuous_hermiteFun1D (k : ℕ) : Continuous (hermiteFun1D k) := by
  have heq : hermiteFun1D k = fun x =>
      (Real.sqrt ((k.factorial : ℝ) * Real.sqrt Real.pi))⁻¹ *
        (hermiteReal k).eval (Real.sqrt 2 * x) * Real.exp (-(x ^ 2 / 2)) :=
    funext (hermiteFun1D_eq_eval k)
  rw [heq]
  exact (continuous_const.mul ((continuous_poly_eval _).comp
    (continuous_const.mul continuous_id))).mul (by fun_prop)

lemma integrable_hermiteFun1D (k : ℕ) : Integrable (hermiteFun1D k) volume := by
  let P : Polynomial ℝ :=
    C (Real.sqrt ((k.factorial : ℝ) * Real.sqrt Real.pi))⁻¹ *
      (hermiteReal k).comp (C (Real.sqrt 2) * X)
  have heq : hermiteFun1D k = fun x => P.eval x * Real.exp (-(1 / 2 : ℝ) * x ^ 2) := by
    ext x
    rw [hermiteFun1D_eq_eval]
    simp only [P, eval_mul, eval_C, eval_comp, eval_X]
    ring_nf
  rw [heq]
  exact integrable_poly_mul_rexp_neg_mul_sq P (by norm_num)

lemma hermiteFun1D_memLp (k : ℕ) :
    MemLp (fun x : ℝ => (hermiteFun1D k x : ℂ)) 2 volume := by
  refine (memLp_two_iff_integrable_sq_norm (continuous_ofReal.comp
    (continuous_hermiteFun1D k)).aestronglyMeasurable).mpr ?_
  let P : Polynomial ℝ :=
    C (Real.sqrt ((k.factorial : ℝ) * Real.sqrt Real.pi))⁻¹ *
      (hermiteReal k).comp (C (Real.sqrt 2) * X)
  have heq : (fun x : ℝ => ‖((ofReal ∘ hermiteFun1D k) x)‖ ^ 2) =
      fun x : ℝ => (P ^ 2).eval x * Real.exp (-1 * x ^ 2) := by
    ext x
    dsimp only [Function.comp_def]
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, hermiteFun1D_eq_eval]
    simp only [P, eval_pow, eval_mul, eval_C, eval_comp, eval_X]
    rw [mul_pow, mul_pow, ← Real.exp_nat_mul]
    congr 1; ring_nf
  rw [heq]
  exact integrable_poly_mul_rexp_neg_mul_sq (P ^ 2) zero_lt_one

lemma hermiteFun1D_raising (k : ℕ) (x : ℝ) :
    x * hermiteFun1D k x - deriv (hermiteFun1D k) x =
      Real.sqrt (2 * (k + 1 : ℝ)) * hermiteFun1D (k + 1) x := by
  let c : ℕ → ℝ := fun m => (Real.sqrt ((m.factorial : ℝ) * Real.sqrt Real.pi))⁻¹
  let H : ℕ → ℝ → ℝ := fun m y => Polynomial.aeval (Real.sqrt 2 * y) (Polynomial.hermite m)
  have hc_succ : c k = Real.sqrt (k + 1 : ℝ) * c (k + 1) := by
    dsimp only [c]
    have hfac : ((k + 1).factorial : ℝ) * Real.sqrt Real.pi =
        (k + 1 : ℝ) * ((k.factorial : ℝ) * Real.sqrt Real.pi) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hsq : Real.sqrt (((k + 1).factorial : ℝ) * Real.sqrt Real.pi) =
        Real.sqrt (k + 1 : ℝ) * Real.sqrt ((k.factorial : ℝ) * Real.sqrt Real.pi) := by
      rw [hfac, Real.sqrt_mul (by positivity)]
    rw [hsq]
    have hk1 : Real.sqrt (k + 1 : ℝ) ≠ 0 := by positivity
    have hk : Real.sqrt ((k.factorial : ℝ) * Real.sqrt Real.pi) ≠ 0 := by positivity
    field_simp [hk1, hk]
  have hderiv_H : HasDerivAt (H k)
      (Real.sqrt 2 * Polynomial.aeval (Real.sqrt 2 * x)
        (Polynomial.derivative (Polynomial.hermite k))) x := by
    have hd1 : HasDerivAt (fun y : ℝ => Real.sqrt 2 * y) (Real.sqrt 2) x := by
      simpa using (hasDerivAt_id x).const_mul (Real.sqrt 2)
    have hd2 : HasDerivAt (fun u : ℝ => Polynomial.aeval u (Polynomial.hermite k))
        (Polynomial.aeval (Real.sqrt 2 * x) (Polynomial.derivative (Polynomial.hermite k)))
        (Real.sqrt 2 * x) :=
      (Polynomial.hermite k).hasDerivAt_aeval (Real.sqrt 2 * x)
    exact (hd2.comp x hd1).congr_deriv (mul_comm _ _)
  have hderiv_exp : HasDerivAt (fun y : ℝ => Real.exp (-(y ^ 2 / 2)))
      (-x * Real.exp (-(x ^ 2 / 2))) x := by
    have hpoly : HasDerivAt (fun y : ℝ => -(y ^ 2 / 2)) (-x) x := by
      have h1 := ((hasDerivAt_pow 2 x).div_const 2).neg
      exact h1.congr_deriv (by ring)
    exact hpoly.exp.congr_deriv (by ring)
  have hderiv_all : HasDerivAt (hermiteFun1D k)
      (c k * (Real.sqrt 2 * Polynomial.aeval (Real.sqrt 2 * x)
        (Polynomial.derivative (Polynomial.hermite k)) * Real.exp (-(x ^ 2 / 2)) +
        H k x * (-x * Real.exp (-(x ^ 2 / 2))))) x := by
    have hf : hermiteFun1D k = fun y => c k * (H k y * Real.exp (-(y ^ 2 / 2))) := by
      ext y; rw [hermiteFun1D_def]; dsimp only [c, H]; ring
    rw [hf]
    exact (hderiv_H.mul hderiv_exp).const_mul (c k)
  rw [hderiv_all.deriv]
  have hrec : H (k + 1) x = Real.sqrt 2 * x * H k x -
      Polynomial.aeval (Real.sqrt 2 * x) (Polynomial.derivative (Polynomial.hermite k)) := by
    dsimp only [H]
    rw [Polynomial.hermite_succ, map_sub, map_mul, aeval_X]
  simp_rw [hermiteFun1D_def]
  change x * (c k * H k x * Real.exp (-(x ^ 2 / 2))) -
      c k * (Real.sqrt 2 * Polynomial.aeval (Real.sqrt 2 * x)
        (Polynomial.derivative (Polynomial.hermite k)) * Real.exp (-(x ^ 2 / 2)) +
        H k x * (-x * Real.exp (-(x ^ 2 / 2)))) =
      Real.sqrt (2 * (k + 1 : ℝ)) * (c (k + 1) * H (k + 1) x * Real.exp (-(x ^ 2 / 2)))
  rw [hrec, hc_succ, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := by rw [← sq, Real.sq_sqrt (by norm_num)]
  calc x * (Real.sqrt (k + 1 : ℝ) * c (k + 1) * H k x * Real.exp (-(x ^ 2 / 2))) -
        Real.sqrt (k + 1 : ℝ) * c (k + 1) * (Real.sqrt 2 * Polynomial.aeval (Real.sqrt 2 * x)
          (Polynomial.derivative (Polynomial.hermite k)) * Real.exp (-(x ^ 2 / 2)) +
          H k x * (-x * Real.exp (-(x ^ 2 / 2))))
      = Real.sqrt (k + 1 : ℝ) * c (k + 1) * Real.exp (-(x ^ 2 / 2)) *
          ((Real.sqrt 2 * Real.sqrt 2) * x * H k x - Real.sqrt 2 *
            Polynomial.aeval (Real.sqrt 2 * x)
              (Polynomial.derivative (Polynomial.hermite k))) := by rw [hsq]; ring
    _ = Real.sqrt 2 * Real.sqrt (k + 1 : ℝ) *
          (c (k + 1) * (Real.sqrt 2 * x * H k x - Polynomial.aeval (Real.sqrt 2 * x)
            (Polynomial.derivative (Polynomial.hermite k))) * Real.exp (-(x ^ 2 / 2))) := by
        ring

private lemma deriv_iter_scale (g : ℝ → ℝ) (a : ℝ)
    (hg : ∀ n : ℕ, Differentiable ℝ (deriv^[n] g)) :
    ∀ k : ℕ, ∀ x : ℝ, deriv^[k] (fun y => g (a * y)) x = a ^ k * (deriv^[k] g) (a * x) := by
  intro k
  induction k with
  | zero => intro x; simp
  | succ k ih =>
    intro x
    have hf : deriv^[k] (fun y => g (a * y)) = fun y => a ^ k * (deriv^[k] g) (a * y) :=
      funext ih
    rw [Function.iterate_succ_apply', hf, deriv_const_mul_field]
    have hcomp : HasDerivAt (fun y : ℝ => (deriv^[k] g) (a * y))
        (a * deriv (deriv^[k] g) (a * x)) x := by
      have hd1 : HasDerivAt (fun y : ℝ => a * y) a x := by
        simpa using (hasDerivAt_id x).const_mul a
      have hd2 := (hg k (a * x)).hasDerivAt
      exact (hd2.comp x hd1).congr_deriv (mul_comm _ _)
    rw [hcomp.deriv, ← Function.iterate_succ_apply' (f := deriv), pow_succ']
    ring

private lemma differentiable_deriv_iter_gaussian :
    ∀ k : ℕ, Differentiable ℝ (deriv^[k] (fun y : ℝ => Real.exp (-(y ^ 2 / 2)))) := by
  intro k
  have hfun : deriv^[k] (fun y : ℝ => Real.exp (-(y ^ 2 / 2))) =
      fun x : ℝ => (-1 : ℝ) ^ k * (hermiteReal k).eval x * Real.exp (-(x ^ 2 / 2)) := by
    ext x
    rw [Polynomial.deriv_gaussian_eq_hermite_mul_gaussian k, hermiteReal_eval]
  rw [hfun]
  exact (((differentiable_poly_eval _).const_mul _).mul (by fun_prop))

lemma hermiteFun1D_eq_deriv_gaussian (k : ℕ) (x : ℝ) :
    Real.exp (-(x ^ 2 / 2)) * hermiteFun1D k x =
      (Real.sqrt ((k.factorial : ℝ) * Real.sqrt Real.pi))⁻¹ * (-Real.sqrt 2)⁻¹ ^ k *
        deriv^[k] (fun y : ℝ => Real.exp (-(y ^ 2))) x := by
  have hscale : (fun y : ℝ => Real.exp (-(y ^ 2))) =
      fun y : ℝ => (fun u : ℝ => Real.exp (-(u ^ 2 / 2))) (Real.sqrt 2 * y) := by
    ext y; congr 1; rw [mul_pow, Real.sq_sqrt (by norm_num)]; ring
  rw [hscale, deriv_iter_scale _ (Real.sqrt 2) differentiable_deriv_iter_gaussian]
  rw [Polynomial.deriv_gaussian_eq_hermite_mul_gaussian]
  have hsq : Real.exp (-((Real.sqrt 2 * x) ^ 2 / 2)) = Real.exp (-(x ^ 2)) := by
    congr 1; rw [mul_pow, Real.sq_sqrt (by norm_num)]; ring
  rw [hsq, hermiteFun1D_def]
  have hsqrt2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hneg : (-Real.sqrt 2)⁻¹ ^ k * (Real.sqrt 2 ^ k * (-1 : ℝ) ^ k) = 1 := by
    rw [← mul_pow, ← mul_pow]
    have h1 : (-Real.sqrt 2)⁻¹ * (Real.sqrt 2 * (-1 : ℝ)) = 1 := by field_simp [hsqrt2]
    rw [h1, one_pow]
  calc Real.exp (-(x ^ 2 / 2)) *
        ((Real.sqrt ((k.factorial : ℝ) * Real.sqrt Real.pi))⁻¹ *
          Polynomial.aeval (Real.sqrt 2 * x) (Polynomial.hermite k) *
          Real.exp (-(x ^ 2 / 2)))
      = (Real.sqrt ((k.factorial : ℝ) * Real.sqrt Real.pi))⁻¹ *
          Polynomial.aeval (Real.sqrt 2 * x) (Polynomial.hermite k) *
          (Real.exp (-(x ^ 2 / 2)) * Real.exp (-(x ^ 2 / 2))) := by ring
    _ = (Real.sqrt ((k.factorial : ℝ) * Real.sqrt Real.pi))⁻¹ *
          Polynomial.aeval (Real.sqrt 2 * x) (Polynomial.hermite k) * Real.exp (-(x ^ 2)) := by
        rw [← Real.exp_add]; congr 2; ring
    _ = (Real.sqrt ((k.factorial : ℝ) * Real.sqrt Real.pi))⁻¹ *
          ((-Real.sqrt 2)⁻¹ ^ k * (Real.sqrt 2 ^ k * (-1 : ℝ) ^ k)) *
          Polynomial.aeval (Real.sqrt 2 * x) (Polynomial.hermite k) * Real.exp (-(x ^ 2)) := by
        rw [hneg, mul_one]
    _ = _ := by ring

private lemma integral_poly_mul_deriv_iter_gaussian (P : Polynomial ℝ) (k : ℕ) :
    ∫ x : ℝ, P.eval x * deriv^[k] (fun y : ℝ => Real.exp (-(y ^ 2))) x =
      (-1 : ℝ) ^ k * ∫ x : ℝ, ((Polynomial.derivative^[k] P).eval x) * Real.exp (-(x ^ 2)) := by
  have hderiv_gauss_eq (m : ℕ) :
      deriv^[m] (fun y : ℝ => Real.exp (-(y ^ 2))) =
        fun x : ℝ => (C (Real.sqrt 2 ^ m * (-1 : ℝ) ^ m) *
          (hermiteReal m).comp (C (Real.sqrt 2) * X)).eval x * Real.exp (-(x ^ 2)) := by
    ext x
    have hscale : (fun y : ℝ => Real.exp (-(y ^ 2))) =
        fun y : ℝ => (fun u : ℝ => Real.exp (-(u ^ 2 / 2))) (Real.sqrt 2 * y) := by
      ext y; congr 1; rw [mul_pow, Real.sq_sqrt (by norm_num)]; ring
    rw [hscale, deriv_iter_scale _ (Real.sqrt 2) differentiable_deriv_iter_gaussian]
    rw [Polynomial.deriv_gaussian_eq_hermite_mul_gaussian]
    have hsq : Real.exp (-((Real.sqrt 2 * x) ^ 2 / 2)) = Real.exp (-(x ^ 2)) := by
      congr 1; rw [mul_pow, Real.sq_sqrt (by norm_num)]; ring
    rw [hsq, ← hermiteReal_eval]
    simp only [eval_mul, eval_C, eval_comp, eval_X]
    ring
  induction k generalizing P with
  | zero => simp
  | succ k ih =>
    have hibp : ∫ x : ℝ, P.eval x * deriv^[k + 1] (fun y : ℝ => Real.exp (-(y ^ 2))) x =
        -∫ x : ℝ, ((Polynomial.derivative P).eval x) *
          deriv^[k] (fun y : ℝ => Real.exp (-(y ^ 2))) x := by
      let Q : Polynomial ℝ :=
        C (Real.sqrt 2 ^ k * (-1 : ℝ) ^ k) * (hermiteReal k).comp (C (Real.sqrt 2) * X)
      let Q1 : Polynomial ℝ :=
        C (Real.sqrt 2 ^ (k + 1) * (-1 : ℝ) ^ (k + 1)) *
          (hermiteReal (k + 1)).comp (C (Real.sqrt 2) * X)
      have hgm : ∀ x : ℝ, deriv^[k] (fun y : ℝ => Real.exp (-(y ^ 2))) x =
          Q.eval x * Real.exp (-(x ^ 2)) := fun x => congrFun (hderiv_gauss_eq k) x
      have hgm1 : ∀ x : ℝ, deriv^[k + 1] (fun y : ℝ => Real.exp (-(y ^ 2))) x =
          Q1.eval x * Real.exp (-(x ^ 2)) := fun x => congrFun (hderiv_gauss_eq (k + 1)) x
      have hdiff_v : Differentiable ℝ (deriv^[k] (fun y : ℝ => Real.exp (-(y ^ 2)))) := by
        rw [funext hgm]; exact (differentiable_poly_eval Q).mul (by fun_prop)
      have hint_R (R : Polynomial ℝ) :
          Integrable (fun x : ℝ => R.eval x * Real.exp (-(x ^ 2))) volume := by
        simpa [neg_one_mul] using integrable_poly_mul_rexp_neg_mul_sq R zero_lt_one
      have hu'v_int : Integrable (fun x : ℝ => (Polynomial.derivative P).eval x *
          deriv^[k] (fun y : ℝ => Real.exp (-(y ^ 2))) x) volume := by
        refine (hint_R (Polynomial.derivative P * Q)).congr (.of_forall fun x => ?_)
        dsimp only; rw [hgm x]; simp [mul_assoc]
      have huv'_int : Integrable (fun x : ℝ => P.eval x *
          deriv^[k + 1] (fun y : ℝ => Real.exp (-(y ^ 2))) x) volume := by
        refine (hint_R (P * Q1)).congr (.of_forall fun x => ?_)
        dsimp only; rw [hgm1 x]; simp [mul_assoc]
      have huv_int : Integrable (fun x : ℝ => P.eval x *
          deriv^[k] (fun y : ℝ => Real.exp (-(y ^ 2))) x) volume := by
        refine (hint_R (P * Q)).congr (.of_forall fun x => ?_)
        dsimp only; rw [hgm x]; simp [mul_assoc]
      exact integral_mul_deriv_eq_deriv_mul_of_integrable
        (u := fun x => P.eval x) (u' := fun x => (Polynomial.derivative P).eval x)
        (v := deriv^[k] (fun y : ℝ => Real.exp (-(y ^ 2))))
        (v' := deriv^[k + 1] (fun y : ℝ => Real.exp (-(y ^ 2))))
        (fun x _ => P.hasDerivAt x)
        (fun x _ => by rw [Function.iterate_succ_apply']; exact (hdiff_v x).hasDerivAt)
        huv'_int hu'v_int huv_int
    rw [hibp, ih (Polynomial.derivative P), Function.iterate_succ_apply, pow_succ]
    ring

private lemma iterate_derivative_sub_poly (p q : Polynomial ℝ) (m : ℕ) :
    Polynomial.derivative^[m] (p - q) =
      Polynomial.derivative^[m] p - Polynomial.derivative^[m] q := by
  induction m generalizing p q with
  | zero => simp
  | succ m ih =>
    simp only [Function.iterate_succ_apply, derivative_sub, ih]

private lemma iterate_derivative_add_poly (p q : Polynomial ℝ) (m : ℕ) :
    Polynomial.derivative^[m] (p + q) =
      Polynomial.derivative^[m] p + Polynomial.derivative^[m] q := by
  induction m generalizing p q with
  | zero => simp
  | succ m ih =>
    simp only [Function.iterate_succ_apply, derivative_add, ih]

private lemma natDegree_sub_lt_of_eq {p q : Polynomial ℝ} {n : ℕ} (hn : 0 < n)
    (hp : p.natDegree = n) (hq : q.natDegree = n) (hl : p.leadingCoeff = q.leadingCoeff) :
    (p - q).natDegree < n := by
  by_cases h0 : p - q = 0
  · rwa [h0, natDegree_zero]
  · refine lt_of_le_of_ne (natDegree_sub_le_iff_left (hq.le) |>.mpr hp.le) ?_
    intro h_eq
    have hc1 : p.coeff n = p.leadingCoeff := by rw [← hp, coeff_natDegree]
    have hc2 : q.coeff n = q.leadingCoeff := by rw [← hq, coeff_natDegree]
    have hc : (p - q).coeff n = 0 := by rw [coeff_sub, hc1, hc2, hl, sub_self]
    have hne := leadingCoeff_ne_zero.mpr h0
    rw [← coeff_natDegree, h_eq, hc] at hne
    exact hne rfl

lemma integral_hermiteFun1D_mul (j k : ℕ) :
    ∫ x : ℝ, hermiteFun1D j x * hermiteFun1D k x = if j = k then 1 else 0 := by
  wlog hjk : j ≤ k generalizing j k
  · have hkj : k ≤ j := le_of_not_ge hjk
    have heq : (fun x : ℝ => hermiteFun1D j x * hermiteFun1D k x) =
        fun x : ℝ => hermiteFun1D k x * hermiteFun1D j x := funext fun x => mul_comm _ _
    rw [heq, this k j hkj]
    simp [eq_comm]
  let P : Polynomial ℝ := (hermiteReal j).comp (C (Real.sqrt 2) * X)
  have hprod : (fun x : ℝ => hermiteFun1D j x * hermiteFun1D k x) =
      fun x : ℝ => (Real.sqrt ((j.factorial : ℝ) * Real.sqrt Real.pi))⁻¹ *
        (Real.sqrt ((k.factorial : ℝ) * Real.sqrt Real.pi))⁻¹ * (-Real.sqrt 2)⁻¹ ^ k *
        (P.eval x * deriv^[k] (fun y : ℝ => Real.exp (-(y ^ 2))) x) := by
    ext x
    have h1 := hermiteFun1D_eq_deriv_gaussian k x
    have h2 : hermiteFun1D j x * hermiteFun1D k x =
        ((Real.sqrt ((j.factorial : ℝ) * Real.sqrt Real.pi))⁻¹ * P.eval x) *
          (Real.exp (-(x ^ 2 / 2)) * hermiteFun1D k x) := by
      rw [hermiteFun1D_eq_eval j x]
      simp only [P, eval_comp, eval_mul, eval_C, eval_X]
      ring
    rw [h2, h1]
    ring
  rw [hprod, integral_const_mul, integral_poly_mul_deriv_iter_gaussian P k]
  by_cases hlt : j < k
  · have hdeg : P.natDegree ≤ j := by
      dsimp only [P]
      calc ((hermiteReal j).comp (C (Real.sqrt 2) * X)).natDegree
          ≤ (hermiteReal j).natDegree * (C (Real.sqrt 2) * X).natDegree := natDegree_comp_le
        _ ≤ j * 1 := by
            gcongr
            · exact (hermiteReal_natDegree j).le
            · exact (natDegree_C_mul_le _ _).trans natDegree_X_le
        _ = j := mul_one j
    have hzero : Polynomial.derivative^[k] P = 0 :=
      Polynomial.iterate_derivative_eq_zero (lt_of_le_of_lt hdeg hlt)
    rw [ite_eq_right_iff.mpr (fun h => absurd h hlt.ne), hzero]
    simp
  · have heq : j = k := le_antisymm hjk (le_of_not_gt hlt)
    subst heq
    rw [ite_eq_left_iff.mpr (fun h => absurd rfl h)]
    have hdegX : (C (Real.sqrt 2) * X).natDegree = 1 :=
      natDegree_C_mul_X _ (Real.sqrt_ne_zero'.mpr (by norm_num))
    have hPdeg : P.natDegree = j := by
      dsimp only [P]; rw [natDegree_comp, hermiteReal_natDegree, hdegX, mul_one]
    have hPlead : P.leadingCoeff = Real.sqrt 2 ^ j := by
      dsimp only [P]
      rw [leadingCoeff_comp (by rw [hdegX]; norm_num), hermiteReal_leadingCoeff, one_mul,
        hermiteReal_natDegree]
      simp
    have hsplit : P = C (Real.sqrt 2 ^ j) * X ^ j + (P - C (Real.sqrt 2 ^ j) * X ^ j) := by
      ring
    have hrem_zero : Polynomial.derivative^[j] (P - C (Real.sqrt 2 ^ j) * X ^ j) = 0 := by
      by_cases hj0 : j = 0
      · subst hj0
        have hsub0 : P - C (Real.sqrt 2 ^ 0) * X ^ 0 = 0 := by
          simp [P, hermiteReal, Polynomial.hermite_zero]
        rw [hsub0, Polynomial.iterate_derivative_zero]
      · have hCdeg : (C (Real.sqrt 2 ^ j) * X ^ j).natDegree = j :=
          natDegree_C_mul_X_pow _ _ (pow_ne_zero _ (Real.sqrt_ne_zero'.mpr (by norm_num)))
        have hClead : (C (Real.sqrt 2 ^ j) * X ^ j).leadingCoeff = Real.sqrt 2 ^ j :=
          leadingCoeff_C_mul_X_pow _ _
        exact Polynomial.iterate_derivative_eq_zero
          (natDegree_sub_lt_of_eq (Nat.pos_of_ne_zero hj0) hPdeg hCdeg (by rw [hPlead, hClead]))
    have hlead_deriv : Polynomial.derivative^[j] (C (Real.sqrt 2 ^ j) * X ^ j) =
        C ((j.factorial : ℝ) * Real.sqrt 2 ^ j) := by
      rw [Polynomial.iterate_derivative_C_mul, Polynomial.iterate_derivative_X_pow_eq_C_mul,
        Nat.descFactorial_self, Nat.sub_self, pow_zero, mul_one, ← map_mul, mul_comm]
    have hP_deriv : Polynomial.derivative^[j] P = C ((j.factorial : ℝ) * Real.sqrt 2 ^ j) := by
      conv_lhs => rw [hsplit]
      rw [iterate_derivative_add_poly, hlead_deriv, hrem_zero, add_zero]
    rw [hP_deriv]
    simp only [eval_C, integral_const_mul]
    have hgauss1 : ∫ x : ℝ, Real.exp (-(x ^ 2)) = Real.sqrt Real.pi := by
      simpa using integral_gaussian (1 : ℝ)
    rw [hgauss1]
    have hsqrt_pi : Real.sqrt Real.pi ≠ 0 := by positivity
    have hsqrt_2 : Real.sqrt 2 ≠ 0 := by positivity
    have hinv_sq : (Real.sqrt ((j.factorial : ℝ) * Real.sqrt Real.pi))⁻¹ *
        (Real.sqrt ((j.factorial : ℝ) * Real.sqrt Real.pi))⁻¹ =
        ((j.factorial : ℝ) * Real.sqrt Real.pi)⁻¹ := by
      rw [← mul_inv, ← sq, Real.sq_sqrt (by positivity)]
    have hpow_neg : (-Real.sqrt 2)⁻¹ ^ j * (-1 : ℝ) ^ j * Real.sqrt 2 ^ j = 1 := by
      rw [← mul_pow, ← mul_pow]
      have h1 : (-Real.sqrt 2)⁻¹ * (-1 : ℝ) * Real.sqrt 2 = 1 := by field_simp [hsqrt_2]
      rw [h1, one_pow]
    calc (Real.sqrt ((j.factorial : ℝ) * Real.sqrt Real.pi))⁻¹ *
          (Real.sqrt ((j.factorial : ℝ) * Real.sqrt Real.pi))⁻¹ * (-Real.sqrt 2)⁻¹ ^ j *
          ((-1 : ℝ) ^ j * ((j.factorial : ℝ) * Real.sqrt 2 ^ j * Real.sqrt Real.pi))
        = ((Real.sqrt ((j.factorial : ℝ) * Real.sqrt Real.pi))⁻¹ *
            (Real.sqrt ((j.factorial : ℝ) * Real.sqrt Real.pi))⁻¹) *
            ((-Real.sqrt 2)⁻¹ ^ j * (-1 : ℝ) ^ j * Real.sqrt 2 ^ j) *
            ((j.factorial : ℝ) * Real.sqrt Real.pi) := by ring
      _ = ((j.factorial : ℝ) * Real.sqrt Real.pi)⁻¹ * 1 *
            ((j.factorial : ℝ) * Real.sqrt Real.pi) := by rw [hinv_sq, hpow_neg]
      _ = 1 := by field_simp [(Nat.cast_pos.mpr (Nat.factorial_pos j)).ne', hsqrt_pi]

private lemma integrable_x_mul_hermiteFun1D (k : ℕ) :
    Integrable (fun x : ℝ => x * hermiteFun1D k x) volume := by
  let P : Polynomial ℝ :=
    X * C (Real.sqrt ((k.factorial : ℝ) * Real.sqrt Real.pi))⁻¹ *
      (hermiteReal k).comp (C (Real.sqrt 2) * X)
  have heq : (fun x : ℝ => x * hermiteFun1D k x) =
      fun x => P.eval x * Real.exp (-(1 / 2 : ℝ) * x ^ 2) := by
    ext x
    rw [hermiteFun1D_eq_eval]
    simp only [P, eval_mul, eval_X, eval_C, eval_comp]
    ring_nf
  rw [heq]
  exact integrable_poly_mul_rexp_neg_mul_sq P (by norm_num)

private lemma integrable_deriv_hermiteFun1D (k : ℕ) :
    Integrable (deriv (hermiteFun1D k)) volume := by
  have heq : deriv (hermiteFun1D k) = fun x : ℝ =>
      x * hermiteFun1D k x - Real.sqrt (2 * (k + 1 : ℝ)) * hermiteFun1D (k + 1) x := by
    ext x; linarith [hermiteFun1D_raising k x]
  rw [heq]
  exact (integrable_x_mul_hermiteFun1D k).sub ((integrable_hermiteFun1D (k + 1)).const_mul _)

lemma fourierTransformC_hermiteFun1D (k : ℕ) (y : ℝ) :
    fourierTransformC (fun x : ℝ => (hermiteFun1D k x : ℂ)) (y : ℂ) =
      (Real.sqrt (2 * Real.pi) : ℂ) * Complex.I ^ k * (hermiteFun1D k y : ℂ) := by
  induction k generalizing y with
  | zero =>
    rw [fourierTransformC_def]
    have h0 : (fun x : ℝ => Complex.exp (Complex.I * (y : ℂ) * (x : ℂ)) * (hermiteFun1D 0 x : ℂ)) =
        fun x : ℝ => ((Real.sqrt (Real.sqrt Real.pi))⁻¹ : ℂ) *
          Complex.exp (-(1 / 2 : ℂ) * (x : ℂ) ^ 2 + (Complex.I * (y : ℂ)) * (x : ℂ) + 0) := by
      ext x
      simp only [hermiteFun1D, Nat.factorial_zero, Nat.cast_one, one_mul, Polynomial.hermite_zero,
        map_one, mul_one, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_exp,
        Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_ofNat]
      rw [mul_left_comm, ← Complex.exp_add]
      congr 2; ring
    rw [h0, integral_const_mul,
      integral_cexp_quadratic (b := -(1 / 2 : ℂ)) (by norm_num) (Complex.I * (y : ℂ)) 0]
    have hpi : (Real.pi : ℂ) / -(-(1 / 2 : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) := by
      push_cast; ring
    have hsqrt2pi : ((2 * Real.pi : ℝ) : ℂ) ^ (1 / 2 : ℂ) = (Real.sqrt (2 * Real.pi) : ℂ) := by
      rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
        ← Complex.ofReal_cpow (by positivity : (0 : ℝ) ≤ 2 * Real.pi), ← Real.sqrt_eq_rpow]
    have h_exp : (0 - (Complex.I * (y : ℂ)) ^ 2 / (4 * -(1 / 2 : ℂ))) =
        -((y ^ 2 / 2 : ℝ) : ℂ) := by
      rw [mul_pow, Complex.I_sq]; push_cast; ring
    rw [hpi, hsqrt2pi, h_exp]
    simp only [hermiteFun1D, pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, one_mul,
      Polynomial.hermite_zero, map_one]
    push_cast
    ring
  | succ k ih =>
    have hraise_pt (x : ℝ) : (hermiteFun1D (k + 1) x : ℂ) =
        ((Real.sqrt (2 * (k + 1 : ℝ)))⁻¹ : ℂ) *
          ((x : ℂ) * (hermiteFun1D k x : ℂ) - ((deriv (hermiteFun1D k) x : ℝ) : ℂ)) := by
      have h1 := hermiteFun1D_raising k x
      have hne : Real.sqrt (2 * (k + 1 : ℝ)) ≠ 0 := by positivity
      have h2 : hermiteFun1D (k + 1) x = (Real.sqrt (2 * (k + 1 : ℝ)))⁻¹ *
          (x * hermiteFun1D k x - deriv (hermiteFun1D k) x) := by
        rw [h1, inv_mul_cancel_left₀ hne]
      exact_mod_cast h2
    have hx_meas : AEStronglyMeasurable (fun x : ℝ =>
        Complex.exp (Complex.I * (y : ℂ) * (x : ℂ)) * ((x : ℂ) * (hermiteFun1D k x : ℂ)))
        volume := by
      have h1 : Continuous (fun x : ℝ => Complex.exp (Complex.I * (y : ℂ) * (x : ℂ))) := by
        fun_prop
      have h2 : Continuous (fun x : ℝ => (x : ℂ) * (hermiteFun1D k x : ℂ)) :=
        (continuous_ofReal.comp continuous_id).mul
          (continuous_ofReal.comp (continuous_hermiteFun1D k))
      exact (h1.mul h2).aestronglyMeasurable
    have hx_int : Integrable (fun x : ℝ => Complex.exp (Complex.I * (y : ℂ) * (x : ℂ)) *
        ((x : ℂ) * (hermiteFun1D k x : ℂ))) volume := by
      refine ((integrable_x_mul_hermiteFun1D k).norm).mono' hx_meas (.of_forall fun x => ?_)
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real]
      have hnorm_e : ‖Complex.exp (Complex.I * (y : ℂ) * (x : ℂ))‖ = 1 := by
        rw [show Complex.I * (y : ℂ) * (x : ℂ) = ((y * x : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I]
      rw [hnorm_e, one_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
    have hd_meas : AEStronglyMeasurable (fun x : ℝ =>
        Complex.exp (Complex.I * (y : ℂ) * (x : ℂ)) *
          ((deriv (hermiteFun1D k) x : ℝ) : ℂ)) volume := by
      have h1 : Continuous (fun x : ℝ => Complex.exp (Complex.I * (y : ℂ) * (x : ℂ))) := by
        fun_prop
      have h2 : AEStronglyMeasurable (fun x : ℝ => ((deriv (hermiteFun1D k) x : ℝ) : ℂ)) volume :=
        continuous_ofReal.comp_aestronglyMeasurable
          (integrable_deriv_hermiteFun1D k).aestronglyMeasurable
      exact h1.aestronglyMeasurable.mul h2
    have hd_int : Integrable (fun x : ℝ =>
        Complex.exp (Complex.I * (y : ℂ) * (x : ℂ)) *
          ((deriv (hermiteFun1D k) x : ℝ) : ℂ)) volume := by
      refine ((integrable_deriv_hermiteFun1D k).norm).mono' hd_meas (.of_forall fun x => ?_)
      rw [norm_mul, Complex.norm_real]
      have hnorm_e : ‖Complex.exp (Complex.I * (y : ℂ) * (x : ℂ))‖ = 1 := by
        rw [show Complex.I * (y : ℂ) * (x : ℂ) = ((y * x : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I]
      rw [hnorm_e, one_mul, Real.norm_eq_abs]
    have hpull_e : (fun x : ℝ =>
        Complex.exp (Complex.I * (y : ℂ) * (x : ℂ)) *
          (((Real.sqrt (2 * (k + 1 : ℝ)))⁻¹ : ℂ) * ((x : ℂ) * (hermiteFun1D k x : ℂ))) -
        Complex.exp (Complex.I * (y : ℂ) * (x : ℂ)) *
          (((Real.sqrt (2 * (k + 1 : ℝ)))⁻¹ : ℂ) * ((deriv (hermiteFun1D k) x : ℝ) : ℂ))) =
        fun x : ℝ => ((Real.sqrt (2 * (k + 1 : ℝ)))⁻¹ : ℂ) *
          (Complex.exp (Complex.I * (y : ℂ) * (x : ℂ)) * ((x : ℂ) * (hermiteFun1D k x : ℂ)) -
           Complex.exp (Complex.I * (y : ℂ) * (x : ℂ)) *
             ((deriv (hermiteFun1D k) x : ℝ) : ℂ)) := by
      ext x; ring
    have h_int_eq :
        fourierTransformC (fun x : ℝ => (hermiteFun1D (k + 1) x : ℂ)) (y : ℂ) =
          ((Real.sqrt (2 * (k + 1 : ℝ)))⁻¹ : ℂ) *
            (∫ x : ℝ, Complex.exp (Complex.I * (y : ℂ) * (x : ℂ)) *
                ((x : ℂ) * (hermiteFun1D k x : ℂ))) -
          ((Real.sqrt (2 * (k + 1 : ℝ)))⁻¹ : ℂ) *
            (∫ x : ℝ, Complex.exp (Complex.I * (y : ℂ) * (x : ℂ)) *
                ((deriv (hermiteFun1D k) x : ℝ) : ℂ)) := by
      rw [fourierTransformC_def]
      simp_rw [hraise_pt, mul_sub]
      rw [hpull_e, integral_const_mul, integral_sub hx_int hd_int]
      ring
    rw [h_int_eq]
    have hderiv_ft : HasDerivAt
        (fun u : ℝ => fourierTransformC (fun x : ℝ => (hermiteFun1D k x : ℂ)) (u : ℂ))
        (∫ x : ℝ, Complex.I * (x : ℂ) * Complex.exp (Complex.I * (y : ℂ) * (x : ℂ)) *
          (hermiteFun1D k x : ℂ)) y := by
      let F : ℝ → ℝ → ℂ := fun u x =>
        Complex.exp (Complex.I * (u : ℂ) * (x : ℂ)) * (hermiteFun1D k x : ℂ)
      let F' : ℝ → ℝ → ℂ := fun u x =>
        Complex.I * (x : ℂ) * Complex.exp (Complex.I * (u : ℂ) * (x : ℂ)) * (hermiteFun1D k x : ℂ)
      have hF_meas : ∀ᶠ u in 𝓝 y, AEStronglyMeasurable (F u) volume :=
        .of_forall fun u => by
          dsimp only [F]
          exact ((by fun_prop : Continuous (fun x : ℝ =>
            Complex.exp (Complex.I * (u : ℂ) * (x : ℂ)))).aestronglyMeasurable).mul
            (continuous_ofReal.comp (continuous_hermiteFun1D k)).aestronglyMeasurable
      have hF_int : Integrable (F y) volume := by
        refine ((integrable_hermiteFun1D k).norm).mono' hF_meas.self_of_nhds
          (.of_forall fun x => ?_)
        dsimp only [F]
        rw [norm_mul, show Complex.I * (y : ℂ) * (x : ℂ) = ((y * x : ℝ) : ℂ) * Complex.I by
          push_cast; ring, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real]
      have hF'_meas : AEStronglyMeasurable (F' y) volume := by
        dsimp only [F']
        have hc : Continuous (fun x : ℝ =>
            Complex.I * (x : ℂ) * Complex.exp (Complex.I * (y : ℂ) * (x : ℂ))) := by fun_prop
        exact hc.aestronglyMeasurable.mul
          (continuous_ofReal.comp (continuous_hermiteFun1D k)).aestronglyMeasurable
      have hdom : ∀ᵐ x ∂volume, ∀ u ∈ Metric.ball y 1,
          ‖F' u x‖ ≤ ‖x * hermiteFun1D k x‖ := .of_forall fun x u _ => by
        dsimp only [F']
        rw [norm_mul, norm_mul, norm_mul,
          show Complex.I * (u : ℂ) * (x : ℂ) = ((u * x : ℝ) : ℂ) * Complex.I by
            push_cast; ring, Complex.norm_exp_ofReal_mul_I]
        simp only [Complex.norm_I, one_mul, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul]
        exact le_rfl
      have hdiff : ∀ᵐ x ∂volume, ∀ u ∈ Metric.ball y 1, HasDerivAt (F · x) (F' u x) u :=
        .of_forall fun x u _ => by
          have hl : HasDerivAt (fun w : ℝ => Complex.I * (w : ℂ) * (x : ℂ))
              (Complex.I * (x : ℂ)) u := by
            have hd := ((hasDerivAt_id u).ofReal_comp).const_mul Complex.I |>.mul_const (x : ℂ)
            simpa [mul_assoc] using hd
          exact (hl.cexp.mul_const (hermiteFun1D k x : ℂ)).congr_deriv (by
            dsimp only [F']; ring)
      exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds y zero_lt_one)
        hF_meas hF_int hF'_meas hdom (integrable_x_mul_hermiteFun1D k).norm hdiff).2
    have hderiv_rhs : HasDerivAt
        (fun u : ℝ => (Real.sqrt (2 * Real.pi) : ℂ) * Complex.I ^ k * (hermiteFun1D k u : ℂ))
        ((Real.sqrt (2 * Real.pi) : ℂ) * Complex.I ^ k *
          ((deriv (hermiteFun1D k) y : ℝ) : ℂ)) y := by
      have hdiff_R : DifferentiableAt ℝ (hermiteFun1D k) y := by
        have heq : hermiteFun1D k = fun t =>
            (Real.sqrt ((k.factorial : ℝ) * Real.sqrt Real.pi))⁻¹ *
              (hermiteReal k).eval (Real.sqrt 2 * t) * Real.exp (-(t ^ 2 / 2)) :=
          funext (hermiteFun1D_eq_eval k)
        rw [heq]
        exact (((((differentiable_poly_eval _).comp
          (differentiable_const _ |>.mul differentiable_id)).const_mul _).mul
            (by fun_prop : Differentiable ℝ fun t : ℝ => Real.exp (-(t ^ 2 / 2)))) y)
      exact (hdiff_R.hasDerivAt.ofReal_comp).const_mul _
    have heq_fun : (fun u : ℝ => fourierTransformC (fun x : ℝ => (hermiteFun1D k x : ℂ)) (u : ℂ)) =
        fun u : ℝ => (Real.sqrt (2 * Real.pi) : ℂ) * Complex.I ^ k * (hermiteFun1D k u : ℂ) :=
      funext ih
    rw [heq_fun] at hderiv_ft
    have hder_eq := hderiv_ft.unique hderiv_rhs
    have hx_val : ∫ x : ℝ, Complex.exp (Complex.I * (y : ℂ) * (x : ℂ)) *
        ((x : ℂ) * (hermiteFun1D k x : ℂ)) =
        -Complex.I * ((Real.sqrt (2 * Real.pi) : ℂ) * Complex.I ^ k *
          ((deriv (hermiteFun1D k) y : ℝ) : ℂ)) := by
      have h1 : ∫ x : ℝ, Complex.exp (Complex.I * (y : ℂ) * (x : ℂ)) *
          ((x : ℂ) * (hermiteFun1D k x : ℂ)) =
          -Complex.I * ∫ x : ℝ, Complex.I * (x : ℂ) *
            Complex.exp (Complex.I * (y : ℂ) * (x : ℂ)) * (hermiteFun1D k x : ℂ) := by
        rw [← integral_const_mul]
        refine integral_congr_ae (.of_forall fun x => ?_)
        dsimp only
        calc Complex.exp (Complex.I * (y : ℂ) * (x : ℂ)) * ((x : ℂ) * (hermiteFun1D k x : ℂ))
            = (-(Complex.I * Complex.I)) * (Complex.exp (Complex.I * (y : ℂ) * (x : ℂ)) *
                ((x : ℂ) * (hermiteFun1D k x : ℂ))) := by rw [Complex.I_mul_I]; ring
          _ = _ := by ring
      rw [h1, hder_eq]
    have hibp_d : ∫ x : ℝ, Complex.exp (Complex.I * (y : ℂ) * (x : ℂ)) *
        ((deriv (hermiteFun1D k) x : ℝ) : ℂ) =
        -(Complex.I * (y : ℂ) * ((Real.sqrt (2 * Real.pi) : ℂ) * Complex.I ^ k *
          (hermiteFun1D k y : ℂ))) := by
      have hdiff_u (x : ℝ) : HasDerivAt (fun t : ℝ => Complex.exp (Complex.I * (y : ℂ) * (t : ℂ)))
          (Complex.I * (y : ℂ) * Complex.exp (Complex.I * (y : ℂ) * (x : ℂ))) x := by
        have hl : HasDerivAt (fun t : ℝ => Complex.I * (y : ℂ) * (t : ℂ))
            (Complex.I * (y : ℂ)) x := by
          simpa using ((hasDerivAt_id x).ofReal_comp).const_mul (Complex.I * (y : ℂ))
        exact hl.cexp.congr_deriv (mul_comm _ _)
      have hdiff_v (x : ℝ) : HasDerivAt (fun t : ℝ => (hermiteFun1D k t : ℂ))
          ((deriv (hermiteFun1D k) x : ℝ) : ℂ) x := by
        have hdiff_R : DifferentiableAt ℝ (hermiteFun1D k) x := by
          have heq : hermiteFun1D k = fun t =>
              (Real.sqrt ((k.factorial : ℝ) * Real.sqrt Real.pi))⁻¹ *
                (hermiteReal k).eval (Real.sqrt 2 * t) * Real.exp (-(t ^ 2 / 2)) :=
            funext (hermiteFun1D_eq_eval k)
          rw [heq]
          exact (((((differentiable_poly_eval _).comp
            (differentiable_const _ |>.mul differentiable_id)).const_mul _).mul
              (by fun_prop : Differentiable ℝ fun t : ℝ => Real.exp (-(t ^ 2 / 2)))) x)
        exact hdiff_R.hasDerivAt.ofReal_comp
      have huv_int : Integrable (fun x : ℝ =>
          Complex.exp (Complex.I * (y : ℂ) * (x : ℂ)) * (hermiteFun1D k x : ℂ)) volume := by
        have huv_meas : AEStronglyMeasurable (fun x : ℝ =>
            Complex.exp (Complex.I * (y : ℂ) * (x : ℂ)) * (hermiteFun1D k x : ℂ)) volume :=
          ((by fun_prop : Continuous fun x : ℝ =>
            Complex.exp (Complex.I * (y : ℂ) * (x : ℂ))).mul
              (continuous_ofReal.comp (continuous_hermiteFun1D k))).aestronglyMeasurable
        refine ((integrable_hermiteFun1D k).norm).mono' huv_meas (.of_forall fun x => ?_)
        rw [norm_mul, show Complex.I * (y : ℂ) * (x : ℂ) = ((y * x : ℝ) : ℂ) * Complex.I by
          push_cast; ring, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real]
      have hu'v_int : Integrable (fun x : ℝ =>
          (Complex.I * (y : ℂ) * Complex.exp (Complex.I * (y : ℂ) * (x : ℂ))) *
            (hermiteFun1D k x : ℂ)) volume := by
        simpa only [mul_assoc] using huv_int.const_mul (Complex.I * (y : ℂ))
      have hibp_raw := integral_mul_deriv_eq_deriv_mul_of_integrable
        (fun x _ => hdiff_u x) (fun x _ => hdiff_v x) hd_int hu'v_int huv_int
      rw [hibp_raw]
      have hpull : (∫ x : ℝ, Complex.I * (y : ℂ) *
          Complex.exp (Complex.I * (y : ℂ) * (x : ℂ)) * (hermiteFun1D k x : ℂ)) =
          Complex.I * (y : ℂ) * ∫ x : ℝ, Complex.exp (Complex.I * (y : ℂ) * (x : ℂ)) *
            (hermiteFun1D k x : ℂ) := by
        rw [← integral_const_mul]
        refine integral_congr_ae (.of_forall fun x => by ring)
      rw [hpull, ← fourierTransformC_def, ih y]
    rw [hx_val, hibp_d]
    have hraise_y := hermiteFun1D_raising k y
    have hne : Real.sqrt (2 * (k + 1 : ℝ)) ≠ 0 := by positivity
    have hraise_c : (y : ℂ) * (hermiteFun1D k y : ℂ) - ((deriv (hermiteFun1D k) y : ℝ) : ℂ) =
        (Real.sqrt (2 * (k + 1 : ℝ)) : ℂ) * (hermiteFun1D (k + 1) y : ℂ) := by
      exact_mod_cast hraise_y
    rw [← mul_sub]
    calc ((Real.sqrt (2 * (k + 1 : ℝ)))⁻¹ : ℂ) *
          (-Complex.I * ((Real.sqrt (2 * Real.pi) : ℂ) * Complex.I ^ k *
            ((deriv (hermiteFun1D k) y : ℝ) : ℂ)) -
            -(Complex.I * (y : ℂ) * ((Real.sqrt (2 * Real.pi) : ℂ) * Complex.I ^ k *
              (hermiteFun1D k y : ℂ))))
        = ((Real.sqrt (2 * (k + 1 : ℝ)))⁻¹ : ℂ) *
            ((Real.sqrt (2 * Real.pi) : ℂ) * Complex.I ^ (k + 1) *
              ((y : ℂ) * (hermiteFun1D k y : ℂ) - ((deriv (hermiteFun1D k) y : ℝ) : ℂ))) := by
          rw [pow_succ]; ring
      _ = ((Real.sqrt (2 * (k + 1 : ℝ)))⁻¹ : ℂ) *
            ((Real.sqrt (2 * Real.pi) : ℂ) * Complex.I ^ (k + 1) *
              ((Real.sqrt (2 * (k + 1 : ℝ)) : ℂ) * (hermiteFun1D (k + 1) y : ℂ))) := by
          rw [hraise_c]
      _ = (Real.sqrt (2 * Real.pi) : ℂ) * Complex.I ^ (k + 1) * (hermiteFun1D (k + 1) y : ℂ) := by
          have hneC : (Real.sqrt (2 * (k + 1 : ℝ)) : ℂ) ≠ 0 := by exact_mod_cast hne
          field_simp [hneC]

/-! ### 2. Completeness of One-Dimensional Hermite Functions in $L^2(\mathbb{R})$ -/

private lemma integrable_xpow_mul_rexp_neg_half_mul {f : ℝ → ℂ} (hf : MemLp f 2 volume)
    (R : ℝ) (k : ℕ) :
    Integrable (fun x : ℝ => |x| ^ k * Real.exp (-(x ^ 2 / 2) + R * |x|) * ‖f x‖) volume := by
  let w : ℝ → ℝ := fun x => |x| ^ k * Real.exp (-(x ^ 2 / 2) + R * |x|)
  have hw_mem : MemLp w 2 volume := by
    refine (memLp_two_iff_integrable_sq_norm (by fun_prop)).mpr ?_
    have heq : (fun x : ℝ => ‖w x‖ ^ 2) =
        fun x : ℝ => |x| ^ (2 * k) * Real.exp (-1 * x ^ 2 + (2 * R) * |x|) := by
      ext x
      dsimp only [w]
      rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (abs_nonneg _) _) (Real.exp_pos _).le),
        mul_pow, ← pow_mul, mul_comm k 2, ← Real.exp_nat_mul]
      congr 2; ring
    rw [heq]
    exact integrable_abs_pow_mul_rexp_neg_mul_sq_add_mul_abs zero_lt_one (2 * R) (2 * k)
  exact (hw_mem.integrable_mul hf.norm).congr (.of_forall fun x => rfl)

lemma hermiteFun1D_complete {f : ℝ → ℂ} (hf : MemLp f 2 volume)
    (hortho : ∀ k : ℕ, ∫ x : ℝ, f x * (hermiteFun1D k x : ℂ) = 0) :
    f =ᵐ[volume] 0 := by
  have hpoly_ortho : ∀ P : Polynomial ℝ,
      ∫ x : ℝ, f x * (P.eval (Real.sqrt 2 * x) * Real.exp (-(x ^ 2 / 2)) : ℝ) = 0 := by
    intro P
    induction hn : P.natDegree using Nat.strong_induction_on generalizing P with
    | ind d ih =>
      by_cases hP0 : P = 0
      · subst hP0; simp
      · let c : ℝ := P.leadingCoeff
        let Q : Polynomial ℝ := P - C c * hermiteReal d
        have hc_ne : c ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP0
        have hCH_deg : (C c * hermiteReal d).natDegree = d := by
          rw [natDegree_C_mul hc_ne, hermiteReal_natDegree]
        have hCH_lead : (C c * hermiteReal d).leadingCoeff = c := by
          rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, hermiteReal_leadingCoeff,
            mul_one]
        have hQ_int : ∫ x : ℝ, f x *
            (Q.eval (Real.sqrt 2 * x) * Real.exp (-(x ^ 2 / 2)) : ℝ) = 0 := by
          by_cases hQ0 : Q = 0
          · rw [hQ0]; simp
          · have hd_pos : 0 < d := by
              by_contra hd0
              have hd_eq : d = 0 := Nat.eq_zero_of_le_zero (not_lt.mp hd0)
              subst hd_eq
              have hP0_eq : P = C (P.coeff 0) := eq_C_of_natDegree_eq_zero hn
              have hc_eq : c = P.coeff 0 := by
                dsimp only [c]
                conv_lhs => rw [hP0_eq]
                rw [Polynomial.leadingCoeff_C]
              have hPconst : P = C c := by rw [hc_eq]; exact hP0_eq
              have hH0 : hermiteReal 0 = 1 := by
                simp [hermiteReal, Polynomial.hermite_zero]
              have hQ_zero : Q = 0 := by
                dsimp only [Q]; rw [hH0, mul_one, ← hPconst, sub_self]
              exact hQ0 hQ_zero
            have hQ_lt : Q.natDegree < d :=
              natDegree_sub_lt_of_eq hd_pos hn hCH_deg hCH_lead.symm
            exact ih Q.natDegree hQ_lt Q rfl
        have hH_int : ∫ x : ℝ, f x *
            ((hermiteReal d).eval (Real.sqrt 2 * x) * Real.exp (-(x ^ 2 / 2)) : ℝ) = 0 := by
          let sc : ℝ := Real.sqrt ((d.factorial : ℝ) * Real.sqrt Real.pi)
          have heq : (fun x : ℝ => f x * ((hermiteReal d).eval (Real.sqrt 2 * x) *
              Real.exp (-(x ^ 2 / 2)) : ℝ)) =
              fun x : ℝ => (sc : ℂ) * (f x * (hermiteFun1D d x : ℂ)) := by
            ext x
            rw [hermiteFun1D_eq_eval]
            dsimp only [sc]
            have hne : (Real.sqrt ((d.factorial : ℝ) * Real.sqrt Real.pi) : ℂ) ≠ 0 := by
              exact_mod_cast (by positivity : Real.sqrt ((d.factorial : ℝ) * Real.sqrt Real.pi) ≠ 0)
            push_cast
            field_simp [hne]
          rw [heq, integral_const_mul, hortho d, mul_zero]
        have hP_eq : P = C c * hermiteReal d + Q := by dsimp only [Q]; ring
        have hsum : (fun x : ℝ => f x * (P.eval (Real.sqrt 2 * x) * Real.exp (-(x ^ 2 / 2)) : ℝ)) =
            fun x : ℝ => (c : ℂ) * (f x * ((hermiteReal d).eval (Real.sqrt 2 * x) *
              Real.exp (-(x ^ 2 / 2)) : ℝ)) +
              f x * (Q.eval (Real.sqrt 2 * x) * Real.exp (-(x ^ 2 / 2)) : ℝ) := by
          ext x
          conv_lhs => rw [hP_eq]
          simp only [eval_add, eval_mul, eval_C]
          push_cast
          ring
        have hint_poly (R : Polynomial ℝ) : Integrable (fun x : ℝ => f x *
            (R.eval (Real.sqrt 2 * x) * Real.exp (-(x ^ 2 / 2)) : ℝ)) volume := by
          have hRm : MemLp (fun x : ℝ =>
              ((R.eval (Real.sqrt 2 * x) * Real.exp (-(x ^ 2 / 2)) : ℝ) : ℂ)) 2 volume := by
            have hcontR : Continuous (fun x : ℝ =>
                R.eval (Real.sqrt 2 * x) * Real.exp (-(x ^ 2 / 2))) :=
              ((continuous_poly_eval R).comp (continuous_const.mul continuous_id)).mul (by fun_prop)
            have hcont : Continuous (fun x : ℝ =>
                ((R.eval (Real.sqrt 2 * x) * Real.exp (-(x ^ 2 / 2)) : ℝ) : ℂ)) :=
              continuous_ofReal.comp hcontR
            refine (memLp_two_iff_integrable_sq_norm hcont.aestronglyMeasurable).mpr ?_
            let S : Polynomial ℝ := (R.comp (C (Real.sqrt 2) * X)) ^ 2
            have heq : (fun x : ℝ =>
                ‖((R.eval (Real.sqrt 2 * x) * Real.exp (-(x ^ 2 / 2)) : ℝ) : ℂ)‖ ^ 2) =
                fun x : ℝ => S.eval x * Real.exp (-1 * x ^ 2) := by
              ext x
              rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
              simp only [S, eval_pow, eval_comp, eval_mul, eval_C, eval_X]
              rw [mul_pow, ← Real.exp_nat_mul]
              congr 1; ring
            rw [heq]
            exact integrable_poly_mul_rexp_neg_mul_sq S zero_lt_one
          exact hf.integrable_mul hRm
        rw [hsum, integral_add ((hint_poly _).const_mul _) (hint_poly Q),
          integral_const_mul, hH_int, hQ_int, mul_zero, add_zero]
  have hpow_ortho : ∀ k : ℕ,
      ∫ x : ℝ, (x : ℂ) ^ k * Complex.exp (-((x ^ 2 / 2 : ℝ) : ℂ)) * f x = 0 := by
    intro k
    let P : Polynomial ℝ := (C ((Real.sqrt 2)⁻¹) * X) ^ k
    have hP := hpoly_ortho P
    have heq : (fun x : ℝ => (x : ℂ) ^ k * Complex.exp (-((x ^ 2 / 2 : ℝ) : ℂ)) * f x) =
        fun x : ℝ => f x * (P.eval (Real.sqrt 2 * x) * Real.exp (-(x ^ 2 / 2)) : ℝ) := by
      ext x
      simp only [P, eval_pow, eval_mul, eval_C, eval_X]
      rw [← mul_assoc, inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr (by norm_num)), one_mul]
      push_cast
      ring
    rw [heq, hP]
  let g : ℝ → ℂ := fun x => Complex.exp (-((x ^ 2 / 2 : ℝ) : ℂ)) * f x
  have hg_int : Integrable g volume := by
    refine (integrable_xpow_mul_rexp_neg_half_mul hf 0 0).mono' ?_ (.of_forall fun x => ?_)
    · exact ((by fun_prop : Continuous (fun x : ℝ =>
        Complex.exp (-((x ^ 2 / 2 : ℝ) : ℂ)))).aestronglyMeasurable).mul hf.aestronglyMeasurable
    · dsimp only [g]
      rw [norm_mul, ← Complex.ofReal_neg, Complex.norm_exp_ofReal, pow_zero, one_mul, zero_mul,
        add_zero]
  have hg_l2 : MemLp g 2 volume := by
    refine (memLp_two_iff_integrable_sq_norm hg_int.aestronglyMeasurable).mpr ?_
    refine (memLp_two_integrable_sq_norm hf).mono' (hg_int.aestronglyMeasurable.norm.pow 2)
      (.of_forall fun x => ?_)
    dsimp only [g]
    simp only [Real.norm_of_nonneg (sq_nonneg _), norm_mul, mul_pow]
    have hcexp_norm : ‖Complex.exp (-((x ^ 2 / 2 : ℝ) : ℂ))‖ ^ 2 ≤ 1 := by
      rw [← Complex.ofReal_neg, Complex.norm_exp_ofReal, ← Real.exp_nat_mul]
      exact Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg x])
    exact mul_le_of_le_one_left (sq_nonneg _) hcexp_norm
  let F : ℂ → ℂ := fun z => ∫ x : ℝ, Complex.exp (Complex.I * z * (x : ℂ)) * g x
  have hF_deriv (k : ℕ) (z₀ : ℂ) : HasDerivAt
      (fun z : ℂ => ∫ x : ℝ, (Complex.I * (x : ℂ)) ^ k *
        Complex.exp (Complex.I * z * (x : ℂ)) * g x)
      (∫ x : ℝ, (Complex.I * (x : ℂ)) ^ (k + 1) *
        Complex.exp (Complex.I * z₀ * (x : ℂ)) * g x) z₀ := by
    let H : ℂ → ℝ → ℂ := fun z x =>
      (Complex.I * (x : ℂ)) ^ k * Complex.exp (Complex.I * z * (x : ℂ)) * g x
    let H' : ℂ → ℝ → ℂ := fun z x =>
      (Complex.I * (x : ℂ)) ^ (k + 1) * Complex.exp (Complex.I * z * (x : ℂ)) * g x
    let R : ℝ := ‖z₀‖ + 1
    let bound : ℝ → ℝ := fun x => |x| ^ (k + 1) * Real.exp (-(x ^ 2 / 2) + R * |x|) * ‖f x‖
    have hH_meas : ∀ᶠ z in 𝓝 z₀, AEStronglyMeasurable (H z) volume := .of_forall fun z => by
      dsimp only [H]
      have hc : Continuous (fun x : ℝ =>
          (Complex.I * (x : ℂ)) ^ k * Complex.exp (Complex.I * z * (x : ℂ))) := by fun_prop
      exact hc.aestronglyMeasurable.mul hg_int.aestronglyMeasurable
    have hH_int (m : ℕ) (z : ℂ) : Integrable (fun x : ℝ =>
        (Complex.I * (x : ℂ)) ^ m * Complex.exp (Complex.I * z * (x : ℂ)) * g x) volume := by
      refine (integrable_xpow_mul_rexp_neg_half_mul hf ‖z‖ m).mono' ?_ (.of_forall fun x => ?_)
      · have hc : Continuous (fun x : ℝ =>
            (Complex.I * (x : ℂ)) ^ m * Complex.exp (Complex.I * z * (x : ℂ))) := by fun_prop
        exact hc.aestronglyMeasurable.mul hg_int.aestronglyMeasurable
      · dsimp only [g]
        rw [norm_mul, norm_mul, norm_pow, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
          Real.norm_eq_abs, Complex.norm_exp, show (Complex.I * z * (x : ℂ)).re = -z.im * x by
            simp [Complex.mul_re], norm_mul, ← Complex.ofReal_neg, Complex.norm_exp_ofReal]
        have h1 : -z.im * x ≤ ‖z‖ * |x| :=
          (le_abs_self _).trans (by
            rw [abs_mul, abs_neg]
            exact mul_le_mul_of_nonneg_right (Complex.abs_im_le_norm z) (abs_nonneg _))
        calc |x| ^ m * Real.exp (-z.im * x) * (Real.exp (-(x ^ 2 / 2)) * ‖f x‖)
            = |x| ^ m * (Real.exp (-(x ^ 2 / 2)) * Real.exp (-z.im * x)) * ‖f x‖ := by ring
          _ ≤ |x| ^ m * (Real.exp (-(x ^ 2 / 2)) * Real.exp (‖z‖ * |x|)) * ‖f x‖ := by
              gcongr
          _ = |x| ^ m * Real.exp (-(x ^ 2 / 2) + ‖z‖ * |x|) * ‖f x‖ := by
              rw [← Real.exp_add]
    have hH'_meas : AEStronglyMeasurable (H' z₀) volume := (hH_int (k + 1) z₀).aestronglyMeasurable
    have hdom : ∀ᵐ x ∂volume, ∀ z ∈ Metric.ball z₀ 1, ‖H' z x‖ ≤ bound x :=
      .of_forall fun x z hz => by
        have hz_norm : ‖z‖ ≤ R := by
          have hdist : ‖z - z₀‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hz
          have htri : ‖z‖ ≤ ‖z - z₀‖ + ‖z₀‖ := by
            calc ‖z‖ = ‖(z - z₀) + z₀‖ := by simp
              _ ≤ ‖z - z₀‖ + ‖z₀‖ := norm_add_le _ _
          dsimp only [R]; linarith
        dsimp only [H', bound, g]
        rw [norm_mul, norm_mul, norm_pow, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
          Real.norm_eq_abs, Complex.norm_exp, show (Complex.I * z * (x : ℂ)).re = -z.im * x by
            simp [Complex.mul_re], norm_mul, ← Complex.ofReal_neg, Complex.norm_exp_ofReal]
        have h1 : -z.im * x ≤ R * |x| :=
          (le_abs_self _).trans (by
            rw [abs_mul, abs_neg]
            exact mul_le_mul_of_nonneg_right
              ((Complex.abs_im_le_norm z).trans hz_norm) (abs_nonneg _))
        calc |x| ^ (k + 1) * Real.exp (-z.im * x) * (Real.exp (-(x ^ 2 / 2)) * ‖f x‖)
            = |x| ^ (k + 1) * (Real.exp (-(x ^ 2 / 2)) * Real.exp (-z.im * x)) * ‖f x‖ := by
              ring
          _ ≤ |x| ^ (k + 1) * (Real.exp (-(x ^ 2 / 2)) * Real.exp (R * |x|)) * ‖f x‖ := by
              gcongr
          _ = |x| ^ (k + 1) * Real.exp (-(x ^ 2 / 2) + R * |x|) * ‖f x‖ := by
              rw [← Real.exp_add]
    have hdiff : ∀ᵐ x ∂volume, ∀ z ∈ Metric.ball z₀ 1, HasDerivAt (H · x) (H' z x) z :=
      .of_forall fun x z _ => by
        have hl : HasDerivAt (fun w : ℂ => Complex.I * w * (x : ℂ)) (Complex.I * (x : ℂ)) z := by
          simpa [mul_assoc] using
            (((hasDerivAt_id z).const_mul Complex.I).mul_const (x : ℂ))
        exact ((hl.cexp.const_mul ((Complex.I * (x : ℂ)) ^ k)).mul_const (g x)).congr_deriv (by
          dsimp only [H']; rw [pow_succ]; ring)
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds z₀ zero_lt_one)
      hH_meas (hH_int k z₀) hH'_meas hdom (integrable_xpow_mul_rexp_neg_half_mul hf R (k + 1))
      hdiff).2
  have hF_diff : Differentiable ℂ F := fun z => by
    simpa [pow_zero, one_mul] using (hF_deriv 0 z).differentiableAt
  have hiter : ∀ k : ℕ, ∀ z : ℂ, iteratedDeriv k F z =
      ∫ x : ℝ, (Complex.I * (x : ℂ)) ^ k * Complex.exp (Complex.I * z * (x : ℂ)) * g x := by
    intro k
    induction k with
    | zero => intro z; simp [F]
    | succ k ih =>
      intro z
      rw [iteratedDeriv_succ, funext ih, (hF_deriv k z).deriv]
  have hiter0 : ∀ k : ℕ, iteratedDeriv k F 0 = 0 := by
    intro k
    rw [hiter k 0]
    have heq : (fun x : ℝ => (Complex.I * (x : ℂ)) ^ k *
        Complex.exp (Complex.I * 0 * (x : ℂ)) * g x) = fun x : ℝ =>
        Complex.I ^ k * ((x : ℂ) ^ k * Complex.exp (-((x ^ 2 / 2 : ℝ) : ℂ)) * f x) := by
      ext x
      dsimp only [g]
      rw [mul_zero, zero_mul, Complex.exp_zero, mul_one, mul_pow]
      ring
    rw [heq, integral_const_mul, hpow_ortho k, mul_zero]
  have hF_ana : ∀ z : ℂ, AnalyticAt ℂ F z := fun z => hF_diff.analyticAt z
  have hord : analyticOrderAt F 0 = ⊤ := by
    by_contra hne
    rcases ENat.ne_top_iff_exists.mp hne with ⟨n, hn⟩
    have hle : ((n + 1 : ℕ) : ℕ∞) ≤ analyticOrderAt F 0 :=
      (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (hF_ana 0)).mpr (fun i _ => hiter0 i)
    rw [← hn] at hle
    exact absurd (Nat.cast_le.mp hle) (by omega)
  have hF_zero : ∀ z : ℂ, F z = 0 := fun z =>
    congrFun ((AnalyticOnNhd.analyticOrderAt_eq_top_iff_eq_zero 0 hF_ana).mp hord) z
  have hg_fourier (ξ : ℝ) : 𝓕 g ξ = 0 := by
    have h1 := hF_zero ((-2 * Real.pi * ξ : ℝ) : ℂ)
    dsimp only [F] at h1
    rw [Real.fourier_eq']
    refine Eq.trans (integral_congr_ae (.of_forall fun x => ?_)) h1
    dsimp only
    rw [smul_eq_mul, RCLike.inner_apply, conj_trivial]
    congr 2; push_cast; ring
  have hg_zero : g =ᵐ[volume] 0 :=
    ae_eq_zero_of_integrable_of_memLp_of_fourier_eq_zero hg_int hg_l2 hg_fourier
  filter_upwards [hg_zero] with x hx
  have hne : Complex.exp (-((x ^ 2 / 2 : ℝ) : ℂ)) ≠ 0 := Complex.exp_ne_zero _
  simpa [g, hne] using hx

/-! ### 3. Multi-Dimensional Hermite Functions and `HilbertBasis` -/

private lemma continuous_fintype_prod {α X : Type*} [Fintype α] [TopologicalSpace X]
    {f : α → X → ℝ} (hf : ∀ i, Continuous (f i)) :
    Continuous (fun x => ∏ i : α, f i x) := by
  classical
  have h (s : Finset α) : Continuous (fun x => ∏ i ∈ s, f i x) := by
    induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | @insert i s hi hs =>
      have hmul : (fun x => ∏ j ∈ insert i s, f j x) = fun x => f i x * ∏ j ∈ s, f j x :=
        funext fun x => Finset.prod_insert hi
      rw [hmul]
      exact (hf i).mul hs
  exact h Finset.univ

lemma continuous_hermiteFun (n : ℕ) (α : Fin n → ℕ) : Continuous (hermiteFun n α) := by
  have heq : hermiteFun n α = fun x => ∏ j : Fin n, hermiteFun1D (α j) (x j) :=
    funext (hermiteFun_def n α)
  rw [heq]
  exact continuous_fintype_prod fun j => (continuous_hermiteFun1D (α j)).comp (continuous_apply j)

lemma continuous_hermiteFunScaled (n : ℕ) (lam : ℝ) (α : Fin n → ℕ) :
    Continuous (hermiteFunScaled n lam α) := by
  have heq : hermiteFunScaled n lam α = fun x =>
      (Real.sqrt (Real.sqrt |lam|)) ^ n * hermiteFun n α (fun j => Real.sqrt |lam| * x j) :=
    funext (hermiteFunScaled_def n lam α)
  rw [heq]
  refine continuous_const.mul ((continuous_hermiteFun n α).comp (continuous_pi fun j => ?_))
  exact continuous_const.mul (continuous_apply j)

lemma hermiteFun_memLp (n : ℕ) (α : Fin n → ℕ) :
    MemLp (fun x : Fin n → ℝ => (hermiteFun n α x : ℂ)) 2 volume := by
  refine (memLp_two_iff_integrable_sq_norm (continuous_ofReal.comp
    (continuous_hermiteFun n α)).aestronglyMeasurable).mpr ?_
  have hprod : Integrable (fun x : Fin n → ℝ => ∏ j : Fin n, hermiteFun1D (α j) (x j) ^ 2)
      volume :=
    Integrable.fintype_prod (f := fun j (s : ℝ) => hermiteFun1D (α j) s ^ 2) fun j => by
      have h1 := memLp_two_integrable_sq_norm (hermiteFun1D_memLp (α j))
      refine h1.congr (.of_forall fun s => ?_)
      simp [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  refine hprod.congr (.of_forall fun x => ?_)
  dsimp only [Function.comp_def]
  rw [hermiteFun_def, Complex.norm_real, Real.norm_eq_abs, sq_abs, Finset.prod_pow]

lemma hermiteFunScaled_memLp {n : ℕ} {lam : ℝ} (hlam : lam ≠ 0) (α : Fin n → ℕ) :
    MemLp (fun x : Fin n → ℝ => (hermiteFunScaled n lam α x : ℂ)) 2 volume := by
  refine (memLp_two_iff_integrable_sq_norm (continuous_ofReal.comp
    (continuous_hermiteFunScaled n lam α)).aestronglyMeasurable).mpr ?_
  have hs : Real.sqrt |lam| ≠ 0 := Real.sqrt_ne_zero'.mpr (abs_pos.mpr hlam)
  have hint_prod : Integrable (fun x : Fin n → ℝ =>
      ∏ j : Fin n, (Real.sqrt |lam| * hermiteFun1D (α j) (Real.sqrt |lam| * x j) ^ 2)) volume :=
    Integrable.fintype_prod (f := fun j (s : ℝ) =>
      Real.sqrt |lam| * hermiteFun1D (α j) (Real.sqrt |lam| * s) ^ 2) fun j => by
      have h1 : Integrable (fun s : ℝ => hermiteFun1D (α j) (Real.sqrt |lam| * s) ^ 2) volume := by
        have hbase : Integrable (fun s : ℝ => hermiteFun1D (α j) s ^ 2) volume := by
          refine (memLp_two_integrable_sq_norm (hermiteFun1D_memLp (α j))).congr
            (.of_forall fun s => ?_)
          simp [Complex.norm_real, Real.norm_eq_abs, sq_abs]
        exact (integrable_comp_mul_left_iff (fun s => hermiteFun1D (α j) s ^ 2) hs).mpr hbase
      exact h1.const_mul (Real.sqrt |lam|)
  refine hint_prod.congr (.of_forall fun x => ?_)
  dsimp only [Function.comp_def]
  rw [hermiteFunScaled_def, hermiteFun_def, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow,
    ← pow_mul, mul_comm n 2, pow_mul, Real.sq_sqrt (Real.sqrt_nonneg |lam|),
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Finset.prod_pow]

lemma hermiteFunLp_coeFn {n : ℕ} {lam : ℝ} (hlam : lam ≠ 0) (α : Fin n → ℕ) :
    (hermiteFunLp n lam α : (Fin n → ℝ) → ℂ) =ᵐ[volume]
      fun x => (hermiteFunScaled n lam α x : ℂ) := by
  rw [hermiteFunLp_eq_toLp (hermiteFunScaled_memLp hlam α)]
  exact MemLp.coeFn_toLp _

lemma hermiteFunScaled_one (n : ℕ) (α : Fin n → ℕ) :
    hermiteFunScaled n 1 α = hermiteFun n α := by
  ext x
  simp [hermiteFunScaled_def]

lemma integral_hermiteFun_mul (n : ℕ) (α β : Fin n → ℕ) :
    ∫ x : Fin n → ℝ, hermiteFun n α x * hermiteFun n β x = if α = β then 1 else 0 := by
  have heq : (fun x : Fin n → ℝ => hermiteFun n α x * hermiteFun n β x) =
      fun x : Fin n → ℝ => ∏ j : Fin n, (hermiteFun1D (α j) (x j) * hermiteFun1D (β j) (x j)) := by
    ext x
    rw [hermiteFun_def, hermiteFun_def, Finset.prod_mul_distrib]
  rw [heq, integral_fintype_prod_volume_eq_prod
    (fun j x => hermiteFun1D (α j) x * hermiteFun1D (β j) x)]
  simp_rw [integral_hermiteFun1D_mul]
  by_cases h : α = β
  · subst h; simp
  · rw [ite_eq_right_iff.mpr (fun he => absurd he h)]
    obtain ⟨j, hj⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ j) (ite_eq_right_iff.mpr (fun he => absurd he hj))

lemma integral_hermiteFunScaled_mul {n : ℕ} {lam : ℝ} (hlam : lam ≠ 0) (α β : Fin n → ℕ) :
    ∫ x : Fin n → ℝ, hermiteFunScaled n lam α x * hermiteFunScaled n lam β x =
      if α = β then 1 else 0 := by
  have hs : Real.sqrt |lam| ≠ 0 := Real.sqrt_ne_zero'.mpr (abs_pos.mpr hlam)
  have hprod : (fun x : Fin n → ℝ =>
      hermiteFunScaled n lam α x * hermiteFunScaled n lam β x) =
      fun x : Fin n → ℝ => ∏ j : Fin n,
        (Real.sqrt |lam| * (hermiteFun1D (α j) (Real.sqrt |lam| * x j) *
          hermiteFun1D (β j) (Real.sqrt |lam| * x j))) := by
    ext x
    rw [hermiteFunScaled_def, hermiteFunScaled_def, hermiteFun_def, hermiteFun_def]
    calc (Real.sqrt (Real.sqrt |lam|) ^ n *
            ∏ j : Fin n, hermiteFun1D (α j) (Real.sqrt |lam| * x j)) *
          (Real.sqrt (Real.sqrt |lam|) ^ n *
            ∏ j : Fin n, hermiteFun1D (β j) (Real.sqrt |lam| * x j))
        = (Real.sqrt (Real.sqrt |lam|) ^ 2) ^ n *
            ((∏ j : Fin n, hermiteFun1D (α j) (Real.sqrt |lam| * x j)) *
              (∏ j : Fin n, hermiteFun1D (β j) (Real.sqrt |lam| * x j))) := by
          rw [← pow_mul, mul_comm 2 n, pow_mul]; ring
      _ = ∏ j : Fin n,
            (Real.sqrt |lam| * (hermiteFun1D (α j) (Real.sqrt |lam| * x j) *
              hermiteFun1D (β j) (Real.sqrt |lam| * x j))) := by
          symm
          rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const,
            Finset.card_univ, Fintype.card_fin, Real.sq_sqrt (Real.sqrt_nonneg |lam|)]
  rw [hprod, integral_fintype_prod_volume_eq_prod (fun j x =>
    Real.sqrt |lam| * (hermiteFun1D (α j) (Real.sqrt |lam| * x) *
      hermiteFun1D (β j) (Real.sqrt |lam| * x)))]
  have hfactor (j : Fin n) :
      (∫ x : ℝ, Real.sqrt |lam| *
        (hermiteFun1D (α j) (Real.sqrt |lam| * x) * hermiteFun1D (β j) (Real.sqrt |lam| * x))) =
        if α j = β j then 1 else 0 := by
    rw [integral_const_mul,
      Measure.integral_comp_mul_left (fun t => hermiteFun1D (α j) t * hermiteFun1D (β j) t)
        (Real.sqrt |lam|)]
    rw [abs_inv, abs_of_pos (Real.sqrt_pos.mpr (abs_pos.mpr hlam)), smul_eq_mul,
      ← mul_assoc, mul_inv_cancel₀ hs, one_mul, integral_hermiteFun1D_mul]
  simp_rw [hfactor]
  by_cases h : α = β
  · subst h; simp
  · rw [ite_eq_right_iff.mpr (fun he => absurd he h)]
    obtain ⟨j, hj⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ j) (ite_eq_right_iff.mpr (fun he => absurd he hj))

lemma inner_hermiteFunLp {n : ℕ} {lam : ℝ} (hlam : lam ≠ 0) (α β : Fin n → ℕ) :
    ⟪hermiteFunLp n lam α, hermiteFunLp n lam β⟫_ℂ = if α = β then 1 else 0 := by
  rw [MeasureTheory.L2.inner_def]
  have hcongr : (fun x : Fin n → ℝ =>
      ⟪(hermiteFunLp n lam α) x, (hermiteFunLp n lam β) x⟫_ℂ) =ᵐ[volume]
      fun x : Fin n → ℝ =>
        ((hermiteFunScaled n lam α x * hermiteFunScaled n lam β x : ℝ) : ℂ) := by
    filter_upwards [hermiteFunLp_coeFn hlam α, hermiteFunLp_coeFn hlam β] with x hα hβ
    rw [hα, hβ, RCLike.inner_apply, Complex.conj_ofReal]
    push_cast; ring
  have hof : (∫ x : Fin n → ℝ,
      ((hermiteFunScaled n lam α x * hermiteFunScaled n lam β x : ℝ) : ℂ)) =
      ((∫ x : Fin n → ℝ, hermiteFunScaled n lam α x * hermiteFunScaled n lam β x : ℝ) : ℂ) :=
    integral_ofReal
  rw [integral_congr_ae hcongr, hof, integral_hermiteFunScaled_mul hlam α β]
  split_ifs <;> simp

lemma orthonormal_hermiteFunLp {n : ℕ} {lam : ℝ} (hlam : lam ≠ 0) :
    Orthonormal ℂ (hermiteFunLp n lam) := by
  rw [orthonormal_iff_ite]
  exact inner_hermiteFunLp hlam

lemma hermiteFun_complete : ∀ (n : ℕ) {f : (Fin n → ℝ) → ℂ},
    MemLp f 2 volume →
    (∀ α : Fin n → ℕ, ∫ x : Fin n → ℝ, f x * (hermiteFun n α x : ℂ) = 0) →
    f =ᵐ[volume] 0 := by
  intro n
  induction n with
  | zero =>
    intro f _ hortho
    have h0 := hortho 0
    have heq : (fun x : Fin 0 → ℝ => f x * (hermiteFun 0 0 x : ℂ)) = fun x => f x := by
      ext x; simp [hermiteFun_def]
    rw [heq, integral_unique] at h0
    have hvol : (volume : Measure (Fin 0 → ℝ)).real Set.univ = 1 := by
      rw [Measure.real, MeasureTheory.volume_pi, Measure.pi_univ]
      simp
    rw [hvol, one_smul] at h0
    exact .of_forall fun x => by simpa [Unique.eq_default x] using h0
  | succ m ih =>
    intro f hf hortho
    let eqv : ℝ × (Fin m → ℝ) ≃ᵐ (Fin (m + 1) → ℝ) :=
      (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 0).symm
    have hmp : MeasurePreserving eqv (volume.prod volume) volume :=
      (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ => ℝ) 0).symm
    have heqv_apply (t : ℝ) (y : Fin m → ℝ) : eqv (t, y) = Fin.cons t y := by
      ext j
      refine Fin.cases rfl (fun _ => rfl) j
    have hf_prod : MemLp (fun p : ℝ × (Fin m → ℝ) => f (eqv p)) 2
        ((volume : Measure ℝ).prod (volume : Measure (Fin m → ℝ))) :=
      hf.comp_measurePreserving hmp
    have hf_sq_int : Integrable (fun p : ℝ × (Fin m → ℝ) => ‖f (eqv p)‖ ^ 2)
        ((volume : Measure ℝ).prod (volume : Measure (Fin m → ℝ))) :=
      memLp_two_integrable_sq_norm hf_prod
    have hdamp_l2 : MemLp (fun p : ℝ × (Fin m → ℝ) =>
        (Real.exp (-(p.1 ^ 2 + ∑ j : Fin m, p.2 j ^ 2)) : ℂ)) 2
        ((volume : Measure ℝ).prod (volume : Measure (Fin m → ℝ))) := by
      refine (memLp_two_iff_integrable_sq_norm (by fun_prop)).mpr ?_
      have hint1 : Integrable (fun t : ℝ => Real.exp (-2 * t ^ 2)) volume := by
        simpa [neg_mul] using
          integrable_poly_mul_rexp_neg_mul_sq (1 : Polynomial ℝ) (by norm_num : (0 : ℝ) < 2)
      have hint2 : Integrable (fun y : Fin m → ℝ =>
          Real.exp (-2 * ∑ j : Fin m, y j ^ 2)) volume := by
        have hprod : Integrable (fun y : Fin m → ℝ =>
            ∏ j : Fin m, Real.exp (-2 * y j ^ 2)) volume :=
          Integrable.fintype_prod (f := fun _ (s : ℝ) => Real.exp (-2 * s ^ 2)) (fun _ => hint1)
        refine hprod.congr (.of_forall fun y => ?_)
        dsimp only; rw [Finset.mul_sum, Real.exp_sum]
      refine (hint1.mul_prod hint2).congr (.of_forall fun p => ?_)
      dsimp only
      rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, ← Real.exp_nat_mul, ← Real.exp_add]
      congr 1; ring
    have hg_prod_int : Integrable (fun p : ℝ × (Fin m → ℝ) =>
        f (eqv p) * (Real.exp (-(p.1 ^ 2 + ∑ j : Fin m, p.2 j ^ 2)) : ℂ))
        ((volume : Measure ℝ).prod (volume : Measure (Fin m → ℝ))) :=
      hf_prod.integrable_mul hdamp_l2
    have hslice_l2 : ∀ᵐ t ∂volume, MemLp (fun y : Fin m → ℝ => f (eqv (t, y))) 2 volume := by
      filter_upwards [hf_sq_int.prod_right_ae, hg_prod_int.prod_right_ae] with t ht_sq ht_g
      have hmeas_y : AEStronglyMeasurable (fun y : Fin m → ℝ => f (eqv (t, y))) volume := by
        have hc : Continuous (fun y : Fin m → ℝ =>
            (Real.exp (t ^ 2 + ∑ j : Fin m, y j ^ 2) : ℂ)) := by fun_prop
        refine (ht_g.aestronglyMeasurable.mul hc.aestronglyMeasurable).congr
          (.of_forall fun y => ?_)
        dsimp only [Pi.mul_apply]
        rw [mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero,
          Complex.ofReal_one, mul_one]
      exact (memLp_two_iff_integrable_sq_norm hmeas_y).mpr ht_sq
    let hSlice : (Fin m → ℕ) → ℝ → ℂ := fun α' t =>
      ∫ y : Fin m → ℝ, f (eqv (t, y)) * (hermiteFun m α' y : ℂ)
    have hh_zero (α' : Fin m → ℕ) : hSlice α' =ᵐ[volume] 0 := by
      have h_gauss_l2 : MemLp (fun t : ℝ => (Real.exp (-(t ^ 2)) : ℂ)) 2 volume := by
        refine (memLp_two_iff_integrable_sq_norm (by fun_prop)).mpr ?_
        have heq : (fun t : ℝ => ‖(Real.exp (-(t ^ 2)) : ℂ)‖ ^ 2) =
            fun t : ℝ => (1 : Polynomial ℝ).eval t * Real.exp (-2 * t ^ 2) := by
          ext t
          rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, ← Real.exp_nat_mul]
          simp
        rw [heq]
        exact integrable_poly_mul_rexp_neg_mul_sq (1 : Polynomial ℝ) (by norm_num : (0 : ℝ) < 2)
      have h_test_l2 : MemLp (fun p : ℝ × (Fin m → ℝ) =>
          (Real.exp (-(p.1 ^ 2)) : ℂ) * (hermiteFun m α' p.2 : ℂ)) 2
          ((volume : Measure ℝ).prod (volume : Measure (Fin m → ℝ))) := by
        have hc : Continuous (fun p : ℝ × (Fin m → ℝ) =>
            (Real.exp (-(p.1 ^ 2)) : ℂ) * (hermiteFun m α' p.2 : ℂ)) :=
          ((continuous_ofReal.comp
            (by fun_prop : Continuous fun t : ℝ => Real.exp (-(t ^ 2)))).comp continuous_fst).mul
            ((continuous_ofReal.comp (continuous_hermiteFun m α')).comp continuous_snd)
        refine (memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).mpr ?_
        have hsq1 : Integrable (fun t : ℝ => ‖(Real.exp (-(t ^ 2)) : ℂ)‖ ^ 2) volume :=
          memLp_two_integrable_sq_norm h_gauss_l2
        have hsq2 : Integrable (fun y : Fin m → ℝ => ‖(hermiteFun m α' y : ℂ)‖ ^ 2) volume :=
          memLp_two_integrable_sq_norm (hermiteFun_memLp m α')
        refine (hsq1.mul_prod hsq2).congr (.of_forall fun p => ?_)
        dsimp only; rw [norm_mul, mul_pow]
      have h_prod_damp : Integrable (fun p : ℝ × (Fin m → ℝ) =>
          f (eqv p) * ((Real.exp (-(p.1 ^ 2)) : ℂ) * (hermiteFun m α' p.2 : ℂ)))
          ((volume : Measure ℝ).prod (volume : Measure (Fin m → ℝ))) :=
        hf_prod.integrable_mul h_test_l2
      have hF_meas : AEStronglyMeasurable (hSlice α') volume := by
        have h1 : Integrable (fun t : ℝ => (Real.exp (-(t ^ 2)) : ℂ) * hSlice α' t) volume := by
          have h_left := h_prod_damp.integral_prod_left
          refine h_left.congr (.of_forall fun t => ?_)
          dsimp only [hSlice]
          rw [← integral_const_mul]
          refine integral_congr_ae (.of_forall fun y => ?_)
          dsimp only; ring
        have hc : Continuous (fun t : ℝ => (Real.exp (t ^ 2) : ℂ)) := by fun_prop
        refine (hc.aestronglyMeasurable.mul h1.aestronglyMeasurable).congr (.of_forall fun t => ?_)
        dsimp only [Pi.mul_apply]
        rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero,
          Complex.ofReal_one, one_mul]
      have hmem_h : MemLp (hSlice α') 2 volume := by
        refine (memLp_two_iff_integrable_sq_norm hF_meas).mpr ?_
        refine (hf_sq_int.integral_prod_left).mono' (hF_meas.norm.pow 2) ?_
        filter_upwards [hslice_l2] with t ht_l2
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        let ft : L2Rn m := ht_l2.toLp _
        let Φ : L2Rn m := (hermiteFun_memLp m α').toLp _
        have h_inner : ⟪Φ, ft⟫_ℂ = hSlice α' t := by
          rw [MeasureTheory.L2.inner_def]
          refine integral_congr_ae ?_
          filter_upwards [(hermiteFun_memLp m α').coeFn_toLp, ht_l2.coeFn_toLp] with y hyΦ hyf
          rw [hyΦ, hyf, RCLike.inner_apply, Complex.conj_ofReal, mul_comm]
        have hΦ_norm : ‖Φ‖ = 1 := by
          have h1 : ((‖Φ‖ ^ 2 : ℝ) : ℂ) = ⟪Φ, Φ⟫_ℂ := by
            rw [inner_self_eq_norm_sq_to_K]; norm_cast
          rw [MeasureTheory.L2.inner_def] at h1
          have hcongr : (fun y : Fin m → ℝ => ⟪Φ y, Φ y⟫_ℂ) =ᵐ[volume]
              fun y : Fin m → ℝ => ((hermiteFun m α' y * hermiteFun m α' y : ℝ) : ℂ) := by
            filter_upwards [(hermiteFun_memLp m α').coeFn_toLp] with y hy
            rw [hy, RCLike.inner_apply, Complex.conj_ofReal]; push_cast; ring
          have hof : (∫ y : Fin m → ℝ, ((hermiteFun m α' y * hermiteFun m α' y : ℝ) : ℂ)) =
              ((∫ y : Fin m → ℝ, hermiteFun m α' y * hermiteFun m α' y : ℝ) : ℂ) :=
            integral_ofReal
          rw [integral_congr_ae hcongr, hof, integral_hermiteFun_mul, ite_eq_left_iff.mpr
            (fun h => absurd rfl h)] at h1
          have hsq1 : ‖Φ‖ ^ 2 = 1 := by exact_mod_cast h1
          nlinarith [norm_nonneg Φ]
        have h_cs : ‖hSlice α' t‖ ^ 2 ≤ ‖ft‖ ^ 2 := by
          rw [← h_inner]
          have hle := (norm_inner_le_norm (𝕜 := ℂ) Φ ft).trans_eq (by rw [hΦ_norm, one_mul])
          exact pow_le_pow_left₀ (norm_nonneg _) hle 2
        have hft_norm : ‖ft‖ ^ 2 = ∫ y : Fin m → ℝ, ‖f (eqv (t, y))‖ ^ 2 := by
          have h1 : ((‖ft‖ ^ 2 : ℝ) : ℂ) = ⟪ft, ft⟫_ℂ := by
            rw [inner_self_eq_norm_sq_to_K]; norm_cast
          rw [MeasureTheory.L2.inner_def] at h1
          have hcongr : (fun y : Fin m → ℝ => ⟪ft y, ft y⟫_ℂ) =ᵐ[volume]
              fun y : Fin m → ℝ => ((‖f (eqv (t, y))‖ ^ 2 : ℝ) : ℂ) := by
            filter_upwards [ht_l2.coeFn_toLp] with y hy
            rw [hy, RCLike.inner_apply, Complex.mul_conj, Complex.normSq_eq_norm_sq]
          have hof : (∫ y : Fin m → ℝ, ((‖f (eqv (t, y))‖ ^ 2 : ℝ) : ℂ)) =
              ((∫ y : Fin m → ℝ, ‖f (eqv (t, y))‖ ^ 2 : ℝ) : ℂ) :=
            integral_ofReal
          rw [integral_congr_ae hcongr, hof] at h1
          exact_mod_cast h1
        exact h_cs.trans_eq hft_norm
      refine hermiteFun1D_complete hmem_h fun k => ?_
      have h_prod_k_l2 : MemLp (fun p : ℝ × (Fin m → ℝ) =>
          (hermiteFun (m + 1) (Fin.cons k α') (eqv p) : ℂ)) 2
          ((volume : Measure ℝ).prod (volume : Measure (Fin m → ℝ))) :=
        (hermiteFun_memLp (m + 1) (Fin.cons k α')).comp_measurePreserving hmp
      have h_prod_int : Integrable (fun p : ℝ × (Fin m → ℝ) =>
          f (eqv p) * (hermiteFun (m + 1) (Fin.cons k α') (eqv p) : ℂ))
          ((volume : Measure ℝ).prod (volume : Measure (Fin m → ℝ))) :=
        hf_prod.integrable_mul h_prod_k_l2
      have hfub := MeasureTheory.integral_prod _ h_prod_int
      have h_lhs : (∫ t : ℝ, hSlice α' t * (hermiteFun1D k t : ℂ)) =
          ∫ t : ℝ, ∫ y : Fin m → ℝ,
            f (eqv (t, y)) * (hermiteFun (m + 1) (Fin.cons k α') (eqv (t, y)) : ℂ) := by
        refine integral_congr_ae (.of_forall fun t => ?_)
        dsimp only [hSlice]
        rw [← integral_mul_const]
        refine integral_congr_ae (.of_forall fun y => ?_)
        dsimp only
        simp_rw [hermiteFun_def]
        rw [heqv_apply, Fin.prod_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ]
        push_cast; ring
      rw [h_lhs, ← hfub, hmp.integral_comp' (g := fun x =>
        f x * (hermiteFun (m + 1) (Fin.cons k α') x : ℂ)), hortho (Fin.cons k α')]
    have hall_α' : ∀ᵐ t ∂volume, ∀ α' : Fin m → ℕ, hSlice α' t = 0 :=
      ae_all_iff.mpr hh_zero
    have hslice_zero : ∀ᵐ t ∂volume, (fun y : Fin m → ℝ => f (eqv (t, y))) =ᵐ[volume] 0 := by
      filter_upwards [hslice_l2, hall_α'] with t ht_l2 ht_α'
      exact ih ht_l2 ht_α'
    have h_sq_zero : (∫ p : ℝ × (Fin m → ℝ), ‖f (eqv p)‖ ^ 2
        ∂((volume : Measure ℝ).prod (volume : Measure (Fin m → ℝ)))) = 0 := by
      rw [MeasureTheory.integral_prod _ hf_sq_int]
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hslice_zero] with t ht
      exact integral_eq_zero_of_ae (ht.mono fun y hy => by simp [hy])
    have h_ae_prod : (fun p : ℝ × (Fin m → ℝ) => ‖f (eqv p)‖ ^ 2) =ᵐ[
        (volume : Measure ℝ).prod (volume : Measure (Fin m → ℝ))] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hf_sq_int).mp h_sq_zero
    have h_ae_f : (fun p : ℝ × (Fin m → ℝ) => f (eqv p)) =ᵐ[
        (volume : Measure ℝ).prod (volume : Measure (Fin m → ℝ))] 0 := by
      filter_upwards [h_ae_prod] with p hp
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hp)
    exact (hmp.symm.quasiMeasurePreserving.ae_eq_comp h_ae_f).mono fun x hx => by
      simpa using hx

lemma hermiteFunScaled_complete {n : ℕ} {lam : ℝ} (hlam : lam ≠ 0) {f : (Fin n → ℝ) → ℂ}
    (hf : MemLp f 2 volume)
    (hortho : ∀ α : Fin n → ℕ, ∫ x : Fin n → ℝ, f x * (hermiteFunScaled n lam α x : ℂ) = 0) :
    f =ᵐ[volume] 0 := by
  let s : ℝ := Real.sqrt |lam|
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (abs_pos.mpr hlam)
  have hs_ne : s ≠ 0 := hs_pos.ne'
  let g : (Fin n → ℝ) → ℂ := fun y => f (s⁻¹ • y)
  have hqmp_inv : QuasiMeasurePreserving (fun y : Fin n → ℝ => s⁻¹ • y) volume volume := by
    refine ⟨(continuous_const_smul s⁻¹).measurable.aemeasurable, ?_⟩
    rw [Measure.map_addHaar_smul volume (inv_ne_zero hs_ne)]
    exact Measure.smul_absolutelyContinuous
  have hg_mem : MemLp g 2 volume := by
    refine (memLp_two_iff_integrable_sq_norm
      (hf.aestronglyMeasurable.comp_quasiMeasurePreserving hqmp_inv)).mpr ?_
    exact (integrable_comp_smul_iff volume (fun x : Fin n → ℝ => ‖f x‖ ^ 2)
      (inv_ne_zero hs_ne)).mpr (memLp_two_integrable_sq_norm hf)
  have hg_ortho (α : Fin n → ℕ) :
      ∫ y : Fin n → ℝ, g y * (hermiteFun n α y : ℂ) = 0 := by
    have h1 := hortho α
    let F : (Fin n → ℝ) → ℂ := fun x => f x * (hermiteFun n α (s • x) : ℂ)
    have hF_eq : (fun x : Fin n → ℝ => f x * (hermiteFunScaled n lam α x : ℂ)) =
        fun x : Fin n → ℝ => ((Real.sqrt s) ^ n : ℂ) * F x := by
      ext x
      dsimp only [F, s]
      rw [hermiteFunScaled_def]
      have hsx : (fun j => Real.sqrt |lam| * x j) = Real.sqrt |lam| • x := rfl
      rw [hsx]
      push_cast; ring
    rw [hF_eq, integral_const_mul] at h1
    have hsc_ne : ((Real.sqrt s) ^ n : ℂ) ≠ 0 :=
      pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr hs_pos))
    have hF0 : ∫ x : Fin n → ℝ, F x = 0 := (mul_eq_zero.mp h1).resolve_left hsc_ne
    have hcomp := Measure.integral_comp_smul_of_nonneg (μ := volume)
      (fun x : Fin n → ℝ => f (s⁻¹ • x) * (hermiteFun n α x : ℂ)) s (hR := hs_pos.le)
    have hcomp_eq : (fun x : Fin n → ℝ =>
        f (s⁻¹ • (s • x)) * (hermiteFun n α (s • x) : ℂ)) = F := by
      ext x
      rw [smul_smul, inv_mul_cancel₀ hs_ne, one_smul]
    rw [hcomp_eq, hF0] at hcomp
    exact (smul_eq_zero.mp hcomp.symm).resolve_left
      (inv_ne_zero (pow_ne_zero _ hs_ne))
  have hg0 : g =ᵐ[volume] 0 := hermiteFun_complete n hg_mem hg_ortho
  have hqmp : QuasiMeasurePreserving (fun x : Fin n → ℝ => s • x) volume volume := by
    refine ⟨(continuous_const_smul s).measurable.aemeasurable, ?_⟩
    rw [Measure.map_addHaar_smul volume hs_ne]
    exact Measure.smul_absolutelyContinuous
  filter_upwards [hqmp.ae_eq_comp hg0] with x hx
  simpa [g, smul_smul, hs_ne] using hx

/-- The orthonormal Hilbert basis $\{\Phi_\alpha^{|\lambda|}\}_{\alpha \in \mathbb{N}^n}$ of
$L^2(\mathbb{R}^n)$ (`main.tex:295-297`) for any $\lambda \neq 0$. -/
@[nolint defsWithUnderscore]
def hermiteBasis (n : ℕ) (lam : ℝ) (hlam : lam ≠ 0) :
    HilbertBasis (Fin n → ℕ) ℂ (L2Rn n) :=
  HilbertBasis.mkOfOrthogonalEqBot (orthonormal_hermiteFunLp hlam) (by
    rw [Submodule.eq_bot_iff]
    intro φ hφ
    rw [Submodule.mem_orthogonal] at hφ
    refine Lp.ext ?_
    have hortho (α : Fin n → ℕ) :
        ∫ x : Fin n → ℝ, φ x * (hermiteFunScaled n lam α x : ℂ) = 0 := by
      have h_in := hφ (hermiteFunLp n lam α)
        (Submodule.subset_span (Set.mem_range_self α))
      rw [MeasureTheory.L2.inner_def] at h_in
      have hcongr : (fun x : Fin n → ℝ =>
          ⟪(hermiteFunLp n lam α) x, φ x⟫_ℂ) =ᵐ[volume]
          fun x : Fin n → ℝ => φ x * (hermiteFunScaled n lam α x : ℂ) := by
        filter_upwards [hermiteFunLp_coeFn hlam α] with x hx
        rw [hx, RCLike.inner_apply, Complex.conj_ofReal, mul_comm]
      rwa [integral_congr_ae hcongr] at h_in
    have h0 : (φ : (Fin n → ℝ) → ℂ) =ᵐ[volume] 0 :=
      hermiteFunScaled_complete hlam (Lp.memLp φ) hortho
    filter_upwards [h0, Lp.coeFn_zero ℂ 2 (volume : Measure (Fin n → ℝ))] with x hx hx0
    rw [hx, hx0])

@[simp]
lemma coe_hermiteBasis (n : ℕ) (lam : ℝ) (hlam : lam ≠ 0) :
    ⇑(hermiteBasis n lam hlam) = hermiteFunLp n lam :=
  HilbertBasis.coe_mkOfOrthogonalEqBot _ _

end Papers.thangavelu_hardys_theorem_heisenberg_group_2001

end
