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

public import Mathlib.Analysis.Complex.PhragmenLindelof
public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Tactic.Linter.Style

/-!
# Classical One-Dimensional and Multidimensional Hardy Uncertainty Principles

This module proves the classical Hardy uncertainty principle (`main.tex:49-56`) directly from
Mathlib, for both one-dimensional and multidimensional (`Fin n → ℝ`) functions:

* `fourierTransformC`: complex Fourier–Laplace transform
  $z \mapsto \int_{\mathbb{R}} e^{i z x} f(x)\,dx$.
* `ae_eq_zero_of_integrable_of_memLp_of_fourier_eq_zero`: injectivity of the Fourier transform
  on $L^1(E) \cap L^2(E)$ for any finite-dimensional real inner product space $E$.
* `hardy_1d_eq` and `hardy_1d_gt`: one-dimensional Hardy's theorem in the equality ($ab = 1/4$)
  and supercritical ($ab > 1/4$) regimes.
* `hardy_fin_gt`: multidimensional Hardy's theorem on `Fin n → ℝ` for $ab > 1/4$, proved by
  coordinate slicing and induction on `n`.
-/

public section

noncomputable section

open MeasureTheory Complex Real Set Filter Topology
open scoped ENNReal FourierTransform InnerProductSpace ComplexInnerProductSpace

namespace Papers.thangavelu_hardys_theorem_heisenberg_group_2001

/-! ### 1. Complex Fourier–Laplace Transform and Gaussian Decay -/

/-- The complex Fourier–Laplace transform of `f : ℝ → ℂ` at `z : ℂ`:
$$\int_{-\infty}^{\infty} e^{i z x} f(x)\,dx.$$ -/
@[expose, nolint defsWithUnderscore]
def fourierTransformC (f : ℝ → ℂ) (z : ℂ) : ℂ :=
  ∫ x : ℝ, Complex.exp (Complex.I * z * (x : ℂ)) * f x

theorem fourierTransformC_def (f : ℝ → ℂ) (z : ℂ) :
    fourierTransformC f z = ∫ x : ℝ, Complex.exp (Complex.I * z * (x : ℂ)) * f x := rfl

theorem fourierTransformC_ofReal (f : ℝ → ℂ) (u : ℝ) :
    fourierTransformC f (u : ℂ) = 𝓕 f (-u / (2 * Real.pi)) := by
  have hpi : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (2 * Real.pi : ℝ) ≠ 0)
  rw [fourierTransformC_def, Real.fourier_eq']
  refine integral_congr_ae (.of_forall fun x => ?_)
  dsimp only
  rw [RCLike.inner_apply, conj_trivial]
  congr 2
  push_cast
  field_simp [hpi]

theorem fourierTransformC_add {f g : ℝ → ℂ} {z : ℂ}
    (hf : Integrable (fun x : ℝ => Complex.exp (Complex.I * z * (x : ℂ)) * f x) volume)
    (hg : Integrable (fun x : ℝ => Complex.exp (Complex.I * z * (x : ℂ)) * g x) volume) :
    fourierTransformC (f + g) z = fourierTransformC f z + fourierTransformC g z := by
  simp only [fourierTransformC_def, Pi.add_apply, mul_add]
  exact integral_add hf hg

theorem fourierTransformC_const_mul (c : ℂ) (f : ℝ → ℂ) (z : ℂ) :
    fourierTransformC (fun x => c * f x) z = c * fourierTransformC f z := by
  simp only [fourierTransformC_def]
  rw [← integral_const_mul]
  refine integral_congr_ae (.of_forall fun x => ?_)
  dsimp only
  ring

private lemma nonneg_of_gaussian_bound {f : ℝ → ℂ} {α C : ℝ}
    (hf : ∀ x : ℝ, ‖f x‖ ≤ C * Real.exp (-α * x ^ 2)) : 0 ≤ C := by
  have h0 := hf 0
  rw [sq, zero_mul, mul_zero, Real.exp_zero, mul_one] at h0
  exact (norm_nonneg (f 0)).trans h0

private lemma integrable_rexp_neg_mul_sq_add_mul {α : ℝ} (hα : 0 < α) (c : ℝ) :
    Integrable (fun x : ℝ => Real.exp (-α * x ^ 2 + c * x)) volume := by
  have hq : Integrable (fun x : ℝ => Complex.exp (-(α : ℂ) * (x : ℂ) ^ 2 + (c : ℂ) * x + 0))
      volume := integrable_cexp_quadratic (b := (α : ℂ)) (by simpa using hα) (c : ℂ) 0
  refine hq.norm.congr (.of_forall fun x => ?_)
  dsimp only
  rw [Complex.norm_exp]
  have hre : (-(α : ℂ) * (x : ℂ) ^ 2 + (c : ℂ) * (x : ℂ) + 0).re = -α * x ^ 2 + c * x := by
    simp [sq]
  rw [hre]

theorem integrable_cexp_I_mul_mul_of_gaussian_decay {f : ℝ → ℂ}
    (hf_meas : AEStronglyMeasurable f volume) {α C : ℝ} (hα : 0 < α)
    (hf : ∀ x : ℝ, ‖f x‖ ≤ C * Real.exp (-α * x ^ 2)) (z : ℂ) :
    Integrable (fun x : ℝ => Complex.exp (Complex.I * z * (x : ℂ)) * f x) volume := by
  have hcont : Continuous (fun x : ℝ => Complex.exp (Complex.I * z * (x : ℂ))) := by fun_prop
  have hmeas : AEStronglyMeasurable
      (fun x : ℝ => Complex.exp (Complex.I * z * (x : ℂ)) * f x) volume :=
    hcont.aestronglyMeasurable.mul hf_meas
  refine ((integrable_rexp_neg_mul_sq_add_mul hα (-z.im)).const_mul C).mono' hmeas
    (.of_forall fun x => ?_)
  rw [norm_mul, Complex.norm_exp, show (Complex.I * z * (x : ℂ)).re = -z.im * x by
    simp [Complex.mul_re]]
  calc Real.exp (-z.im * x) * ‖f x‖
      ≤ Real.exp (-z.im * x) * (C * Real.exp (-α * x ^ 2)) := by gcongr; exact hf x
    _ = C * Real.exp (-α * x ^ 2 + (-z.im) * x) := by rw [Real.exp_add]; ring

theorem norm_fourierTransformC_le_of_gaussian_decay {f : ℝ → ℂ}
    (hf_meas : AEStronglyMeasurable f volume) {α C : ℝ} (hα : 0 < α)
    (hf : ∀ x : ℝ, ‖f x‖ ≤ C * Real.exp (-α * x ^ 2)) (z : ℂ) :
    ‖fourierTransformC f z‖ ≤ C * Real.sqrt (Real.pi / α) * Real.exp (z.im ^ 2 / (4 * α)) := by
  have hint := integrable_cexp_I_mul_mul_of_gaussian_decay hf_meas hα hf z
  have hdom := (integrable_rexp_neg_mul_sq_add_mul hα (-z.im)).const_mul C
  have hnorm_le : ‖fourierTransformC f z‖ ≤ ∫ x : ℝ, C * Real.exp (-α * x ^ 2 + (-z.im) * x) := by
    rw [fourierTransformC_def]
    refine (norm_integral_le_integral_norm _).trans (integral_mono hint.norm hdom fun x => ?_)
    rw [norm_mul, Complex.norm_exp, show (Complex.I * z * (x : ℂ)).re = -z.im * x by
      simp [Complex.mul_re]]
    calc Real.exp (-z.im * x) * ‖f x‖
        ≤ Real.exp (-z.im * x) * (C * Real.exp (-α * x ^ 2)) := by gcongr; exact hf x
      _ = C * Real.exp (-α * x ^ 2 + (-z.im) * x) := by rw [Real.exp_add]; ring
  have hsq (x : ℝ) : Real.exp (-α * x ^ 2 + (-z.im) * x) =
      Real.exp (z.im ^ 2 / (4 * α)) * Real.exp (-α * (x + z.im / (2 * α)) ^ 2) := by
    rw [← Real.exp_add]; congr 1; field_simp [hα.ne']; ring
  have hshift : ∫ x : ℝ, Real.exp (-α * x ^ 2 + (-z.im) * x) =
      Real.exp (z.im ^ 2 / (4 * α)) * Real.sqrt (Real.pi / α) := by
    simp_rw [hsq, integral_const_mul]
    rw [integral_add_right_eq_self (fun x : ℝ => Real.exp (-α * x ^ 2)), integral_gaussian]
  calc ‖fourierTransformC f z‖
      ≤ ∫ x : ℝ, C * Real.exp (-α * x ^ 2 + (-z.im) * x) := hnorm_le
    _ = C * ∫ x : ℝ, Real.exp (-α * x ^ 2 + (-z.im) * x) := integral_const_mul C _
    _ = C * Real.sqrt (Real.pi / α) * Real.exp (z.im ^ 2 / (4 * α)) := by rw [hshift]; ring

theorem differentiable_fourierTransformC_of_gaussian_decay {f : ℝ → ℂ}
    (hf_meas : AEStronglyMeasurable f volume) {α C : ℝ} (hα : 0 < α)
    (hf : ∀ x : ℝ, ‖f x‖ ≤ C * Real.exp (-α * x ^ 2)) :
    Differentiable ℂ (fourierTransformC f) := by
  intro z₀
  let F : ℂ → ℝ → ℂ := fun z x => Complex.exp (Complex.I * z * (x : ℂ)) * f x
  let F' : ℂ → ℝ → ℂ := fun z x =>
    Complex.I * (x : ℂ) * Complex.exp (Complex.I * z * (x : ℂ)) * f x
  let R : ℝ := ‖z₀‖ + 2
  let bound : ℝ → ℝ := fun x =>
    C * (Real.exp (-α * x ^ 2 + R * x) + Real.exp (-α * x ^ 2 + (-R) * x))
  have hF_meas : ∀ᶠ z in 𝓝 z₀, AEStronglyMeasurable (F z) volume := .of_forall fun z =>
    (by fun_prop :
      Continuous (fun x : ℝ => Complex.exp (Complex.I * z * (x : ℂ)))).aestronglyMeasurable.mul
      hf_meas
  have hF'_cont : Continuous (fun x : ℝ =>
      Complex.I * (x : ℂ) * Complex.exp (Complex.I * z₀ * (x : ℂ))) := by fun_prop
  have hF'_meas : AEStronglyMeasurable (F' z₀) volume :=
    hF'_cont.aestronglyMeasurable.mul hf_meas
  have hbound_int : Integrable bound volume := ((integrable_rexp_neg_mul_sq_add_mul hα R).add
    (integrable_rexp_neg_mul_sq_add_mul hα (-R))).const_mul C
  have hdiff : ∀ᵐ x ∂volume, ∀ z ∈ Metric.ball z₀ 1, HasDerivAt (F · x) (F' z x) z :=
    .of_forall fun x z _ => by
      have hlin : HasDerivAt (fun w : ℂ => Complex.I * w * (x : ℂ)) (Complex.I * (x : ℂ)) z :=
        (((hasDerivAt_id z).const_mul Complex.I).mul_const (x : ℂ)).congr_deriv (by ring)
      exact (hlin.cexp.mul_const (f x)).congr_deriv (by simp only [F']; ring)
  have hdom : ∀ᵐ x ∂volume, ∀ z ∈ Metric.ball z₀ 1, ‖F' z x‖ ≤ bound x := by
    refine .of_forall fun x z hz => ?_
    have hz_le : |z.im| ≤ ‖z₀‖ + 1 := by
      have hdist : ‖z - z₀‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hz
      exact (Complex.abs_im_le_norm z).trans
        (by linarith [sub_add_cancel z z₀ ▸ norm_add_le (z - z₀) z₀])
    have hexp_sum : Real.exp (-α * x ^ 2 + R * |x|) ≤
        Real.exp (-α * x ^ 2 + R * x) + Real.exp (-α * x ^ 2 + (-R) * x) := by
      rcases le_or_gt 0 x with hx | hx
      · rw [abs_of_nonneg hx]; exact le_add_of_nonneg_right (Real.exp_pos _).le
      · rw [abs_of_neg hx, mul_neg, ← neg_mul]; exact le_add_of_nonneg_left (Real.exp_pos _).le
    dsimp only [F', bound]
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_exp, show (Complex.I * z * (x : ℂ)).re = -z.im * x by simp [Complex.mul_re]]
    have him_x : -z.im * x ≤ (‖z₀‖ + 1) * |x| :=
      (le_abs_self _).trans
        (by rw [abs_mul, abs_neg]; exact mul_le_mul_of_nonneg_right hz_le (abs_nonneg _))
    calc |x| * Real.exp (-z.im * x) * ‖f x‖
        ≤ Real.exp |x| * Real.exp ((‖z₀‖ + 1) * |x|) * (C * Real.exp (-α * x ^ 2)) := by
          gcongr
          · linarith [Real.add_one_le_exp |x|]
          · exact hf x
      _ = C * Real.exp (-α * x ^ 2 + R * |x|) := by
          rw [mul_left_comm _ C, ← Real.exp_add, ← Real.exp_add]; dsimp only [R]; congr 2; ring
      _ ≤ C * (Real.exp (-α * x ^ 2 + R * x) + Real.exp (-α * x ^ 2 + (-R) * x)) :=
          mul_le_mul_of_nonneg_left hexp_sum (nonneg_of_gaussian_bound hf)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds z₀ zero_lt_one)
    hF_meas (integrable_cexp_I_mul_mul_of_gaussian_decay hf_meas hα hf z₀) hF'_meas
    hdom hbound_int hdiff).2.differentiableAt

/-! ### 2. $L^1 \cap L^2$ Fourier Injectivity via Schwartz Density -/

/-- If `h ∈ L¹(E) ∩ L²(E)` has identically zero Fourier transform `𝓕 h = 0`, then `h = 0` almost
everywhere on `E`. -/
theorem ae_eq_zero_of_integrable_of_memLp_of_fourier_eq_zero
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {h : E → ℂ}
    (hh_int : Integrable h volume) (hh_l2 : MemLp h 2 volume)
    (hF : ∀ ξ : E, 𝓕 h ξ = 0) :
    h =ᵐ[volume] 0 := by
  let hLp : Lp ℂ 2 (volume : Measure E) := hh_l2.toLp h
  have hortho : ∀ ψ : SchwartzMap E ℂ, ⟪ψ.toLp 2 (volume : Measure E), hLp⟫_ℂ = 0 := by
    intro ψ
    let ψc : SchwartzMap E ℂ := ψ.postcompCLM (Complex.conjCLE : ℂ →L[ℝ] ℂ)
    let φ : SchwartzMap E ℂ := 𝓕⁻ ψc
    have hflip := VectorFourier.integral_fourierIntegral_smul_eq_flip
      (L := innerₗ E) Real.continuous_fourierChar continuous_inner
      (φ.integrable (μ := volume)) hh_int
    have hL : (fun ξ => VectorFourier.fourierIntegral Real.fourierChar volume
        (innerₗ E) (φ : E → ℂ) ξ • h ξ) = fun ξ => ψc ξ * h ξ := by
      ext ξ
      have hinv : VectorFourier.fourierIntegral Real.fourierChar volume
          (innerₗ E) (φ : E → ℂ) ξ = ψc ξ := by
        change (𝓕 (𝓕⁻ ψc) : SchwartzMap E ℂ) ξ = ψc ξ
        rw [FourierTransform.fourier_fourierInv_eq]
      rw [hinv, smul_eq_mul]
    have hR : (fun x => (φ x) • (VectorFourier.fourierIntegral Real.fourierChar volume
        (innerₗ E).flip h x)) = fun _ => (0 : ℂ) := by
      ext x
      have hfl : VectorFourier.fourierIntegral Real.fourierChar volume (innerₗ E).flip h x =
          𝓕 h x := by
        rw [Real.fourier_eq']
        change (∫ v : E, Real.fourierChar (-((innerₗ E).flip v x)) • h v) =
          ∫ v : E, Complex.exp (((-2 * Real.pi * ⟪v, x⟫_ℝ : ℝ) : ℂ) * Complex.I) • h v
        refine integral_congr_ae (.of_forall fun v => ?_)
        dsimp only
        change (Real.fourierChar (-((innerₗ E).flip v x)) : ℂ) * h v = _
        rw [Real.fourierChar_apply, LinearMap.flip_apply]
        congr 2
        push_cast
        have hin : (innerₗ E x v : ℝ) = ⟪v, x⟫_ℝ := real_inner_comm v x
        rw [show (innerₗ E x v : ℝ) = ⟪v, x⟫_ℝ from hin]
        ring
      rw [hfl, hF x, smul_zero]
    rw [hL, hR, integral_zero] at hflip
    rw [MeasureTheory.L2.inner_def]
    have hcongr : (fun x => ⟪(ψ.toLp 2 (volume : Measure E)) x, hLp x⟫_ℂ) =ᵐ[volume]
        fun x => ψc x * h x := by
      filter_upwards [ψ.coeFn_toLp 2 volume, hh_l2.coeFn_toLp] with x hxψ hxh
      rw [hxψ, hxh, RCLike.inner_apply, mul_comm (h x)]
      rfl
    rw [integral_congr_ae hcongr, hflip]
  have hdense : DenseRange (SchwartzMap.toLpCLM ℂ (E := E) ℂ 2 (volume : Measure E)) :=
    SchwartzMap.denseRange_toLpCLM (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
  have hinner0 : ⟪hLp, hLp⟫_ℂ = 0 := by
    have hcont : Continuous (fun u : Lp ℂ 2 (volume : Measure E) => ⟪u, hLp⟫_ℂ) :=
      Continuous.inner continuous_id continuous_const
    have hfun : (fun u : Lp ℂ 2 (volume : Measure E) => ⟪u, hLp⟫_ℂ) = fun _ => 0 :=
      hdense.equalizer hcont continuous_const (funext hortho)
    exact congrArg (fun f => f hLp) hfun
  have hhLp0 : hLp = 0 := inner_self_eq_zero.mp hinner0
  filter_upwards [hh_l2.coeFn_toLp, Lp.coeFn_zero ℂ 2 (volume : Measure E)] with x hx1 hx0
  have hx2 : hLp x = (0 : Lp ℂ 2 (volume : Measure E)) x := by rw [hhLp0]
  rw [← hx1, hx2, hx0]

/-! ### 3. One-Dimensional Hardy Uncertainty Principle -/

private lemma norm_cexp_mul_fourierTransformC_le_quadrantI {f : ℝ → ℂ}
    (hf_meas : AEStronglyMeasurable f volume) {α β C : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hC : 0 ≤ C) (hαβ : α * β = 1 / 4) (hf : ∀ x : ℝ, ‖f x‖ ≤ C * Real.exp (-α * x ^ 2))
    (hFf : ∀ u : ℝ, ‖fourierTransformC f u‖ ≤ C * Real.exp (-β * u ^ 2)) {z : ℂ}
    (hz_re : 0 ≤ z.re) (hz_im : 0 ≤ z.im) :
    ‖Complex.exp ((β : ℂ) * z ^ 2) * fourierTransformC f z‖ ≤
      max C (C * Real.sqrt (Real.pi / α)) := by
  let F : ℂ → ℂ := fourierTransformC f
  let M : ℝ := C * Real.sqrt (Real.pi / α)
  let K : ℝ := max C M
  have hF_diff := differentiable_fourierTransformC_of_gaussian_decay hf_meas hα hf
  have hM_nn : 0 ≤ M := mul_nonneg hC (Real.sqrt_nonneg _)
  have h4α : (4 * α)⁻¹ = β :=
    inv_eq_iff_eq_inv.mpr (eq_inv_of_mul_eq_one_left (by linarith [hαβ] : (4 * α) * β = 1))
  have h_sector (δ : ℝ) (hδ_pos : 0 < δ) (hδ_lt : δ < Real.pi / 2)
      (w : ℂ) (hw_re : 0 < w.re) (hw_im : 0 ≤ w.im) (hw_arg : w.arg ≤ Real.pi / 2 - δ) :
      ‖Complex.exp ((β : ℂ) * (1 + Complex.I * (Real.tan δ : ℂ)) * w ^ 2) * F w‖ ≤ K := by
    let c₀ : ℂ := 1 + Complex.I * (Real.tan δ : ℂ)
    let G : ℂ → ℂ := fun z => Complex.exp ((β : ℂ) * c₀ * z ^ 2) * F z
    have hG_diff : Differentiable ℂ G := (Differentiable.cexp (by fun_prop)).mul hF_diff
    have hw_ne : w ≠ 0 := fun h => by simp [h] at hw_re
    let ζ : ℂ := Complex.log w
    have hζ0 : 0 ≤ ζ.im := by rw [Complex.log_im]; exact Complex.arg_nonneg_iff.mpr hw_im
    have hζ1 : ζ.im ≤ Real.pi / 2 - δ := by simpa [ζ, Complex.log_im] using hw_arg
    have hstrip : ‖(G ∘ Complex.exp) ζ‖ ≤ K := by
      refine PhragmenLindelof.horizontal_strip
        ((hG_diff.comp Complex.differentiable_exp).diffContOnCl) ?_ ?_ ?_ hζ0 hζ1
      · refine ⟨2, ?_, β * ‖c₀‖ + β, Asymptotics.IsBigO.of_bound M (.of_forall fun η => ?_)⟩
        · calc (2 : ℝ) = Real.pi / (Real.pi / 2) := by field_simp [Real.pi_ne_zero]
            _ < Real.pi / (Real.pi / 2 - δ - 0) := by
                rw [sub_zero]
                exact div_lt_div_of_pos_left Real.pi_pos (sub_pos.mpr hδ_lt) (sub_lt_self _ hδ_pos)
        · have hexp_2 : (Real.exp η.re) ^ 2 ≤ Real.exp (2 * |η.re|) := by
            rw [← Real.exp_nat_mul]; simp only [Nat.cast_ofNat, Real.exp_le_exp]
            exact mul_le_mul_of_nonneg_left (le_abs_self _) zero_le_two
          have hexp_im : (Complex.exp η).im ^ 2 ≤ Real.exp (2 * |η.re|) := by
            have h1 : |(Complex.exp η).im| ≤ Real.exp η.re :=
              (Complex.abs_im_le_norm _).trans_eq (Complex.norm_exp η)
            calc (Complex.exp η).im ^ 2 = |(Complex.exp η).im| ^ 2 := (sq_abs _).symm
              _ ≤ (Real.exp η.re) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
              _ ≤ Real.exp (2 * |η.re|) := hexp_2
          have hre_bd : ((β : ℂ) * c₀ * (Complex.exp η) ^ 2).re ≤
              β * ‖c₀‖ * Real.exp (2 * |η.re|) := by
            refine (Complex.re_le_norm _).trans ?_
            rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hβ.le, norm_pow,
              Complex.norm_exp]
            exact mul_le_mul_of_nonneg_left hexp_2 (mul_nonneg hβ.le (norm_nonneg c₀))
          have hF_bd : ‖F (Complex.exp η)‖ ≤ M * Real.exp (β * Real.exp (2 * |η.re|)) := by
            refine (norm_fourierTransformC_le_of_gaussian_decay hf_meas hα hf _).trans ?_
            refine mul_le_mul_of_nonneg_left ?_ hM_nn
            rw [Real.exp_le_exp, div_eq_inv_mul, h4α]
            exact mul_le_mul_of_nonneg_left hexp_im hβ.le
          rw [Function.comp_apply, Real.norm_of_nonneg (Real.exp_pos _).le]
          dsimp only [G]; rw [norm_mul, Complex.norm_exp]
          calc Real.exp ((β : ℂ) * c₀ * (Complex.exp η) ^ 2).re * ‖F (Complex.exp η)‖
              ≤ Real.exp (β * ‖c₀‖ * Real.exp (2 * |η.re|)) *
                  (M * Real.exp (β * Real.exp (2 * |η.re|))) := by gcongr
            _ = M * Real.exp ((β * ‖c₀‖ + β) * Real.exp (2 * |η.re|)) := by
                rw [mul_left_comm _ M, ← Real.exp_add]; congr 2; ring
      · intro η hη
        have hη_eq : Complex.exp η = (Real.exp η.re : ℂ) := by
          rw [← Complex.re_add_im η, hη]; simp [Complex.ofReal_exp]
        rw [Function.comp_apply, hη_eq]; dsimp only [G]; rw [norm_mul, Complex.norm_exp]
        have hre0 : ((β : ℂ) * c₀ * ((Real.exp η.re : ℂ) ^ 2)).re = β * (Real.exp η.re) ^ 2 := by
          rw [mul_right_comm (β : ℂ) c₀, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
            Complex.re_ofReal_mul]
          dsimp only [c₀]; simp
        rw [hre0]
        calc Real.exp (β * (Real.exp η.re) ^ 2) * ‖F (Real.exp η.re : ℂ)‖
            ≤ Real.exp (β * (Real.exp η.re) ^ 2) * (C * Real.exp (-β * (Real.exp η.re) ^ 2)) := by
              gcongr; exact hFf (Real.exp η.re)
          _ = C := by
              rw [mul_left_comm _ C, ← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero,
                mul_one]
          _ ≤ K := le_max_left _ _
      · intro η hη
        let r : ℝ := Real.exp η.re
        have hcos_pos : 0 < Real.cos δ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hδ_lt⟩
        have hη_exp : Complex.exp η =
            (r : ℂ) * ((Real.sin δ : ℂ) + Complex.I * (Real.cos δ : ℂ)) := by
          rw [← Complex.re_add_im η, hη, Complex.exp_add, Complex.ofReal_exp, Complex.exp_mul_I,
            ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_two_sub,
            Real.sin_pi_div_two_sub, mul_comm _ Complex.I]
        have hre_quad : ((β : ℂ) * c₀ * (Complex.exp η) ^ 2).re = -β * r ^ 2 := by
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
          have hpull : (β : ℂ) * c₀ *
              (((r : ℂ) * ((Real.sin δ : ℂ) + Complex.I * (Real.cos δ : ℂ))) ^ 2) =
              ((β * r ^ 2 : ℝ) : ℂ) *
                (c₀ * (((Real.sin δ : ℂ) + Complex.I * (Real.cos δ : ℂ)) ^ 2)) := by
            push_cast; ring
          rw [hpull, Complex.re_ofReal_mul, hc0_re]; ring
        have him_quad : (Complex.exp η).im ^ 2 = r ^ 2 * Real.cos δ ^ 2 := by
          rw [hη_exp]
          simp only [Complex.mul_im, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
            Complex.I_re, Complex.I_im, mul_zero, zero_mul, add_zero, zero_add, sq]; ring
        rw [Function.comp_apply]; dsimp only [G]; rw [norm_mul, Complex.norm_exp, hre_quad]
        have hF_bd : ‖F (Complex.exp η)‖ ≤ M * Real.exp (β * r ^ 2 * Real.cos δ ^ 2) := by
          refine (norm_fourierTransformC_le_of_gaussian_decay hf_meas hα hf _).trans ?_
          rw [him_quad, show r ^ 2 * Real.cos δ ^ 2 / (4 * α) = β * r ^ 2 * Real.cos δ ^ 2 by
            rw [div_eq_inv_mul, h4α]; ring]
        have hcos_le : Real.cos δ ^ 2 ≤ 1 := by
          nlinarith [Real.sin_sq_add_cos_sq δ, sq_nonneg (Real.sin δ)]
        calc Real.exp (-β * r ^ 2) * ‖F (Complex.exp η)‖
            ≤ Real.exp (-β * r ^ 2) * (M * Real.exp (β * r ^ 2 * Real.cos δ ^ 2)) := by gcongr
          _ = M * Real.exp (β * r ^ 2 * (Real.cos δ ^ 2 - 1)) := by
              rw [mul_left_comm _ M, ← Real.exp_add]; congr 2; ring
          _ ≤ M * Real.exp 0 := by
              gcongr; exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hβ.le (sq_nonneg r))
                (by linarith)
          _ ≤ K := by rw [Real.exp_zero, mul_one]; exact le_max_right C M
    have hζ_exp : Complex.exp ζ = w := Complex.exp_log hw_ne
    simpa [G, c₀, Function.comp_apply, hζ_exp] using hstrip
  have h_open (w : ℂ) (hw_re : 0 < w.re) (hw_im : 0 < w.im) :
      ‖Complex.exp ((β : ℂ) * w ^ 2) * F w‖ ≤ K := by
    have hw_arg_lt : w.arg < Real.pi / 2 := Complex.arg_lt_pi_div_two_iff.mpr (Or.inl hw_re)
    let δ₀ : ℝ := (Real.pi / 2 - w.arg) / 2
    have htan : ContinuousAt Real.tan 0 := Real.continuousAt_tan.mpr (by simp [Real.cos_zero])
    have hcont : ContinuousAt (fun δ : ℝ =>
        ‖Complex.exp ((β : ℂ) * (1 + Complex.I * (Real.tan δ : ℂ)) * w ^ 2) * F w‖) 0 :=
      (((continuousAt_const.mul (continuousAt_const.add (continuousAt_const.mul
        (Complex.continuous_ofReal.continuousAt.comp htan)))).mul continuousAt_const).cexp.mul
        continuousAt_const).norm
    have hlim : Tendsto (fun δ : ℝ =>
        ‖Complex.exp ((β : ℂ) * (1 + Complex.I * (Real.tan δ : ℂ)) * w ^ 2) * F w‖)
        (𝓝[>] 0) (𝓝 ‖Complex.exp ((β : ℂ) * w ^ 2) * F w‖) := by
      simpa [Real.tan_zero] using hcont.tendsto.mono_left nhdsWithin_le_nhds
    refine le_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsGT (by dsimp only [δ₀]; linarith : 0 < δ₀)] with δ hδ
    have hw_arg_nn : 0 ≤ w.arg := Complex.arg_nonneg_iff.mpr hw_im.le
    exact h_sector δ hδ.1 (by dsimp only [δ₀] at hδ; linarith [hδ.1, hδ.2, hw_arg_nn])
      w hw_re hw_im.le (by dsimp only [δ₀] at hδ; linarith [hδ.1, hδ.2])
  have hΦ_cont : Continuous (fun w : ℂ => ‖Complex.exp ((β : ℂ) * w ^ 2) * F w‖) :=
    Continuous.norm ((Continuous.cexp (by fun_prop)).mul hF_diff.continuous)
  have hcl : z ∈ closure (Ioi (0 : ℝ) ×ℂ Ioi (0 : ℝ)) := by
    rw [Complex.closure_reProdIm, closure_Ioi]; exact ⟨hz_re, hz_im⟩
  refine closure_minimal ?_ (isClosed_Iic.preimage hΦ_cont) hcl
  intro w hw
  exact h_open w hw.1 hw.2

private lemma fourierTransformC_conj_fun (f : ℝ → ℂ) (w : ℂ) :
    fourierTransformC (fun x : ℝ => starRingEnd ℂ (f x)) w =
      starRingEnd ℂ (fourierTransformC f (-starRingEnd ℂ w)) := by
  rw [fourierTransformC_def, fourierTransformC_def, ← integral_conj]
  refine integral_congr_ae (.of_forall fun x => ?_)
  dsimp only; rw [map_mul, ← Complex.exp_conj]; congr 2
  simp only [map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal, Complex.conj_conj]; ring

private lemma fourierTransformC_neg_fun (f : ℝ → ℂ) (w : ℂ) :
    fourierTransformC (fun x : ℝ => f (-x)) w = fourierTransformC f (-w) := by
  rw [fourierTransformC_def, fourierTransformC_def, ← integral_neg_eq_self _ volume]
  refine integral_congr_ae (.of_forall fun x => ?_)
  dsimp only; rw [neg_neg]; congr 2; push_cast; ring

private lemma fourierTransformC_gaussian_of_pos {a : ℝ} (ha : 0 < a) (u : ℝ) :
    fourierTransformC (fun x : ℝ => Complex.exp (-(a : ℂ) * (x : ℂ) ^ 2)) (u : ℂ) =
      (Real.sqrt (Real.pi / a) : ℂ) * Complex.exp (-((4 * a)⁻¹ : ℂ) * (u : ℂ) ^ 2) := by
  rw [fourierTransformC_def, fourierIntegral_gaussian (b := (a : ℂ)) (by simpa using ha)]
  have hsqrt : ((Real.pi : ℂ) / (a : ℂ)) ^ (1 / 2 : ℂ) = (Real.sqrt (Real.pi / a) : ℂ) := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, ← Complex.ofReal_div,
      ← Complex.ofReal_cpow (div_pos Real.pi_pos ha).le, ← Real.sqrt_eq_rpow]
  rw [hsqrt, show -(u : ℂ) ^ 2 / (4 * (a : ℂ)) = -((4 * a)⁻¹ : ℂ) * (u : ℂ) ^ 2 by ring]

private lemma norm_cexp_mul_fourierTransformC_le_right {f : ℝ → ℂ}
    (hf_meas : AEStronglyMeasurable f volume) {α β C : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hC : 0 ≤ C) (hαβ : α * β = 1 / 4) (hf : ∀ x : ℝ, ‖f x‖ ≤ C * Real.exp (-α * x ^ 2))
    (hFf : ∀ u : ℝ, ‖fourierTransformC f u‖ ≤ C * Real.exp (-β * u ^ 2)) {z : ℂ}
    (hz_re : 0 ≤ z.re) :
    ‖Complex.exp ((β : ℂ) * z ^ 2) * fourierTransformC f z‖ ≤
      max C (C * Real.sqrt (Real.pi / α)) := by
  rcases le_total 0 z.im with hz_im | hz_im
  · exact norm_cexp_mul_fourierTransformC_le_quadrantI hf_meas hα hβ hC hαβ hf hFf hz_re hz_im
  · let g : ℝ → ℂ := fun x => starRingEnd ℂ (f (-x))
    have hg_meas : AEStronglyMeasurable g volume :=
      Complex.continuous_conj.comp_aestronglyMeasurable
        (hf_meas.comp_measurePreserving (Measure.measurePreserving_neg volume))
    have hfg (w : ℂ) : fourierTransformC g w =
        starRingEnd ℂ (fourierTransformC f (starRingEnd ℂ w)) := by
      dsimp only [g]; rw [fourierTransformC_conj_fun, fourierTransformC_neg_fun]; simp
    have hq1 := norm_cexp_mul_fourierTransformC_le_quadrantI hg_meas hα hβ hC hαβ
      (fun x => by dsimp only [g]; simpa [Complex.norm_conj] using hf (-x))
      (fun u => by rw [hfg u]; simpa [Complex.norm_conj] using hFf u)
      (show 0 ≤ (starRingEnd ℂ z).re by simpa using hz_re)
      (show 0 ≤ (starRingEnd ℂ z).im by simpa using hz_im)
    have hconj : ‖Complex.exp ((β : ℂ) * z ^ 2) * fourierTransformC f z‖ =
        ‖Complex.exp ((β : ℂ) * (starRingEnd ℂ z) ^ 2) *
          fourierTransformC g (starRingEnd ℂ z)‖ := by
      rw [hfg, Complex.conj_conj, ← Complex.norm_conj (Complex.exp ((β : ℂ) * z ^ 2) *
        fourierTransformC f z), map_mul, ← Complex.exp_conj, map_mul, map_pow, Complex.conj_ofReal]
    exact hconj ▸ hq1

private lemma norm_cexp_mul_fourierTransformC_le_all {f : ℝ → ℂ}
    (hf_meas : AEStronglyMeasurable f volume) {α β C : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hC : 0 ≤ C) (hαβ : α * β = 1 / 4) (hf : ∀ x : ℝ, ‖f x‖ ≤ C * Real.exp (-α * x ^ 2))
    (hFf : ∀ u : ℝ, ‖fourierTransformC f u‖ ≤ C * Real.exp (-β * u ^ 2)) (z : ℂ) :
    ‖Complex.exp ((β : ℂ) * z ^ 2) * fourierTransformC f z‖ ≤
      max C (C * Real.sqrt (Real.pi / α)) := by
  rcases le_total 0 z.re with hz_re | hz_re
  · exact norm_cexp_mul_fourierTransformC_le_right hf_meas hα hβ hC hαβ hf hFf hz_re
  · let g : ℝ → ℂ := fun x => f (-x)
    have hg_meas : AEStronglyMeasurable g volume :=
      hf_meas.comp_measurePreserving (Measure.measurePreserving_neg volume)
    have hfg (w : ℂ) : fourierTransformC g w = fourierTransformC f (-w) := by
      dsimp only [g]; exact fourierTransformC_neg_fun f w
    have hr := norm_cexp_mul_fourierTransformC_le_right hg_meas hα hβ hC hαβ
      (fun x => by dsimp only [g]; simpa [neg_sq] using hf (-x))
      (fun u => by rw [hfg u]; simpa using hFf (-u))
      (show 0 ≤ (-z).re by simpa using hz_re)
    rwa [hfg (-z), neg_neg, neg_sq] at hr

/-- **Hardy's uncertainty principle in 1D (critical equality regime $\alpha\beta = 1/4$)**. -/
theorem hardy_1d_eq {f : ℝ → ℂ} (hf_meas : AEStronglyMeasurable f volume)
    {α β C : ℝ} (hα : 0 < α) (hβ : 0 < β) (hC : 0 ≤ C) (hαβ : α * β = 1 / 4)
    (hf : ∀ x : ℝ, ‖f x‖ ≤ C * Real.exp (-α * x ^ 2))
    (hFf : ∀ u : ℝ, ‖fourierTransformC f u‖ ≤ C * Real.exp (-β * u ^ 2)) :
    ∃ A : ℂ, f =ᵐ[volume] fun x : ℝ => A * Complex.exp (-(α : ℂ) * (x : ℂ) ^ 2) := by
  let F : ℂ → ℂ := fourierTransformC f
  let H : ℂ → ℂ := fun z => Complex.exp ((β : ℂ) * z ^ 2) * F z
  have hH_diff : Differentiable ℂ H := (Differentiable.cexp (by fun_prop)).mul
    (differentiable_fourierTransformC_of_gaussian_decay hf_meas hα hf)
  have hH_bdd : Bornology.IsBounded (Set.range H) := isBounded_iff_forall_norm_le.mpr
    ⟨max C (C * Real.sqrt (Real.pi / α)), by
      rintro _ ⟨z, rfl⟩; exact norm_cexp_mul_fourierTransformC_le_all hf_meas hα hβ hC hαβ hf hFf z⟩
  obtain ⟨c₀, hc₀⟩ := hH_diff.exists_const_forall_eq_of_bounded hH_bdd
  have hc₀_eq (z : ℂ) : F z = c₀ * Complex.exp (-(β : ℂ) * z ^ 2) := by
    have hz : Complex.exp ((β : ℂ) * z ^ 2) * F z = c₀ := hc₀ z
    calc F z = Complex.exp (-(β : ℂ) * z ^ 2) * (Complex.exp ((β : ℂ) * z ^ 2) * F z) := by
          rw [← mul_assoc, ← Complex.exp_add, neg_mul, neg_add_cancel, Complex.exp_zero, one_mul]
      _ = c₀ * Complex.exp (-(β : ℂ) * z ^ 2) := by rw [hz, mul_comm]
  let S : ℝ := Real.sqrt (Real.pi / α)
  have hS_pos : 0 < S := Real.sqrt_pos.mpr (div_pos Real.pi_pos hα)
  let A : ℂ := c₀ / (S : ℂ)
  refine ⟨A, ?_⟩
  let g : ℝ → ℂ := fun x : ℝ => A * Complex.exp (-(α : ℂ) * (x : ℂ) ^ 2)
  have h4α : (4 * α)⁻¹ = β :=
    inv_eq_iff_eq_inv.mpr (eq_inv_of_mul_eq_one_left (by linarith [hαβ] : (4 * α) * β = 1))
  have hg_fourier (u : ℝ) : fourierTransformC g (u : ℂ) = F (u : ℂ) := by
    dsimp only [g]
    rw [fourierTransformC_const_mul, fourierTransformC_gaussian_of_pos hα u, ← mul_assoc,
      div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr hS_pos.ne'),
      show ((4 * α)⁻¹ : ℂ) = (β : ℂ) by exact_mod_cast h4α, hc₀_eq u]
  let h : ℝ → ℂ := fun x => f x - g x
  have hg_cont : Continuous g := by fun_prop
  have hh_meas : AEStronglyMeasurable h volume := hf_meas.sub hg_cont.aestronglyMeasurable
  have hg_bd (x : ℝ) : ‖g x‖ = ‖A‖ * Real.exp (-α * x ^ 2) := by
    dsimp only [g]; rw [norm_mul, Complex.norm_exp]; simp [sq]
  have hh_bd (x : ℝ) : ‖h x‖ ≤ (C + ‖A‖) * Real.exp (-α * x ^ 2) :=
    (norm_sub_le _ _).trans (by linarith [hf x, (hg_bd x).le])
  have hh₁ : Integrable h volume :=
    ((integrable_rexp_neg_mul_sq_add_mul hα 0).const_mul (C + ‖A‖)).mono' hh_meas
      (.of_forall fun x => by simpa using hh_bd x)
  have hh₂ : MemLp h 2 volume := by
    refine (memLp_two_iff_integrable_sq_norm hh_meas).mpr
      (((integrable_rexp_neg_mul_sq_add_mul (by positivity : 0 < 2 * α) 0).const_mul
        ((C + ‖A‖) ^ 2)).mono' (hh_meas.norm.pow 2) (.of_forall fun x => ?_))
    rw [Real.norm_of_nonneg (sq_nonneg _), zero_mul, add_zero]
    calc ‖h x‖ ^ 2 ≤ ((C + ‖A‖) * Real.exp (-α * x ^ 2)) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (hh_bd x) 2
      _ = (C + ‖A‖) ^ 2 * Real.exp (-(2 * α) * x ^ 2) := by
          rw [mul_pow, ← Real.exp_nat_mul]; congr 2; ring
  have hF_zero (ξ : ℝ) : 𝓕 h ξ = 0 := by
    let u : ℝ := -2 * Real.pi * ξ
    have hξ_eq : -u / (2 * Real.pi) = ξ := by
      dsimp only [u]; field_simp [Real.pi_ne_zero]
    have hf_int := integrable_cexp_I_mul_mul_of_gaussian_decay hf_meas hα hf (u : ℂ)
    have hg_int := integrable_cexp_I_mul_mul_of_gaussian_decay hg_cont.aestronglyMeasurable
      hα (fun x => (hg_bd x).le) (u : ℂ)
    have hsub : fourierTransformC h (u : ℂ) = 0 := by
      rw [show h = f + (-g) by ext x; simp [h, sub_eq_add_neg],
        fourierTransformC_add hf_int (hg_int.neg.congr (.of_forall fun x => by simp)),
        show (-g : ℝ → ℂ) = fun x => (-1 : ℂ) * g x by ext x; simp,
        fourierTransformC_const_mul, hg_fourier u]; ring
    rw [fourierTransformC_ofReal, hξ_eq] at hsub
    exact hsub
  have hh_zero : h =ᵐ[volume] 0 :=
    ae_eq_zero_of_integrable_of_memLp_of_fourier_eq_zero hh₁ hh₂ hF_zero
  filter_upwards [hh_zero] with x hx
  exact sub_eq_zero.mp hx

/-- **Hardy's uncertainty principle in 1D (supercritical regime $\alpha\beta > 1/4$)**
(`main.tex:53-55`). -/
theorem hardy_1d_gt {f : ℝ → ℂ} (hf_meas : AEStronglyMeasurable f volume)
    {α β C : ℝ} (hα : 0 < α) (hβ : 0 < β) (hC : 0 ≤ C) (hαβ : 1 / 4 < α * β)
    (hf : ∀ x : ℝ, ‖f x‖ ≤ C * Real.exp (-α * x ^ 2))
    (hFf : ∀ u : ℝ, ‖fourierTransformC f u‖ ≤ C * Real.exp (-β * u ^ 2)) :
    f =ᵐ[volume] 0 := by
  let β₀ : ℝ := (4 * α)⁻¹
  have hβ₀_lt : β₀ < β := by
    dsimp only [β₀]; rw [inv_lt_comm₀ (by positivity) hβ]
    exact (inv_lt_iff_one_lt_mul₀ hβ).mpr (by linarith [hαβ])
  have hFf₀ (u : ℝ) : ‖fourierTransformC f u‖ ≤ C * Real.exp (-β₀ * u ^ 2) :=
    (hFf u).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [sq_nonneg u])) hC)
  obtain ⟨A, hA⟩ := hardy_1d_eq hf_meas hα (by positivity) hC
    (by dsimp only [β₀]; field_simp [hα.ne']) hf hFf₀
  have hFA (u : ℝ) : fourierTransformC f (u : ℂ) =
      A * ((Real.sqrt (Real.pi / α) : ℝ) : ℂ) * Complex.exp (-(β₀ : ℂ) * (u : ℂ) ^ 2) := by
    have heq : fourierTransformC f (u : ℂ) =
        fourierTransformC (fun x : ℝ => A * Complex.exp (-(α : ℂ) * (x : ℂ) ^ 2)) (u : ℂ) := by
      simp only [fourierTransformC_def]
      exact integral_congr_ae (hA.mono fun x hx => by dsimp; rw [hx])
    rw [heq, fourierTransformC_const_mul, fourierTransformC_gaussian_of_pos hα u,
      show ((4 * α)⁻¹ : ℂ) = (β₀ : ℂ) by dsimp only [β₀]; push_cast; rfl, mul_assoc]
  have hA_zero : A = 0 := by
    by_contra hAne
    let S : ℝ := Real.sqrt (Real.pi / α)
    have hS_pos : 0 < S := Real.sqrt_pos.mpr (div_pos Real.pi_pos hα)
    have hbound (u : ℝ) : ‖A‖ * S ≤ C * Real.exp (-(β - β₀) * u ^ 2) := by
      have hFu := hFf u
      rw [hFA u, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hS_pos.le,
        Complex.norm_exp, show (-(β₀ : ℂ) * (u : ℂ) ^ 2).re = -β₀ * u ^ 2 by simp [sq]] at hFu
      calc ‖A‖ * S = (‖A‖ * S * Real.exp (-β₀ * u ^ 2)) * Real.exp (β₀ * u ^ 2) := by
            rw [mul_assoc, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, mul_one]
        _ ≤ (C * Real.exp (-β * u ^ 2)) * Real.exp (β₀ * u ^ 2) :=
            mul_le_mul_of_nonneg_right hFu (Real.exp_pos _).le
        _ = C * Real.exp (-(β - β₀) * u ^ 2) := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    have hlim : Tendsto (fun u : ℝ => C * Real.exp (-(β - β₀) * u ^ 2)) atTop (𝓝 0) := by
      simpa using (Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg
        (by linarith [hβ₀_lt]) (tendsto_pow_atTop two_ne_zero))).const_mul C
    linarith [ge_of_tendsto hlim (.of_forall hbound), mul_pos (norm_pos_iff.mpr hAne) hS_pos]
  filter_upwards [hA] with x hx; simp [hx, hA_zero]

/-! ### 4. Multidimensional Hardy Uncertainty Principle on `Fin n → ℝ` -/

/-- **Multidimensional Hardy's uncertainty principle (supercritical regime $\alpha\beta > 1/4$)**
on $\mathbb{R}^n$ (`Fin n → ℝ`) for $n \ge 1$. Here the non-unitary Fourier transform is
$\int_{\mathbb{R}^n} e^{i \xi \cdot x} f(x)\,dx$. -/
theorem hardy_fin_gt {n : ℕ} (hn : 0 < n) {f : (Fin n → ℝ) → ℂ}
    (hf_meas : AEStronglyMeasurable f volume)
    {α β C : ℝ} (hα : 0 < α) (hβ : 0 < β) (hC : 0 ≤ C) (hαβ : 1 / 4 < α * β)
    (hf : ∀ x : Fin n → ℝ, ‖f x‖ ≤ C * Real.exp (-α * ∑ j : Fin n, (x j) ^ 2))
    (hFf : ∀ ξ : Fin n → ℝ,
      ‖∫ x : Fin n → ℝ, Complex.exp (Complex.I * ((∑ j : Fin n, ξ j * x j : ℝ) : ℂ)) * f x‖ ≤
        C * Real.exp (-β * ∑ j : Fin n, (ξ j) ^ 2)) :
    f =ᵐ[volume] 0 := by
  have hf_int : Integrable f volume := by
    have hprod : Integrable (fun x : Fin n → ℝ => ∏ j : Fin n, Real.exp (-α * (x j) ^ 2)) volume :=
      Integrable.fintype_prod (f := fun _ (t : ℝ) => Real.exp (-α * t ^ 2))
        (fun _ => by simpa using integrable_rexp_neg_mul_sq_add_mul hα 0)
    refine (hprod.const_mul C).mono' hf_meas (.of_forall fun x => ?_)
    calc ‖f x‖ ≤ C * Real.exp (-α * ∑ j : Fin n, (x j) ^ 2) := hf x
      _ = C * ∏ j : Fin n, Real.exp (-α * (x j) ^ 2) := by
          congr 1; rw [Finset.mul_sum, Real.exp_sum]
  cases n with
  | zero => exact absurd hn (Nat.lt_irrefl 0)
  | succ m =>
    let eqv : ℝ × (Fin m → ℝ) ≃ᵐ (Fin (m + 1) → ℝ) :=
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0).symm
    have hmp : MeasurePreserving eqv
        ((volume : Measure ℝ).prod (volume : Measure (Fin m → ℝ))) volume :=
      (volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0).symm
    have heqv_apply (t : ℝ) (y : Fin m → ℝ) : eqv (t, y) = Fin.cons t y := by
      ext j
      refine Fin.cases rfl (fun k => rfl) j
    have hf_prod_int : Integrable (fun p : ℝ × (Fin m → ℝ) => f (eqv p))
        ((volume : Measure ℝ).prod (volume : Measure (Fin m → ℝ))) :=
      (hmp.integrable_comp_emb eqv.measurableEmbedding).mpr hf_int
    have hf_prod_meas : AEStronglyMeasurable (fun p : ℝ × (Fin m → ℝ) => f (eqv p))
        ((volume : Measure ℝ).prod (volume : Measure (Fin m → ℝ))) :=
      hf_prod_int.aestronglyMeasurable
    have hslice_meas : ∀ᵐ t ∂volume,
        AEStronglyMeasurable (fun y : Fin m → ℝ => f (eqv (t, y))) volume :=
      hf_prod_int.prod_right_ae.mono fun _ ht => ht.aestronglyMeasurable
    have hCy_int : Integrable (fun y : Fin m → ℝ => Real.exp (-α * ∑ j : Fin m, (y j) ^ 2))
        volume := by
      have hprod : Integrable (fun y : Fin m → ℝ => ∏ j : Fin m, Real.exp (-α * (y j) ^ 2))
          volume :=
        Integrable.fintype_prod (f := fun _ (s : ℝ) => Real.exp (-α * s ^ 2))
          (fun _ => by simpa using integrable_rexp_neg_mul_sq_add_mul hα 0)
      refine hprod.congr (.of_forall fun y => ?_)
      dsimp only
      rw [Finset.mul_sum, Real.exp_sum]
    let Cy : ℝ := C * ∫ y : Fin m → ℝ, Real.exp (-α * ∑ j : Fin m, (y j) ^ 2)
    have hCy_nn : 0 ≤ Cy := mul_nonneg hC (integral_nonneg fun _ => (Real.exp_pos _).le)
    let M : ℝ := max C Cy
    have hM_nn : 0 ≤ M := le_max_of_le_left hC
    let gFun (ξ' : Fin m → ℝ) (s : ℝ) : ℂ :=
      ∫ y : Fin m → ℝ, Complex.exp (Complex.I * ((∑ j : Fin m, ξ' j * y j : ℝ) : ℂ)) *
        f (eqv (s, y))
    have hg_ae_zero (ξ' : Fin m → ℝ) : gFun ξ' =ᵐ[volume] 0 := by
      let F : ℝ × (Fin m → ℝ) → ℂ := fun p =>
        Complex.exp (Complex.I * ((∑ j : Fin m, ξ' j * p.2 j : ℝ) : ℂ)) * f (eqv p)
      have hF_meas : AEStronglyMeasurable F
          ((volume : Measure ℝ).prod (volume : Measure (Fin m → ℝ))) := by
        have hc : Continuous (fun p : ℝ × (Fin m → ℝ) =>
            Complex.exp (Complex.I * ((∑ j : Fin m, ξ' j * p.2 j : ℝ) : ℂ))) := by fun_prop
        exact hc.aestronglyMeasurable.mul hf_prod_meas
      have hF_int : Integrable F
          ((volume : Measure ℝ).prod (volume : Measure (Fin m → ℝ))) := by
        refine hf_prod_int.norm.mono' hF_meas (.of_forall fun p => ?_)
        dsimp only [F]
        rw [norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul]
      have hg_meas : AEStronglyMeasurable (gFun ξ') volume :=
        hF_int.integral_prod_left.aestronglyMeasurable
      have hg_bd_ae : ∀ᵐ s ∂volume, ‖gFun ξ' s‖ ≤ M * Real.exp (-α * s ^ 2) := by
        filter_upwards [hslice_meas] with s hs_meas
        have hint_s : Integrable (fun y : Fin m → ℝ =>
            Complex.exp (Complex.I * ((∑ j : Fin m, ξ' j * y j : ℝ) : ℂ)) * f (eqv (s, y)))
            volume := by
          have hc : Continuous (fun y : Fin m → ℝ =>
              Complex.exp (Complex.I * ((∑ j : Fin m, ξ' j * y j : ℝ) : ℂ))) := by fun_prop
          refine ((hCy_int.const_mul (C * Real.exp (-α * s ^ 2))).mono'
            (hc.aestronglyMeasurable.mul hs_meas) (.of_forall fun y => ?_))
          rw [norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul]
          refine (hf (eqv (s, y))).trans_eq ?_
          rw [heqv_apply, Fin.sum_univ_succ, Fin.cons_zero]
          simp only [Fin.cons_succ, mul_add, Real.exp_add]
          ring
        have hle : ‖gFun ξ' s‖ ≤
            ∫ y : Fin m → ℝ, (C * Real.exp (-α * s ^ 2)) *
              Real.exp (-α * ∑ j : Fin m, (y j) ^ 2) := by
          refine (norm_integral_le_integral_norm _).trans
            (integral_mono hint_s.norm (hCy_int.const_mul _) fun y => ?_)
          rw [norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul]
          refine (hf (eqv (s, y))).trans_eq ?_
          rw [heqv_apply, Fin.sum_univ_succ, Fin.cons_zero]
          simp only [Fin.cons_succ, mul_add, Real.exp_add]
          ring
        rw [integral_const_mul] at hle
        calc ‖gFun ξ' s‖ ≤ (C * Real.exp (-α * s ^ 2)) *
              ∫ y : Fin m → ℝ, Real.exp (-α * ∑ j : Fin m, (y j) ^ 2) := hle
          _ = Cy * Real.exp (-α * s ^ 2) := by dsimp only [Cy]; ring
          _ ≤ M * Real.exp (-α * s ^ 2) :=
              mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le
      let gClean : ℝ → ℂ := fun s =>
        if ‖gFun ξ' s‖ ≤ M * Real.exp (-α * s ^ 2) then gFun ξ' s else 0
      have hg_clean_ae : gClean =ᵐ[volume] gFun ξ' := by
        filter_upwards [hg_bd_ae] with s hs
        dsimp only [gClean]
        rw [ite_eq_left_iff]
        intro hnot
        exact absurd hs hnot
      have hg_clean_meas : AEStronglyMeasurable gClean volume :=
        hg_meas.congr hg_clean_ae.symm
      have hg_clean_bd (s : ℝ) : ‖gClean s‖ ≤ M * Real.exp (-α * s ^ 2) := by
        dsimp only [gClean]
        split_ifs with h
        · exact h
        · rw [norm_zero]; exact mul_nonneg hM_nn (Real.exp_pos _).le
      have hFf_clean (u : ℝ) : ‖fourierTransformC gClean u‖ ≤ M * Real.exp (-β * u ^ 2) := by
        have heq_f : fourierTransformC gClean (u : ℂ) = fourierTransformC (gFun ξ') (u : ℂ) := by
          rw [fourierTransformC_def, fourierTransformC_def]
          refine integral_congr_ae (hg_clean_ae.mono fun s hs => ?_)
          dsimp only; rw [hs]
        let ξFull : Fin (m + 1) → ℝ := Fin.cons u ξ'
        have hFubini : fourierTransformC (gFun ξ') (u : ℂ) =
            ∫ x : Fin (m + 1) → ℝ,
              Complex.exp (Complex.I * ((∑ j : Fin (m + 1), ξFull j * x j : ℝ) : ℂ)) * f x := by
          let G : ℝ × (Fin m → ℝ) → ℂ := fun p =>
            Complex.exp (Complex.I * (u : ℂ) * (p.1 : ℂ)) * F p
          have hG_int : Integrable G
              ((volume : Measure ℝ).prod (volume : Measure (Fin m → ℝ))) := by
            refine hf_prod_int.norm.mono' ?_ (.of_forall fun p => ?_)
            · have hc : Continuous (fun p : ℝ × (Fin m → ℝ) =>
                  Complex.exp (Complex.I * (u : ℂ) * (p.1 : ℂ))) := by fun_prop
              exact hc.aestronglyMeasurable.mul hF_meas
            · dsimp only [G, F]
              rw [norm_mul, norm_mul, show Complex.I * (u : ℂ) * (p.1 : ℂ) =
                ((u * p.1 : ℝ) : ℂ) * Complex.I by push_cast; ring,
                Complex.norm_exp_ofReal_mul_I, one_mul,
                mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul]
          have hG_prod := MeasureTheory.integral_prod G hG_int
          have hL : (∫ s : ℝ, ∫ y : Fin m → ℝ, G (s, y)) =
              fourierTransformC (gFun ξ') (u : ℂ) := by
            rw [fourierTransformC_def]
            refine integral_congr_ae (.of_forall fun s => ?_)
            dsimp only [G, F, gFun]
            rw [integral_const_mul]
          have hR : (∫ p : ℝ × (Fin m → ℝ), G p
                ∂((volume : Measure ℝ).prod (volume : Measure (Fin m → ℝ)))) =
              ∫ x : Fin (m + 1) → ℝ,
                Complex.exp (Complex.I * ((∑ j : Fin (m + 1), ξFull j * x j : ℝ) : ℂ)) * f x := by
            rw [← hmp.integral_comp']
            refine integral_congr_ae (.of_forall fun p => ?_)
            dsimp only [G, F, ξFull]
            rw [heqv_apply, Fin.sum_univ_succ]
            simp only [Fin.cons_zero, Fin.cons_succ]
            rw [← mul_assoc, ← Complex.exp_add]
            congr 2
            push_cast
            ring
          rw [← hL, ← hG_prod, hR]
        rw [heq_f, hFubini]
        refine (hFf ξFull).trans ?_
        refine mul_le_mul (le_max_left _ _) (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le hM_nn
        dsimp only [ξFull]
        rw [Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ]
        have hnonneg : 0 ≤ ∑ j : Fin m, (ξ' j) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
        nlinarith
      exact hg_clean_ae.symm.trans
        (hardy_1d_gt hg_clean_meas hα hβ hM_nn hαβ hg_clean_bd hFf_clean)
    have hq_ae : ∀ᵐ t ∂volume, ∀ q : Fin m → ℚ, gFun (fun j => (q j : ℝ)) t = 0 :=
      ae_all_iff.mpr fun q => hg_ae_zero (fun j => (q j : ℝ))
    have hslice_zero : ∀ᵐ t ∂volume, (fun y : Fin m → ℝ => f (eqv (t, y))) =ᵐ[volume] 0 := by
      filter_upwards [hslice_meas, hq_ae] with t ht_meas ht_q
      have hft_int : Integrable (fun y : Fin m → ℝ => f (eqv (t, y))) volume := by
        refine (hCy_int.const_mul (C * Real.exp (-α * t ^ 2))).mono' ht_meas
          (.of_forall fun y => ?_)
        refine (hf (eqv (t, y))).trans_eq ?_
        rw [heqv_apply, Fin.sum_univ_succ, Fin.cons_zero]
        simp only [Fin.cons_succ, mul_add, Real.exp_add]; ring
      have hft_cont : Continuous (fun ξ' : Fin m → ℝ => gFun ξ' t) := by
        refine continuous_of_dominated
          (bound := fun y => (C * Real.exp (-α * t ^ 2)) *
            Real.exp (-α * ∑ j : Fin m, (y j) ^ 2))
          (fun ξ' => ?_) (fun ξ' => .of_forall fun y => ?_) (hCy_int.const_mul _)
          (.of_forall fun y => ?_)
        · have hc : Continuous (fun y : Fin m → ℝ =>
              Complex.exp (Complex.I * ((∑ j : Fin m, ξ' j * y j : ℝ) : ℂ))) := by fun_prop
          exact hc.aestronglyMeasurable.mul ht_meas
        · rw [norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul]
          refine (hf (eqv (t, y))).trans_eq ?_
          rw [heqv_apply, Fin.sum_univ_succ, Fin.cons_zero]
          simp only [Fin.cons_succ, mul_add, Real.exp_add]; ring
        · fun_prop
      have hdense_q : DenseRange (Pi.map (fun _ : Fin m => (Rat.cast : ℚ → ℝ))) :=
        DenseRange.piMap (fun _ => Rat.denseRange_cast)
      have hall_xi (ξ' : Fin m → ℝ) : gFun ξ' t = 0 :=
        congrFun (hdense_q.equalizer hft_cont continuous_const (funext ht_q)) ξ'
      cases m with
      | zero =>
        have hz (y : Fin 0 → ℝ) : f (eqv (t, y)) = 0 := by
          have h0 := hall_xi 0
          dsimp only [gFun] at h0
          rw [integral_unique] at h0
          have hvol : (volume : Measure (Fin 0 → ℝ)).real Set.univ = 1 := by
            rw [Measure.real, MeasureTheory.volume_pi, Measure.pi_univ]
            simp
          rw [hvol, one_smul] at h0
          simpa [Unique.eq_default y] using h0
        exact .of_forall hz
      | succ k =>
        let eLp : (Fin (k + 1) → ℝ) ≃ᵐ EuclideanSpace ℝ (Fin (k + 1)) :=
          MeasurableEquiv.toLp 2 (Fin (k + 1) → ℝ)
        have hmpLp : MeasurePreserving eLp volume volume :=
          (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin (k + 1))).symm
        let ftE : EuclideanSpace ℝ (Fin (k + 1)) → ℂ := fun y => f (eqv (t, eLp.symm y))
        have hftE_meas : AEStronglyMeasurable ftE volume :=
          ht_meas.comp_quasiMeasurePreserving hmpLp.symm.quasiMeasurePreserving
        have hftE_int : Integrable ftE volume :=
          (hmpLp.symm.integrable_comp_emb eLp.symm.measurableEmbedding).mpr hft_int
        have hftE_l2 : MemLp ftE 2 volume := by
          refine (memLp_two_iff_integrable_sq_norm hftE_meas).mpr ?_
          have hsq : Integrable (fun y : Fin (k + 1) → ℝ =>
              Real.exp (-(2 * α) * ∑ j : Fin (k + 1), (y j) ^ 2)) volume := by
            have hprod : Integrable (fun y : Fin (k + 1) → ℝ =>
                ∏ j : Fin (k + 1), Real.exp (-(2 * α) * (y j) ^ 2)) volume :=
              Integrable.fintype_prod (f := fun _ (s : ℝ) => Real.exp (-(2 * α) * s ^ 2))
                (fun _ => by simpa using integrable_rexp_neg_mul_sq_add_mul (by positivity) 0)
            refine hprod.congr (.of_forall fun y => ?_)
            dsimp only
            rw [Finset.mul_sum, Real.exp_sum]
          have hsqE : Integrable (fun y : EuclideanSpace ℝ (Fin (k + 1)) =>
              (C * Real.exp (-α * t ^ 2)) ^ 2 *
                Real.exp (-(2 * α) * ∑ j : Fin (k + 1), (eLp.symm y j) ^ 2)) volume :=
            ((hmpLp.symm.integrable_comp_emb eLp.symm.measurableEmbedding).mpr hsq).const_mul _
          refine hsqE.mono' (hftE_meas.norm.pow 2) (.of_forall fun y => ?_)
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          have hbd := hf (eqv (t, eLp.symm y))
          have hsqbd := pow_le_pow_left₀ (norm_nonneg _) hbd 2
          refine hsqbd.trans_eq ?_
          rw [heqv_apply, Fin.sum_univ_succ, Fin.cons_zero]
          simp only [Fin.cons_succ, mul_add, Real.exp_add, mul_pow, ← Real.exp_nat_mul]
          ring
        have hftE_F (ξE : EuclideanSpace ℝ (Fin (k + 1))) : 𝓕 ftE ξE = 0 := by
          let ξ' : Fin (k + 1) → ℝ := fun j => -2 * Real.pi * ξE j
          have h0 := hall_xi ξ'
          dsimp only [gFun] at h0
          rw [← hmpLp.symm.integral_comp'] at h0
          rw [Real.fourier_eq']
          refine Eq.trans (integral_congr_ae (.of_forall fun y => ?_)) h0
          dsimp only [ftE]
          rw [smul_eq_mul]
          congr 2
          simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
          push_cast
          have hy_eq : ∀ j, (eLp.symm y) j = y.ofLp j := fun _ => rfl
          simp only [ξ', hy_eq]
          rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          push_cast
          ring
        have hzeroE : ftE =ᵐ[volume] 0 :=
          ae_eq_zero_of_integrable_of_memLp_of_fourier_eq_zero hftE_int hftE_l2 hftE_F
        have hzeroF : (fun y : Fin (k + 1) → ℝ => ftE (eLp y)) =ᵐ[volume] 0 :=
          hmpLp.quasiMeasurePreserving.ae_eq_comp hzeroE
        filter_upwards [hzeroF] with y hy
        simpa [ftE] using hy
    have hprod_norm_int : Integrable (fun p : ℝ × (Fin m → ℝ) => ‖f (eqv p)‖)
        ((volume : Measure ℝ).prod (volume : Measure (Fin m → ℝ))) :=
      ((hmp.integrable_comp_emb eqv.measurableEmbedding).mpr hf_int).norm
    have hint_zero : (∫ p : ℝ × (Fin m → ℝ), ‖f (eqv p)‖
          ∂((volume : Measure ℝ).prod (volume : Measure (Fin m → ℝ)))) = 0 := by
      rw [MeasureTheory.integral_prod _ hprod_norm_int]
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hslice_zero] with t ht
      exact integral_eq_zero_of_ae (ht.mono fun y hy => by simp [hy])
    have hprod_zero : (fun p : ℝ × (Fin m → ℝ) => f (eqv p)) =ᵐ[
        (volume : Measure ℝ).prod (volume : Measure (Fin m → ℝ))] 0 := by
      have h0 := (integral_eq_zero_iff_of_nonneg (fun _ => norm_nonneg _) hprod_norm_int).mp
        hint_zero
      filter_upwards [h0] with p hp
      exact norm_eq_zero.mp hp
    exact (hmp.symm.quasiMeasurePreserving.ae_eq_comp hprod_zero).mono fun x hx => by
      simpa using hx

end Papers.thangavelu_hardys_theorem_heisenberg_group_2001

end
