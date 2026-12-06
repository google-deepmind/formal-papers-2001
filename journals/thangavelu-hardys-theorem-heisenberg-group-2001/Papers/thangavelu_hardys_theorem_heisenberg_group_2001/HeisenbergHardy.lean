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

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Papers.thangavelu_hardys_theorem_heisenberg_group_2001.HeatKernel
import Papers.thangavelu_hardys_theorem_heisenberg_group_2001.HeatKernelWeyl
import Papers.thangavelu_hardys_theorem_heisenberg_group_2001.HeisenbergConv
import Papers.thangavelu_hardys_theorem_heisenberg_group_2001.HeisenbergUniqueness
import Papers.thangavelu_hardys_theorem_heisenberg_group_2001.WeylHardy

/-!
# Hardy's Theorem on the Heisenberg Group (Theorems 1.1 and 1.2)

This module proves **Theorem 1.1** (`main.tex:121-123`) and **Theorem 1.2** (`main.tex:137-141`)
of Thangavelu (2001):

* `theorem_1_1`: If $f \in L^2(H^n)$ satisfies $|(f * p_t)(z, s)| \le C_t p_{t'}(z, s)$ with
  $0 < t' < t / 2$, then $f = 0$ almost everywhere on $H^n$.
* `theorem_1_2`: If $f$ is measurable on $H^n$ with $|f(z, s)| \le C e^{-a(|z|^2 + |s|)}$ ($a > 0$)
  and $\widehat{f}(\lambda) e^{b H(\lambda)}$ is Hilbert–Schmidt for every $\lambda \neq 0$
  with $b > 0$ and $a b > 1/2$, then $f = 0$ almost everywhere on $H^n$.
-/

public section

noncomputable section

open MeasureTheory Complex Real Set Filter Topology
open scoped ENNReal InnerProductSpace ComplexInnerProductSpace

namespace Papers.thangavelu_hardys_theorem_heisenberg_group_2001

/-! ### 1. Hyperbolic Threshold Helpers (`main.tex:272`, `main.tex:289`) -/

lemma exists_delta_exp_add_lt {M r : ℝ} (_hr : 0 < r) (hM : 2 < M) :
    ∃ δ > 0, Real.exp (r * δ) + Real.exp (-r * δ) < M := by
  let g : ℝ → ℝ := fun x => Real.exp (r * x) + Real.exp (-r * x)
  have hg_cont : Continuous g := by fun_prop
  have hg0 : g 0 = 2 := by
    simp only [g, mul_zero, Real.exp_zero]
    norm_num
  have hmem : g ⁻¹' Iio M ∈ 𝓝 (0 : ℝ) :=
    hg_cont.continuousAt.preimage_mem_nhds (by rw [hg0]; exact Iio_mem_nhds hM)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hmem
  refine ⟨ε / 2, half_pos hε, hball ?_⟩
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]
  exact half_lt_self hε

private lemma self_le_sinh {y : ℝ} (hy : 0 ≤ y) : y ≤ Real.sinh y := by
  let g : ℝ → ℝ := fun x => Real.sinh x - x
  have hmono : MonotoneOn g (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
    · exact (Real.continuous_sinh.sub continuous_id).continuousOn
    · intro x _
      exact ((Real.differentiable_sinh x).sub (differentiable_id x)).differentiableWithinAt
    · intro x _
      have hderiv : HasDerivAt g (Real.cosh x - 1) x :=
        (Real.hasDerivAt_sinh x).sub (hasDerivAt_id x)
      rw [hderiv.deriv]
      exact sub_nonneg.mpr (Real.one_le_cosh x)
  have hle := hmono self_mem_Ici hy hy
  simp only [g, Real.sinh_zero, sub_zero] at hle
  linarith

private lemma cosh_lt_cosh_of_nonneg {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) :
    Real.cosh x < Real.cosh y := by
  have hstrict : StrictMonoOn Real.cosh (Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0) Real.continuous_cosh.continuousOn ?_
    intro t ht
    rw [interior_Ici] at ht
    rw [Real.deriv_cosh]
    exact Real.sinh_pos_iff.mpr ht
  exact hstrict hx (hx.trans hxy.le) hxy

lemma div_exp_add_lt_tanh {r δ y : ℝ} (_hr : 0 < r) (_hδ : 0 < δ) (hy0 : 0 < y)
    (hy : y < r * δ) :
    (2 * y) / (Real.exp (r * δ) + Real.exp (-r * δ)) < Real.tanh y := by
  have hsinh : y ≤ Real.sinh y := self_le_sinh hy0.le
  have hcosh_lt : Real.cosh y < Real.cosh (r * δ) := cosh_lt_cosh_of_nonneg hy0.le hy
  have hcosh_pos : 0 < Real.cosh y := Real.cosh_pos y
  have hexp_eq : Real.exp (r * δ) + Real.exp (-r * δ) = 2 * Real.cosh (r * δ) := by
    rw [Real.cosh_eq]; ring_nf
  rw [hexp_eq, Real.tanh_eq_sinh_div_cosh]
  calc (2 * y) / (2 * Real.cosh (r * δ))
      = y / Real.cosh (r * δ) := by ring
    _ < y / Real.cosh y := div_lt_div_of_pos_left hy0 hcosh_pos hcosh_lt
    _ ≤ Real.sinh y / Real.cosh y := div_le_div_of_nonneg_right hsinh hcosh_pos.le

/-! ### 2. Slice Integrability and Central Transform Bound for $p_{t'}$ -/

private lemma heatKernel_slice_integrable {n : ℕ} (hn : 0 < n) {t : ℝ} (ht : 0 < t)
    (z : Fin n → ℂ) :
    Integrable (fun s : ℝ => heatKernel n t ⟨z, s⟩) volume := by
  obtain ⟨C, _, hC⟩ := heatKernel_bound n hn
  let α : ℝ := (Real.pi / 96) / t
  have hα : 0 < α := div_pos (by positivity) ht
  have hIoi : IntegrableOn (fun s : ℝ => Real.exp (-α * s)) (Ioi 0) volume :=
    integrableOn_exp_mul_Ioi (by linarith) 0
  have hIic : IntegrableOn (fun s : ℝ => Real.exp (α * s)) (Iic 0) volume :=
    integrableOn_exp_mul_Iic hα 0
  have hint_abs : Integrable (fun s : ℝ => Real.exp (-α * |s|)) volume := by
    rw [← integrableOn_univ, (Iic_union_Ioi (a := (0 : ℝ))).symm]
    refine IntegrableOn.union ?_ ?_
    · refine hIic.congr_fun (fun x hx => ?_) measurableSet_Iic
      rw [abs_of_nonpos hx]; ring_nf
    · refine hIoi.congr_fun (fun x hx => ?_) measurableSet_Ioi
      rw [abs_of_pos hx]
  have hcont : Continuous (fun s : ℝ => heatKernel n t ⟨z, s⟩) :=
    (continuous_heatKernel hn ht).comp
      (continuous_induced_rng.mpr (continuous_const.prodMk continuous_id))
  refine (hint_abs.const_mul (C * t ^ (-(n + 1 : ℤ)))).mono' hcont.aestronglyMeasurable
    (.of_forall fun s => ?_)
  have hb := hC ht ⟨z, s⟩
  have hle : Real.exp (-(Real.pi / 96) * (heisenbergNormSq z + |s|) / t) ≤
      Real.exp (-α * |s|) := by
    refine Real.exp_le_exp.mpr ?_
    have hz := heisenbergNormSq_nonneg z
    have hmul : (Real.pi / 96) * |s| ≤ (Real.pi / 96) * (heisenbergNormSq z + |s|) := by
      nlinarith [Real.pi_pos]
    have hdiv := div_le_div_of_nonneg_right hmul ht.le
    have hlhs : -(Real.pi / 96) * (heisenbergNormSq z + |s|) / t =
        -((Real.pi / 96) * (heisenbergNormSq z + |s|) / t) := by ring
    have hrhs : -α * |s| = -((Real.pi / 96) * |s| / t) := by dsimp only [α]; ring
    linarith
  calc ‖heatKernel n t ⟨z, s⟩‖
      = |heatKernel n t ⟨z, s⟩| := Real.norm_eq_abs _
    _ ≤ C * t ^ (-(n + 1 : ℤ)) * Real.exp (-(Real.pi / 96) * (heisenbergNormSq z + |s|) / t) :=
        hb
    _ ≤ C * t ^ (-(n + 1 : ℤ)) * Real.exp (-α * |s|) := by
        gcongr

private lemma integral_heatKernel_slice {n : ℕ} (hn : 0 < n) {t : ℝ} (ht : 0 < t)
    (z : Fin n → ℂ) :
    ∫ s : ℝ, heatKernel n t ⟨z, s⟩ =
      (4 * Real.pi * t)⁻¹ ^ n * Real.exp (-(1 / (4 * t)) * heisenbergNormSq z) := by
  have h0 := centralFourier_heatKernel_zero hn ht z
  have hcf : centralFourier (fun p => (heatKernel n t p : ℂ)) 0 z =
      ((∫ s : ℝ, heatKernel n t ⟨z, s⟩ : ℝ) : ℂ) := by
    rw [centralFourier_def]
    simp only [mul_zero, Complex.exp_zero, mul_one]
    exact integral_ofReal
  rw [hcf] at h0
  have hre := congrArg Complex.re h0
  rw [Complex.ofReal_re] at hre
  have heq : (4 * Real.pi * t : ℂ)⁻¹ ^ n *
      Complex.exp (-(1 / (4 * t) : ℂ) * (heisenbergNormSq z : ℂ)) =
      (((4 * Real.pi * t)⁻¹ ^ n *
        Real.exp (-(1 / (4 * t)) * heisenbergNormSq z) : ℝ) : ℂ) := by
    have hexp_arg : -(1 / (4 * (t : ℂ))) * (heisenbergNormSq z : ℂ) =
        ((-(1 / (4 * t)) * heisenbergNormSq z : ℝ) : ℂ) := by
      push_cast; ring
    rw [hexp_arg, ← Complex.ofReal_exp]
    push_cast
    ring
  rw [heq, Complex.ofReal_re] at hre
  exact hre

/-! ### 3. Main Theorems on the Heisenberg Group (Theorems 1.1 and 1.2) -/

/-- **Theorem 1.1** (`main.tex:121-123`): If $f \in L^2(H^n)$ ($n \ge 1$) satisfies
$|f * p_t(z, s)| \le C_t p_{t'}(z, s)$ with $0 < t' < t / 2$, then $f = 0$ almost everywhere
on $H^n$. -/
theorem theorem_1_1 {n : ℕ} (hn : 0 < n) {t t' C_t : ℝ} (ht' : 0 < t') (htt' : t' < t / 2)
    {f : HeisenbergGroup n → ℂ} (hf_l2 : MemLp f 2 volume)
    (hbound : ∀ p : HeisenbergGroup n,
      ‖heisenbergConv f (fun q => (heatKernel n t q : ℂ)) p‖ ≤ C_t * heatKernel n t' p) :
    f =ᵐ[volume] 0 := by
  have ht : 0 < t := by linarith
  let pt : HeisenbergGroup n → ℂ := fun q => (heatKernel n t q : ℂ)
  let u : HeisenbergGroup n → ℂ := heisenbergConv f pt
  have hpt_int : Integrable pt volume := heatKernel_integrable hn ht
  have hu_l2 : MemLp u 2 volume := (heisenbergConv_memLp_two hf_l2 hpt_int).1
  have hu_meas : AEStronglyMeasurable u volume := hu_l2.aestronglyMeasurable
  have hC0 : 0 ≤ C_t := by
    have h1 := (norm_nonneg (u 1)).trans (hbound 1)
    have hp1 := heatKernel_one_pos hn ht'
    by_contra hneg
    have hlt : C_t < 0 := lt_of_not_ge hneg
    linarith [mul_neg_of_neg_of_pos hlt hp1]
  rcases hC0.eq_or_lt with rfl | hC_pos
  · have hu0 : u =ᵐ[volume] 0 := .of_forall fun p => by
      have hp := hbound p
      rw [zero_mul] at hp
      exact norm_eq_zero.mp (le_antisymm hp (norm_nonneg _))
    exact ae_zero_of_conv_heatKernel hn ht hf_l2 hu0
  · obtain ⟨C_hk, _, hhk_bound⟩ := heatKernel_bound n hn
    let a_exp : ℝ := (Real.pi / 96) / t'
    let C_exp : ℝ := C_t * (C_hk * t' ^ (-(n + 1 : ℤ)))
    have ha_exp : 0 < a_exp := div_pos (by positivity) ht'
    have hu_exp : ∀ p : HeisenbergGroup n,
        ‖u p‖ ≤ C_exp * Real.exp (-a_exp * (heisenbergNormSq p.z + |p.s|)) := fun p => by
      have hp_nn : 0 ≤ heatKernel n t' p := by
        have hp := (norm_nonneg (u p)).trans (hbound p)
        exact nonneg_of_mul_nonneg_right hp hC_pos
      calc ‖u p‖
          ≤ C_t * heatKernel n t' p := hbound p
        _ = C_t * |heatKernel n t' p| := by rw [abs_of_nonneg hp_nn]
        _ ≤ C_t * (C_hk * t' ^ (-(n + 1 : ℤ)) *
              Real.exp (-(Real.pi / 96) * (heisenbergNormSq p.z + |p.s|) / t')) :=
            mul_le_mul_of_nonneg_left (hhk_bound ht' p) hC_pos.le
        _ = C_exp * Real.exp (-a_exp * (heisenbergNormSq p.z + |p.s|)) := by
            dsimp only [C_exp, a_exp]; ring_nf
    have hu_int : Integrable u volume := integrable_exp_decay_heisenberg hu_meas ha_exp hu_exp
    have hM : 2 < t / t' := by
      rw [lt_div_iff₀ ht']
      linarith
    obtain ⟨δ, hδ, hδ_lt⟩ := exists_delta_exp_add_lt ht hM
    have hfac := l2_conv_factorization hf_l2 hpt_int hu_int
    have hcf_zero : ∀ᵐ lam : ℝ, lam ∈ Ioo 0 (2 * δ) →
        centralFourier u (lam : ℂ) =ᵐ[volume] 0 := by
      filter_upwards [hfac] with lam ⟨hlam_ne, F_lam, hF_hs, hcomp⟩ hlam_mem
      have hlam_pos : 0 < lam := hlam_mem.1
      have hlam_lt : lam < 2 * δ := hlam_mem.2
      let a_lam : ℝ := 1 / (4 * t' * lam)
      let C_lam : ℝ := C_t * (4 * Real.pi * t')⁻¹ ^ n
      have ha_lam : 0 < a_lam := by positivity
      have hg_meas : AEStronglyMeasurable (centralFourier u (lam : ℂ)) volume :=
        (centralFourier_integrable hu_int lam).1.aestronglyMeasurable
      have hg_bd (z : Fin n → ℂ) :
          ‖centralFourier u (lam : ℂ) z‖ ≤
            C_lam * Real.exp (-a_lam * lam * heisenbergNormSq z) := by
        have hre_eq : -a_lam * lam * heisenbergNormSq z = -(1 / (4 * t')) * heisenbergNormSq z := by
          dsimp only [a_lam]
          field_simp [hlam_pos.ne']
        rw [hre_eq]
        rw [centralFourier_def]
        calc ‖∫ s : ℝ, u ⟨z, s⟩ * Complex.exp (Complex.I * (s : ℂ) * (lam : ℂ))‖
            ≤ ∫ s : ℝ, ‖u ⟨z, s⟩ * Complex.exp (Complex.I * (s : ℂ) * (lam : ℂ))‖ :=
              norm_integral_le_integral_norm _
          _ ≤ ∫ s : ℝ, C_t * heatKernel n t' ⟨z, s⟩ := by
              refine integral_mono_of_nonneg (.of_forall fun _ => norm_nonneg _)
                ((heatKernel_slice_integrable hn ht' z).const_mul C_t) (.of_forall fun s => ?_)
              dsimp only
              rw [norm_mul]
              have hexp1 : ‖Complex.exp (Complex.I * (s : ℂ) * (lam : ℂ))‖ = 1 := by
                have harg : Complex.I * (s : ℂ) * (lam : ℂ) =
                    ((s * lam : ℝ) : ℂ) * Complex.I := by
                  push_cast; ring
                rw [harg, Complex.norm_exp_ofReal_mul_I]
              rw [hexp1, mul_one]
              exact hbound ⟨z, s⟩
          _ = C_t * ∫ s : ℝ, heatKernel n t' ⟨z, s⟩ := integral_const_mul _ _
          _ = C_lam * Real.exp (-(1 / (4 * t')) * heisenbergNormSq z) := by
              rw [integral_heatKernel_slice hn ht' z]
              dsimp only [C_lam]
              ring
      have hhs : IsHilbertSchmidtExpWeighted n lam t
          (weylTransform n lam (centralFourier u (lam : ℂ))) := by
        refine ⟨F_lam, hF_hs, fun α => ?_⟩
        have hgf_u : groupFourierTransform n u lam =
            weylTransform n lam (centralFourier u (lam : ℂ)) :=
          groupFourierTransform_eq_weylTransform_centralFourier hu_int lam
        have hgf_pt : groupFourierTransform n pt lam = expNegTHarmite n lam t := by
          rw [groupFourierTransform_eq_weylTransform_centralFourier hpt_int lam]
          have hcf_pt : centralFourier pt (lam : ℂ) = heatKernelCentral n t lam := by
            ext1 z; exact centralFourier_heatKernel hn ht lam z
          rw [hcf_pt, weylTransform_heatKernelCentral ht hlam_ne]
        have hev := congrFun (congrArg DFunLike.coe hcomp) (hermiteFunLp n |lam| α)
        change groupFourierTransform n u lam (hermiteFunLp n |lam| α) =
          F_lam (groupFourierTransform n pt lam (hermiteFunLp n |lam| α)) at hev
        rw [hgf_u, hgf_pt, expNegTHarmite_hermiteFunLp hlam_ne ht.le α, map_smul] at hev
        rw [hev, smul_smul, ← Complex.ofReal_mul, ← Real.exp_add]
        have harg : t * ((2 * multiIndexLen α + n : ℕ) : ℝ) * |lam| +
            (-t * ((2 * multiIndexLen α + n : ℕ) : ℝ) * |lam|) = 0 := by ring
        rw [harg, Real.exp_zero, Complex.ofReal_one, one_smul]
      have hab_lam : 1 / 4 < a_lam * Real.tanh (t * lam / 2) := by
        have htanh := div_exp_add_lt_tanh ht hδ (half_pos (mul_pos ht hlam_pos))
          (by nlinarith)
        have hdiv : t' * lam < (t * lam) / (Real.exp (t * δ) + Real.exp (-t * δ)) := by
          have hpos_den : 0 < Real.exp (t * δ) + Real.exp (-t * δ) := by positivity
          rw [lt_div_iff₀ hpos_den]
          have h1 : t' * (Real.exp (t * δ) + Real.exp (-t * δ)) < t := by
            have := (lt_div_iff₀ ht').mp hδ_lt
            linarith
          nlinarith
        have hmain : t' * lam < Real.tanh (t * lam / 2) := by
          refine hdiv.trans ?_
          simpa only [show 2 * (t * lam / 2) = t * lam by ring] using htanh
        have hmul := mul_lt_mul_of_pos_left hmain ha_lam
        have hlhs : a_lam * (t' * lam) = 1 / 4 := by
          dsimp only [a_lam]
          field_simp [ht'.ne', hlam_pos.ne']
        rwa [hlhs] at hmul
      exact theorem_2_1 hn hlam_pos hg_meas ha_lam ht hab_lam hg_bd hhs
    have hu0 : u =ᵐ[volume] 0 :=
      ae_zero_of_exp_decay_of_centralFourier_ae_interval_zero hu_meas ha_exp hδ hu_exp hcf_zero
    exact ae_zero_of_conv_heatKernel hn ht hf_l2 hu0

/-- **Theorem 1.2** (`main.tex:137-141`): If $f$ is measurable on $H^n$ ($n \ge 1$) with
$|f(z, s)| \le C e^{-a(|z|^2 + |s|)}$ for some $a > 0$, and $\widehat{f}(\lambda) e^{b H(\lambda)}$
is Hilbert–Schmidt for every $\lambda \neq 0$ for some $b > 0$ with $a b > 1/2$, then
$f = 0$ almost everywhere on $H^n$. -/
theorem theorem_1_2 {n : ℕ} (hn : 0 < n) {f : HeisenbergGroup n → ℂ}
    (hf_meas : AEStronglyMeasurable f volume) {a b C : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hab : 1 / 2 < a * b)
    (hf : ∀ p : HeisenbergGroup n,
      ‖f p‖ ≤ C * Real.exp (-a * (heisenbergNormSq p.z + |p.s|)))
    (hs : ∀ lam : ℝ, lam ≠ 0 →
      IsHilbertSchmidtExpWeighted n lam b (groupFourierTransform n f lam)) :
    f =ᵐ[volume] 0 := by
  have hf_int : Integrable f volume := integrable_exp_decay_heisenberg hf_meas ha hf
  have hM : 2 < 4 * a * b := by linarith
  obtain ⟨δ, hδ, hδ_lt⟩ := exists_delta_exp_add_lt hb hM
  have hcf_zero : ∀ᵐ lam : ℝ, lam ∈ Ioo 0 (2 * δ) →
      centralFourier f (lam : ℂ) =ᵐ[volume] 0 := by
    refine .of_forall fun lam hlam_mem => ?_
    have hlam_pos : 0 < lam := hlam_mem.1
    have hlam_lt : lam < 2 * δ := hlam_mem.2
    have hlam_ne : lam ≠ 0 := hlam_pos.ne'
    let a_lam : ℝ := a / lam
    let C_lam : ℝ := C * (2 / a)
    have ha_lam : 0 < a_lam := div_pos ha hlam_pos
    have hg_meas : AEStronglyMeasurable (centralFourier f (lam : ℂ)) volume :=
      (centralFourier_integrable hf_int lam).1.aestronglyMeasurable
    have hg_bd (z : Fin n → ℂ) :
        ‖centralFourier f (lam : ℂ) z‖ ≤
          C_lam * Real.exp (-a_lam * lam * heisenbergNormSq z) := by
      have him : |(lam : ℂ).im| < a := by simpa using ha
      have hnb := centralFourier_norm_le ha hf him z
      simp only [Complex.ofReal_im, abs_zero, sub_zero] at hnb
      have ha_eq : -a_lam * lam = -a := by
        dsimp only [a_lam]
        field_simp [hlam_pos.ne']
      rwa [ha_eq]
    have hhs : IsHilbertSchmidtExpWeighted n lam b
        (weylTransform n lam (centralFourier f (lam : ℂ))) := by
      rw [← groupFourierTransform_eq_weylTransform_centralFourier hf_int lam]
      exact hs lam hlam_ne
    have hab_lam : 1 / 4 < a_lam * Real.tanh (b * lam / 2) := by
      have htanh := div_exp_add_lt_tanh hb hδ (half_pos (mul_pos hb hlam_pos)) (by nlinarith)
      have hdiv : lam / (4 * a) < (b * lam) / (Real.exp (b * δ) + Real.exp (-b * δ)) := by
        have hpos_den : 0 < Real.exp (b * δ) + Real.exp (-b * δ) := by positivity
        have h4a : 0 < 4 * a := by positivity
        rw [div_lt_div_iff₀ h4a hpos_den]
        calc lam * (Real.exp (b * δ) + Real.exp (-b * δ))
            < lam * (4 * a * b) := mul_lt_mul_of_pos_left hδ_lt hlam_pos
          _ = b * lam * (4 * a) := by ring
      have hmain : lam / (4 * a) < Real.tanh (b * lam / 2) := by
        refine hdiv.trans ?_
        simpa only [show 2 * (b * lam / 2) = b * lam by ring] using htanh
      have hmul := mul_lt_mul_of_pos_left hmain ha_lam
      have hlhs : a_lam * (lam / (4 * a)) = 1 / 4 := by
        dsimp only [a_lam]
        field_simp [ha.ne', hlam_pos.ne']
      rwa [hlhs] at hmul
    exact theorem_2_1 hn hlam_pos hg_meas ha_lam hb hab_lam hg_bd hhs
  exact ae_zero_of_exp_decay_of_centralFourier_ae_interval_zero hf_meas ha hδ hf hcf_zero

end Papers.thangavelu_hardys_theorem_heisenberg_group_2001

end
