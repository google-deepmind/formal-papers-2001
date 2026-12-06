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
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Papers.thangavelu_hardys_theorem_heisenberg_group_2001.HeatKernel
import Papers.thangavelu_hardys_theorem_heisenberg_group_2001.HeatKernelWeyl
import Papers.thangavelu_hardys_theorem_heisenberg_group_2001.HermiteFunctions
import Papers.thangavelu_hardys_theorem_heisenberg_group_2001.SchrodingerRep
import Papers.thangavelu_hardys_theorem_heisenberg_group_2001.WeylPlancherel

/-!
# Convolution, Central Fourier Transform, and Heisenberg Plancherel Theorem

This module develops the $L^1$/$L^2$ harmonic analysis on the Heisenberg group needed for Theorems
1.1, 1.2, and 1.3 (`main.tex:121-167`, `main.tex:215-312`):

* **Group convolution bounds**: $L^1 * L^1 \to L^1$ (`heisenbergConv_integrable`) and
  $L^2 * L^1 \to L^2$ (`heisenbergConv_memLp_two`, `heisenbergConv_sub_ae`).
* **Central and group Fourier transforms**: `centralFourier_integrable`, `centralFourier_norm_le`,
  `groupFourierTransform_eq_weylTransform_centralFourier`, `groupFourierTransform_heisenbergConv`,
  `groupFourierTransform_sub`, `groupFourierTransform_ae_eq`, `groupFourierTransform_zero`.
* **Heisenberg Plancherel theorem (`heisenberg_plancherel`)**:
  $$\int_{\mathbb{R}} |\lambda|^n \|\widehat{h}(\lambda)\|_{\mathrm{HS}}^2 \, d\lambda
    = (2\pi)^{n+1} \int_{H^n} |h(p)|^2 \, dp$$
  for $h \in L^1(H^n) \cap L^2(H^n)$, together with a.e. Hilbert–Schmidt membership
  `ae_isHilbertSchmidt_groupFourierTransform`.
-/

public section

noncomputable section

open MeasureTheory Complex Real Set Filter Topology
open scoped ENNReal FourierTransform InnerProductSpace ComplexInnerProductSpace

namespace Papers.thangavelu_hardys_theorem_heisenberg_group_2001

private lemma heisenbergNormSq_eq {n : ℕ} (z : Fin n → ℂ) :
    heisenbergNormSq z = ∑ j : Fin n, ‖z j‖ ^ 2 := rfl

private lemma heisenbergConv_eq {n : ℕ} (f g : HeisenbergGroup n → ℂ) (p : HeisenbergGroup n) :
    heisenbergConv f g p = ∫ q : HeisenbergGroup n, f (p * q⁻¹) * g q := rfl

private lemma centralFourier_eq {n : ℕ} (g : HeisenbergGroup n → ℂ) (lam : ℂ) (z : Fin n → ℂ) :
    centralFourier g lam z = ∫ s : ℝ, g ⟨z, s⟩ * Complex.exp (Complex.I * (s : ℂ) * lam) := rfl

private lemma heisenberg_sigmaFinite (n : ℕ) :
    SigmaFinite (volume : Measure (HeisenbergGroup n)) :=
  (HeisenbergGroup.measurePreserving_equivProd n).sigmaFinite

/-! ### 1. Shear Equivalence and $L^1$/$L^2$ Convolution on $H^n$ -/

private def shearConvEquiv (n : ℕ) :
    HeisenbergGroup n × HeisenbergGroup n ≃ᵐ HeisenbergGroup n × HeisenbergGroup n where
  toFun pq := (pq.1 * pq.2⁻¹, pq.2)
  invFun uq := (uq.1 * uq.2, uq.2)
  left_inv pq := by ext <;> simp
  right_inv uq := by ext <;> simp
  measurable_toFun :=
    (continuous_fst.mul continuous_snd.inv).measurable.prodMk measurable_snd
  measurable_invFun :=
    (continuous_fst.mul continuous_snd).measurable.prodMk measurable_snd

private lemma measurePreserving_shearConvEquiv (n : ℕ) :
    MeasurePreserving (shearConvEquiv n)
      ((volume : Measure (HeisenbergGroup n)).prod volume)
      ((volume : Measure (HeisenbergGroup n)).prod volume) := by
  have := heisenberg_sigmaFinite n
  refine ⟨(shearConvEquiv n).measurable, ?_⟩
  ext s hs
  rw [Measure.map_apply (shearConvEquiv n).measurable hs]
  rw [← lintegral_indicator_one (hs.preimage (shearConvEquiv n).measurable),
    ← lintegral_indicator_one hs]
  have h1 : ∫⁻ pq : HeisenbergGroup n × HeisenbergGroup n,
      ((shearConvEquiv n) ⁻¹' s).indicator 1 pq ∂(volume.prod volume) =
      ∫⁻ q : HeisenbergGroup n, ∫⁻ p : HeisenbergGroup n,
        s.indicator 1 (p * q⁻¹, q) ∂volume ∂volume := by
    rw [lintegral_prod_symm _
      (Measurable.aemeasurable
        (measurable_one.indicator (hs.preimage (shearConvEquiv n).measurable)))]
    refine lintegral_congr fun q => lintegral_congr fun p => ?_
    have hmem : (p, q) ∈ shearConvEquiv n ⁻¹' s ↔ (p * q⁻¹, q) ∈ s := by
      rw [Set.mem_preimage]; rfl
    let _ := Classical.propDecidable
    simp only [Set.indicator_apply, hmem, Pi.one_apply]
  have h2 : ∀ q : HeisenbergGroup n,
      ∫⁻ p : HeisenbergGroup n, s.indicator 1 (p * q⁻¹, q) ∂volume =
        ∫⁻ u : HeisenbergGroup n, s.indicator 1 (u, q) ∂volume := fun q => by
    have hmp := measurePreserving_heisenberg_mul_right (n := n) q⁻¹
    have hm : Measurable (fun u : HeisenbergGroup n => s.indicator 1 (u, q)) :=
      ((measurable_const (a := (1 : ℝ≥0∞))).indicator hs).comp
        (measurable_id.prodMk (measurable_const (a := q)))
    exact hmp.lintegral_comp hm
  rw [h1]
  simp_rw [h2]
  exact (lintegral_prod_symm _ (Measurable.aemeasurable (measurable_one.indicator hs))).symm

theorem heisenbergConv_integrable {n : ℕ} {f g : HeisenbergGroup n → ℂ}
    (hf : Integrable f volume) (hg : Integrable g volume) :
    Integrable (heisenbergConv f g) volume ∧
      (∀ᵐ p : HeisenbergGroup n, Integrable (fun q => f (p * q⁻¹) * g q) volume) ∧
      ∫ p : HeisenbergGroup n, ‖heisenbergConv f g p‖ ≤
        (∫ p : HeisenbergGroup n, ‖f p‖) * (∫ q : HeisenbergGroup n, ‖g q‖) := by
  have := heisenberg_sigmaFinite n
  have hprod : Integrable (fun uq : HeisenbergGroup n × HeisenbergGroup n => f uq.1 * g uq.2)
      (volume.prod volume) := hf.mul_prod hg
  have hcomp : Integrable
      (fun pq : HeisenbergGroup n × HeisenbergGroup n => f (pq.1 * pq.2⁻¹) * g pq.2)
      (volume.prod volume) :=
    ((measurePreserving_shearConvEquiv n).integrable_comp_emb
      (shearConvEquiv n).measurableEmbedding).mpr hprod
  have hconv_eq : heisenbergConv f g = fun p => ∫ q : HeisenbergGroup n, f (p * q⁻¹) * g q :=
    funext (heisenbergConv_eq f g)
  have hconv : Integrable (heisenbergConv f g) volume := by
    rw [hconv_eq]
    exact hcomp.integral_prod_left
  have hae : ∀ᵐ p : HeisenbergGroup n, Integrable (fun q => f (p * q⁻¹) * g q) volume :=
    ((integrable_prod_iff hcomp.aestronglyMeasurable).mp hcomp).1
  have hbound : ∫ p : HeisenbergGroup n, ‖heisenbergConv f g p‖ ≤
      (∫ p : HeisenbergGroup n, ‖f p‖) * (∫ q : HeisenbergGroup n, ‖g q‖) := by
    calc ∫ p : HeisenbergGroup n, ‖heisenbergConv f g p‖
        ≤ ∫ p : HeisenbergGroup n, ∫ q : HeisenbergGroup n, ‖f (p * q⁻¹) * g q‖ := by
          refine integral_mono hconv.norm hcomp.norm.integral_prod_left fun p => ?_
          rw [heisenbergConv_eq]
          exact norm_integral_le_integral_norm _
      _ = ∫ pq : HeisenbergGroup n × HeisenbergGroup n, ‖f (pq.1 * pq.2⁻¹) * g pq.2‖ :=
          (integral_prod _ hcomp.norm).symm
      _ = ∫ uq : HeisenbergGroup n × HeisenbergGroup n, ‖f uq.1 * g uq.2‖ :=
          (measurePreserving_shearConvEquiv n).integral_comp'
            (g := fun uq : HeisenbergGroup n × HeisenbergGroup n => ‖f uq.1 * g uq.2‖)
      _ = (∫ p : HeisenbergGroup n, ‖f p‖) * (∫ q : HeisenbergGroup n, ‖g q‖) := by
          simp_rw [norm_mul]
          exact integral_prod_mul (fun p => ‖f p‖) (fun q => ‖g q‖)
  exact ⟨hconv, hae, hbound⟩

theorem heisenbergConv_memLp_two {n : ℕ} {f g : HeisenbergGroup n → ℂ}
    (hf : MemLp f 2 volume) (hg : Integrable g volume) :
    MemLp (heisenbergConv f g) 2 volume ∧
      (∀ᵐ p : HeisenbergGroup n, Integrable (fun q => f (p * q⁻¹) * g q) volume) ∧
      ∫ p : HeisenbergGroup n, ‖heisenbergConv f g p‖ ^ 2 ≤
        (∫ q : HeisenbergGroup n, ‖g q‖) ^ 2 * ∫ p : HeisenbergGroup n, ‖f p‖ ^ 2 := by
  have := heisenberg_sigmaFinite n
  have hprod_meas : AEStronglyMeasurable
      (fun uq : HeisenbergGroup n × HeisenbergGroup n => f uq.1 * g uq.2)
      (volume.prod volume) :=
    hf.aestronglyMeasurable.comp_fst.mul hg.aestronglyMeasurable.comp_snd
  have hcomp_meas : AEStronglyMeasurable
      (fun pq : HeisenbergGroup n × HeisenbergGroup n => f (pq.1 * pq.2⁻¹) * g pq.2)
      (volume.prod volume) :=
    hprod_meas.comp_measurePreserving (measurePreserving_shearConvEquiv n)
  have hconv_meas : AEStronglyMeasurable (heisenbergConv f g) volume := by
    have hconv_eq : heisenbergConv f g = fun p => ∫ q : HeisenbergGroup n, f (p * q⁻¹) * g q :=
      funext (heisenbergConv_eq f g)
    rw [hconv_eq]
    exact hcomp_meas.integral_prod_right'
  have hcs_pt (p : HeisenbergGroup n) :
      (∫⁻ q : HeisenbergGroup n, ‖f (p * q⁻¹) * g q‖ₑ) ^ 2 ≤
        (∫⁻ q : HeisenbergGroup n, ‖f (p * q⁻¹)‖ₑ ^ 2 * ‖g q‖ₑ) *
          ∫⁻ q : HeisenbergGroup n, ‖g q‖ₑ := by
    have hmul : (fun q => ‖f (p * q⁻¹) * g q‖ₑ) =
        fun q => (‖f (p * q⁻¹)‖ₑ * ‖g q‖ₑ ^ (1 / 2 : ℝ)) * (‖g q‖ₑ ^ (1 / 2 : ℝ)) := by
      ext q
      rw [eNorm_mul, mul_assoc, ← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]
      norm_num
    rw [hmul]
    have hm1 : AEMeasurable (fun q => ‖f (p * q⁻¹)‖ₑ * ‖g q‖ₑ ^ (1 / 2 : ℝ)) volume := by
      have hm_f : AEMeasurable (fun q => f (p * q⁻¹)) volume := by
        have : (fun q => f (p * q⁻¹)) = f ∘ (fun q => p * q) ∘ (fun q => q⁻¹) := by ext q; simp
        rw [this]
        have hqmp :=
          (measurePreserving_heisenberg_mul_left p).quasiMeasurePreserving.comp
            (measurePreserving_heisenberg_inv n).quasiMeasurePreserving
        exact hf.aestronglyMeasurable.aemeasurable.comp_quasiMeasurePreserving hqmp
      exact hm_f.eNorm.mul (hg.aestronglyMeasurable.aemeasurable.eNorm.pow_const _)
    have hm2 : AEMeasurable (fun q => ‖g q‖ₑ ^ (1 / 2 : ℝ)) volume :=
      hg.aestronglyMeasurable.aemeasurable.eNorm.pow_const _
    have hconj : (2 : ℝ).HolderConjugate 2 := by constructor <;> norm_num
    have hholder := ENNReal.lintegral_mul_le_Lp_mul_Lq volume hconj hm1 hm2
    have hsq1 : (fun q => (‖f (p * q⁻¹)‖ₑ * ‖g q‖ₑ ^ (1 / 2 : ℝ)) ^ (2 : ℝ)) =
        fun q => ‖f (p * q⁻¹)‖ₑ ^ 2 * ‖g q‖ₑ := by
      ext q
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul]
      norm_num
    have hsq2 : (fun q => (‖g q‖ₑ ^ (1 / 2 : ℝ)) ^ (2 : ℝ)) = fun q => ‖g q‖ₑ := by
      ext q; rw [← ENNReal.rpow_mul]; norm_num
    rw [hsq1, hsq2] at hholder
    have hpow := ENNReal.rpow_le_rpow hholder (by norm_num : (0 : ℝ) ≤ 2)
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
      at hpow
    norm_num at hpow
    exact hpow
  have hf_lt : ∫⁻ u : HeisenbergGroup n, ‖f u‖ₑ ^ 2 < ⊤ := by
    have hsq := (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf
    have heq : (fun u : HeisenbergGroup n => ‖f u‖ₑ ^ 2) = fun u => ‖‖f u‖ ^ 2‖ₑ := by
      ext u; rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (sq_nonneg _), ENNReal.ofReal_pow
        (norm_nonneg _), ofReal_norm]
    rw [heq]
    exact hsq.hasFiniteIntegral
  have htonelli :
      ∫⁻ p : HeisenbergGroup n, ∫⁻ q : HeisenbergGroup n, ‖f (p * q⁻¹)‖ₑ ^ 2 * ‖g q‖ₑ =
        (∫⁻ q : HeisenbergGroup n, ‖g q‖ₑ) * ∫⁻ u : HeisenbergGroup n, ‖f u‖ₑ ^ 2 := by
    have hm_f : AEStronglyMeasurable
        (fun pq : HeisenbergGroup n × HeisenbergGroup n => f (pq.1 * pq.2⁻¹))
        (volume.prod volume) := by
      change AEStronglyMeasurable
        ((fun uq : HeisenbergGroup n × HeisenbergGroup n => f uq.1) ∘ shearConvEquiv n)
        (volume.prod volume)
      exact hf.aestronglyMeasurable.comp_fst.comp_measurePreserving
        (measurePreserving_shearConvEquiv n)
    have hm_prod : AEMeasurable
        (fun uq : HeisenbergGroup n × HeisenbergGroup n => ‖f uq.1‖ₑ ^ 2 * ‖g uq.2‖ₑ)
        (volume.prod volume) :=
      ((hf.aestronglyMeasurable.comp_fst.aemeasurable.eNorm.pow_const (2 : ℝ)).mul
        hg.aestronglyMeasurable.comp_snd.aemeasurable.eNorm).congr
        (by filter_upwards with uq; simp)
    have hm : AEMeasurable
        (fun pq : HeisenbergGroup n × HeisenbergGroup n => ‖f (pq.1 * pq.2⁻¹)‖ₑ ^ 2 * ‖g pq.2‖ₑ)
        (volume.prod volume) :=
      ((hm_f.aemeasurable.eNorm.pow_const (2 : ℝ)).mul
        hg.aestronglyMeasurable.comp_snd.aemeasurable.eNorm).congr
        (by filter_upwards with pq; simp)
    have hlp := lintegral_prod
      (fun pq : HeisenbergGroup n × HeisenbergGroup n => ‖f (pq.1 * pq.2⁻¹)‖ₑ ^ 2 * ‖g pq.2‖ₑ) hm
    have hmp := (measurePreserving_shearConvEquiv n).lintegral_comp_emb
      (shearConvEquiv n).measurableEmbedding
      (fun uq : HeisenbergGroup n × HeisenbergGroup n => ‖f uq.1‖ₑ ^ 2 * ‖g uq.2‖ₑ)
    change (∫⁻ pq, ‖f (pq.1 * pq.2⁻¹)‖ₑ ^ 2 * ‖g pq.2‖ₑ ∂volume.prod volume) = _ at hmp
    rw [← hlp, hmp, lintegral_prod_symm _ hm_prod]
    have hmul_const : ∀ q : HeisenbergGroup n,
        ∫⁻ u : HeisenbergGroup n, ‖f u‖ₑ ^ 2 * ‖g q‖ₑ =
          (∫⁻ u : HeisenbergGroup n, ‖f u‖ₑ ^ 2) * ‖g q‖ₑ := fun q =>
      lintegral_mul_const' ‖g q‖ₑ (fun u : HeisenbergGroup n => ‖f u‖ₑ ^ 2)
        ENNReal.coe_ne_top
    simp_rw [hmul_const]
    rw [lintegral_const_mul' _ _ hf_lt.ne, mul_comm]
  have hg_lt : ∫⁻ q : HeisenbergGroup n, ‖g q‖ₑ < ⊤ := hg.hasFiniteIntegral
  have hconv_enorm :
      ∫⁻ p : HeisenbergGroup n, ‖heisenbergConv f g p‖ₑ ^ 2 ≤
        (∫⁻ q : HeisenbergGroup n, ‖g q‖ₑ) ^ 2 * ∫⁻ u : HeisenbergGroup n, ‖f u‖ₑ ^ 2 := by
    calc ∫⁻ p, ‖heisenbergConv f g p‖ₑ ^ 2
        ≤ ∫⁻ p, (∫⁻ q, ‖f (p * q⁻¹) * g q‖ₑ) ^ 2 := by
          refine lintegral_mono fun p => pow_le_pow_left' ?_ 2
          rw [heisenbergConv_eq]
          exact eNorm_integral_le_lintegral_eNorm _
      _ ≤ ∫⁻ p, (∫⁻ q, ‖f (p * q⁻¹)‖ₑ ^ 2 * ‖g q‖ₑ) * ∫⁻ q, ‖g q‖ₑ :=
          lintegral_mono hcs_pt
      _ = (∫⁻ p, ∫⁻ q, ‖f (p * q⁻¹)‖ₑ ^ 2 * ‖g q‖ₑ) * ∫⁻ q, ‖g q‖ₑ :=
          lintegral_mul_const' _ _ hg_lt.ne
      _ = ((∫⁻ q, ‖g q‖ₑ) * ∫⁻ u, ‖f u‖ₑ ^ 2) * ∫⁻ q, ‖g q‖ₑ := by rw [htonelli]
      _ = (∫⁻ q, ‖g q‖ₑ) ^ 2 * ∫⁻ u, ‖f u‖ₑ ^ 2 := by ring
  have hconv_lt : ∫⁻ p : HeisenbergGroup n, ‖heisenbergConv f g p‖ₑ ^ 2 < ⊤ :=
    hconv_enorm.trans_lt (ENNReal.mul_lt_top (ENNReal.pow_lt_top hg_lt) hf_lt)
  have hconv_sq_int : Integrable (fun p : HeisenbergGroup n => ‖heisenbergConv f g p‖ ^ 2)
      volume := by
    refine ⟨hconv_meas.norm.pow 2, ?_⟩
    change ∫⁻ p : HeisenbergGroup n, ‖‖heisenbergConv f g p‖ ^ 2‖ₑ < ⊤
    have heq : (fun p : HeisenbergGroup n => ‖‖heisenbergConv f g p‖ ^ 2‖ₑ) =
        fun p => ‖heisenbergConv f g p‖ₑ ^ 2 := by
      ext p
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (sq_nonneg _), ENNReal.ofReal_pow
        (norm_nonneg _), ofReal_norm]
    rw [heq]
    exact hconv_lt
  have hmem : MemLp (heisenbergConv f g) 2 volume :=
    (memLp_two_iff_integrable_sq_norm hconv_meas).mpr hconv_sq_int
  have hae : ∀ᵐ p : HeisenbergGroup n, Integrable (fun q => f (p * q⁻¹) * g q) volume := by
    have hsq_lt : ∫⁻ p : HeisenbergGroup n,
        (∫⁻ q : HeisenbergGroup n, ‖f (p * q⁻¹) * g q‖ₑ) ^ 2 < ⊤ := by
      have hle : ∫⁻ p, (∫⁻ q, ‖f (p * q⁻¹) * g q‖ₑ) ^ 2 ≤
          (∫⁻ q, ‖g q‖ₑ) ^ 2 * ∫⁻ u, ‖f u‖ₑ ^ 2 := by
        calc ∫⁻ p, (∫⁻ q, ‖f (p * q⁻¹) * g q‖ₑ) ^ 2
            ≤ ∫⁻ p, (∫⁻ q, ‖f (p * q⁻¹)‖ₑ ^ 2 * ‖g q‖ₑ) * ∫⁻ q, ‖g q‖ₑ := lintegral_mono hcs_pt
          _ = (∫⁻ q, ‖g q‖ₑ) ^ 2 * ∫⁻ u, ‖f u‖ₑ ^ 2 := by
              rw [lintegral_mul_const' _ _ hg_lt.ne, htonelli]; ring
      exact hle.trans_lt (ENNReal.mul_lt_top (ENNReal.pow_lt_top hg_lt) hf_lt)
    have hae_fin : ∀ᵐ p, (∫⁻ q, ‖f (p * q⁻¹) * g q‖ₑ) ^ 2 < ⊤ := by
      refine ae_lt_top' ?_ hsq_lt.ne
      exact (hcomp_meas.eNorm.lintegral_prod_right').pow_const 2
    filter_upwards [hcomp_meas.prodMk_left, hae_fin] with p hmeas hfin
    refine ⟨hmeas, ?_⟩
    by_contra hnot
    have htop : (∫⁻ q, ‖f (p * q⁻¹) * g q‖ₑ) = ⊤ := top_le_iff.mp (not_lt.mp hnot)
    rw [htop] at hfin
    simp at hfin
  have hreal : ∫ p : HeisenbergGroup n, ‖heisenbergConv f g p‖ ^ 2 ≤
      (∫ q : HeisenbergGroup n, ‖g q‖) ^ 2 * ∫ p : HeisenbergGroup n, ‖f p‖ ^ 2 := by
    have hlhs : ∫ p, ‖heisenbergConv f g p‖ ^ 2 =
        (∫⁻ p, ‖heisenbergConv f g p‖ₑ ^ 2).toReal := by
      rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ => sq_nonneg _)
        hconv_sq_int.aestronglyMeasurable]
      congr 1
      refine lintegral_congr fun p => ?_
      rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    have hrf : ∫ p, ‖f p‖ ^ 2 = (∫⁻ p, ‖f p‖ₑ ^ 2).toReal := by
      have hint : Integrable (fun p => ‖f p‖ ^ 2) volume :=
        (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf
      rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ => sq_nonneg _)
        hint.aestronglyMeasurable]
      congr 1
      refine lintegral_congr fun p => ?_
      rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    have hrg : ∫ q, ‖g q‖ = (∫⁻ q, ‖g q‖ₑ).toReal := by
      rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ => norm_nonneg _)
        hg.norm.aestronglyMeasurable]
      congr 1
      exact lintegral_congr fun q => ofReal_norm (g q)
    rw [hlhs, hrf, hrg, ← ENNReal.toReal_pow, ← ENNReal.toReal_mul]
    exact ENNReal.toReal_mono
      (ENNReal.mul_ne_top (ENNReal.pow_ne_top hg_lt.ne) hf_lt.ne) hconv_enorm
  exact ⟨hmem, hae, hreal⟩

lemma heisenbergConv_sub_ae {n : ℕ} {f₁ f₂ g : HeisenbergGroup n → ℂ}
    (hf₁ : MemLp f₁ 2 volume) (hf₂ : MemLp f₂ 2 volume) (hg : Integrable g volume) :
    heisenbergConv (fun p => f₁ p - f₂ p) g =ᵐ[volume]
      fun p => heisenbergConv f₁ g p - heisenbergConv f₂ g p := by
  have hae₁ := (heisenbergConv_memLp_two hf₁ hg).2.1
  have hae₂ := (heisenbergConv_memLp_two hf₂ hg).2.1
  filter_upwards [hae₁, hae₂] with p h1 h2
  rw [heisenbergConv_eq, heisenbergConv_eq, heisenbergConv_eq, ← integral_sub h1 h2]
  refine integral_congr_ae (.of_forall fun q => ?_)
  dsimp only
  ring

/-! ### 2. Central Fourier Transform and Group Fourier Transform of Convolution -/

theorem centralFourier_integrable {n : ℕ} {f : HeisenbergGroup n → ℂ}
    (hf : Integrable f volume) (lam : ℝ) :
    Integrable (centralFourier f (lam : ℂ)) (volume : Measure (Fin n → ℂ)) ∧
      (∀ᵐ z : Fin n → ℂ,
        Integrable (fun s : ℝ => f ⟨z, s⟩ * Complex.exp (Complex.I * (s : ℂ) * (lam : ℂ)))
          volume) ∧
      ∫ z : Fin n → ℂ, ‖centralFourier f (lam : ℂ) z‖ ≤ ∫ p : HeisenbergGroup n, ‖f p‖ := by
  have := heisenberg_sigmaFinite n
  let F : (Fin n → ℂ) × ℝ → ℂ := fun zs =>
    f ((HeisenbergGroup.measurableEquivProd n).symm zs) *
      Complex.exp (Complex.I * (zs.2 : ℂ) * (lam : ℂ))
  have hf_prod : Integrable
      (fun zs : (Fin n → ℂ) × ℝ => f ((HeisenbergGroup.measurableEquivProd n).symm zs))
      (volume.prod volume) :=
    ((HeisenbergGroup.measurePreserving_equivProd_symm n).integrable_comp_emb
      (HeisenbergGroup.measurableEquivProd n).symm.measurableEmbedding).mpr hf
  have hF_meas : AEStronglyMeasurable F (volume.prod volume) := by
    refine hf_prod.aestronglyMeasurable.mul ?_
    have hcont : Continuous (fun zs : (Fin n → ℂ) × ℝ =>
        Complex.exp (Complex.I * (zs.2 : ℂ) * (lam : ℂ))) := by fun_prop
    exact hcont.aestronglyMeasurable
  have hnorm_eq : (fun zs : (Fin n → ℂ) × ℝ => ‖F zs‖) =
      fun zs : (Fin n → ℂ) × ℝ => ‖f ((HeisenbergGroup.measurableEquivProd n).symm zs)‖ := by
    ext zs
    dsimp only [F]
    rw [norm_mul]
    have harg : Complex.I * (zs.2 : ℂ) * (lam : ℂ) = ((zs.2 * lam : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg, Complex.norm_exp_ofReal_mul_I, mul_one]
  have hF_int : Integrable F (volume.prod volume) := by
    refine ⟨hF_meas, ?_⟩
    change HasFiniteIntegral F (volume.prod volume)
    rw [← hasFiniteIntegral_norm_iff, hnorm_eq]
    exact hf_prod.norm.hasFiniteIntegral
  have hF_eq_pt : ∀ z s, F (z, s) = f ⟨z, s⟩ * Complex.exp (Complex.I * (s : ℂ) * (lam : ℂ)) :=
    fun z s => by dsimp only [F]; rw [HeisenbergGroup.measurableEquivProd_symm_apply]
  have hcf_int : Integrable (centralFourier f (lam : ℂ)) (volume : Measure (Fin n → ℂ)) := by
    have heq : centralFourier f (lam : ℂ) = fun z => ∫ s : ℝ, F (z, s) := by
      ext z; rw [centralFourier_eq]; simp_rw [hF_eq_pt]
    rw [heq]
    exact hF_int.integral_prod_left
  have hae : ∀ᵐ z : Fin n → ℂ,
      Integrable (fun s : ℝ => f ⟨z, s⟩ * Complex.exp (Complex.I * (s : ℂ) * (lam : ℂ)))
        volume := by
    filter_upwards [((integrable_prod_iff hF_meas).mp hF_int).1] with z hz
    simpa only [hF_eq_pt] using hz
  have hbound : ∫ z : Fin n → ℂ, ‖centralFourier f (lam : ℂ) z‖ ≤
      ∫ p : HeisenbergGroup n, ‖f p‖ := by
    calc ∫ z : Fin n → ℂ, ‖centralFourier f (lam : ℂ) z‖
        ≤ ∫ z : Fin n → ℂ, ∫ s : ℝ, ‖F (z, s)‖ := by
          refine integral_mono hcf_int.norm hF_int.norm.integral_prod_left fun z => ?_
          rw [centralFourier_eq]
          simp_rw [← hF_eq_pt]
          exact norm_integral_le_integral_norm _
      _ = ∫ zs : (Fin n → ℂ) × ℝ, ‖F zs‖ := (integral_prod _ hF_int.norm).symm
      _ = ∫ zs : (Fin n → ℂ) × ℝ, ‖f ((HeisenbergGroup.measurableEquivProd n).symm zs)‖ := by
          rw [hnorm_eq]
      _ = ∫ p : HeisenbergGroup n, ‖f p‖ :=
          (HeisenbergGroup.measurePreserving_equivProd_symm n).integral_comp'
            (g := fun p => ‖f p‖)
  exact ⟨hcf_int, hae, hbound⟩

theorem centralFourier_norm_le {n : ℕ} {f : HeisenbergGroup n → ℂ}
    {a C : ℝ} (_ha : 0 < a)
    (hf : ∀ p : HeisenbergGroup n, ‖f p‖ ≤ C * Real.exp (-a * (heisenbergNormSq p.z + |p.s|)))
    {lam : ℂ} (hlam : |lam.im| < a) (z : Fin n → ℂ) :
    ‖centralFourier f lam z‖ ≤ C * (2 / (a - |lam.im|)) * Real.exp (-a * heisenbergNormSq z) := by
  have hC0 : 0 ≤ C := by
    have h0 := hf 1
    simp only [HeisenbergGroup.one_z, heisenbergNormSq_zero, HeisenbergGroup.one_s, abs_zero,
      add_zero, mul_zero, Real.exp_zero, mul_one] at h0
    exact (norm_nonneg _).trans h0
  let r : ℝ := a - |lam.im|
  have hr : 0 < r := sub_pos.mpr hlam
  have hIoi : IntegrableOn (fun x : ℝ => Real.exp (-r * x)) (Ioi 0) volume :=
    integrableOn_exp_mul_Ioi (by linarith) 0
  have hIic : IntegrableOn (fun x : ℝ => Real.exp (r * x)) (Iic 0) volume :=
    integrableOn_exp_mul_Iic hr 0
  have hint_exp : Integrable (fun s : ℝ => Real.exp (-r * |s|)) volume := by
    rw [← integrableOn_univ, (Iic_union_Ioi (a := (0 : ℝ))).symm]
    refine IntegrableOn.union ?_ ?_
    · refine hIic.congr_fun (fun x hx => ?_) measurableSet_Iic
      rw [abs_of_nonpos hx]; ring_nf
    · refine hIoi.congr_fun (fun x hx => ?_) measurableSet_Ioi
      rw [abs_of_pos hx]
  have hint_val : ∫ s : ℝ, Real.exp (-r * |s|) = 2 / r := by
    have hIoi_val : ∫ x in Ioi (0 : ℝ), Real.exp (-r * x) = r⁻¹ := by
      let F : ℝ → ℝ := fun x => -r⁻¹ * Real.exp (-r * x)
      have hderiv : ∀ x ∈ Ici (0 : ℝ), HasDerivAt F (Real.exp (-r * x)) x := fun x _ => by
        have h1 : HasDerivAt (fun y : ℝ => -r * y) (-r) x := by
          simpa using (hasDerivAt_id x).const_mul (-r)
        have h2 := (h1.exp).const_mul (-r⁻¹)
        refine h2.congr_deriv ?_
        field_simp [hr.ne']
      have ht0 : Tendsto F (𝓝[>] 0) (𝓝 (-r⁻¹)) := by
        have hc : Continuous F := by fun_prop
        have h0 : F 0 = -r⁻¹ := by simp [F]
        exact h0 ▸ hc.continuousWithinAt
      have htop : Tendsto F atTop (𝓝 0) := by
        have hlin : Tendsto (fun x : ℝ => -r * x) atTop atBot :=
          tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hr)
        have hexp : Tendsto (fun x : ℝ => Real.exp (-r * x)) atTop (𝓝 0) :=
          Real.tendsto_exp_atBot.comp hlin
        simpa [F] using hexp.const_mul (-r⁻¹)
      have hi := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hIoi htop
      simp only [F, mul_zero, Real.exp_zero, mul_one, sub_neg_eq_add, zero_add] at hi
      exact hi
    have hIic_val : ∫ x in Iic (0 : ℝ), Real.exp (r * x) = r⁻¹ := by
      have hneg := integral_comp_neg_Iic (c := (0 : ℝ)) (fun x => Real.exp (-r * x))
      rw [neg_zero] at hneg
      have h1 : (fun x : ℝ => Real.exp (-r * -x)) = fun x => Real.exp (r * x) := by ext x; ring_nf
      rw [h1, hIoi_val] at hneg
      exact hneg
    have hsplit : ∫ s : ℝ, Real.exp (-r * |s|) =
        (∫ x in Iic (0 : ℝ), Real.exp (-r * |x|)) + ∫ x in Ioi (0 : ℝ), Real.exp (-r * |x|) := by
      rw [← setIntegral_univ (μ := volume) (f := fun s : ℝ => Real.exp (-r * |s|)),
        ← Iic_union_Ioi (a := (0 : ℝ))]
      exact setIntegral_union (Iic_disjoint_Ioi (a := (0 : ℝ)) (b := 0) le_rfl) measurableSet_Ioi
        hint_exp.integrableOn hint_exp.integrableOn
    rw [hsplit]
    have hc1 : ∫ x in Iic (0 : ℝ), Real.exp (-r * |x|) = ∫ x in Iic (0 : ℝ), Real.exp (r * x) := by
      refine setIntegral_congr_fun measurableSet_Iic fun x hx => ?_
      rw [abs_of_nonpos hx]; ring_nf
    have hc2 : ∫ x in Ioi (0 : ℝ), Real.exp (-r * |x|) = ∫ x in Ioi (0 : ℝ), Real.exp (-r * x) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
      rw [abs_of_pos hx]
    rw [hc1, hc2, hIic_val, hIoi_val]
    ring
  have hmaj : Integrable (fun s : ℝ =>
      C * Real.exp (-a * heisenbergNormSq z) * Real.exp (-r * |s|)) volume :=
    hint_exp.const_mul _
  rw [centralFourier_eq]
  calc ‖∫ s : ℝ, f ⟨z, s⟩ * Complex.exp (Complex.I * (s : ℂ) * lam)‖
      ≤ ∫ s : ℝ, ‖f ⟨z, s⟩ * Complex.exp (Complex.I * (s : ℂ) * lam)‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ s : ℝ, C * Real.exp (-a * heisenbergNormSq z) * Real.exp (-r * |s|) := by
        refine integral_mono_of_nonneg (.of_forall fun _ => norm_nonneg _) hmaj
          (.of_forall fun s => ?_)
        dsimp only
        rw [norm_mul, Complex.norm_exp]
        have hre_arg : (Complex.I * (s : ℂ) * lam).re = -s * lam.im := by
          simp [Complex.mul_re, Complex.I_re, Complex.I_im]
        rw [hre_arg]
        have h1 : -s * lam.im ≤ |s| * |lam.im| := by
          calc -s * lam.im ≤ |(-s) * lam.im| := le_abs_self _
            _ = |s| * |lam.im| := by rw [abs_mul, abs_neg]
        calc ‖f ⟨z, s⟩‖ * Real.exp (-s * lam.im)
            ≤ (C * Real.exp (-a * (heisenbergNormSq z + |s|))) * Real.exp (|s| * |lam.im|) := by
              gcongr
              exact hf ⟨z, s⟩
          _ = C * Real.exp (-a * heisenbergNormSq z) * Real.exp (-r * |s|) := by
              have harg : -a * (heisenbergNormSq z + |s|) + |s| * |lam.im| =
                  -a * heisenbergNormSq z + -r * |s| := by
                dsimp only [r]; ring
              rw [mul_assoc, ← Real.exp_add, harg, Real.exp_add, mul_assoc]
    _ = C * (2 / (a - |lam.im|)) * Real.exp (-a * heisenbergNormSq z) := by
        rw [integral_const_mul, hint_val]; dsimp only [r]; ring

theorem groupFourierTransform_eq_weylTransform_centralFourier {n : ℕ}
    {f : HeisenbergGroup n → ℂ} (hf : Integrable f volume) (lam : ℝ) :
    groupFourierTransform n f lam = weylTransform n lam (centralFourier f (lam : ℂ)) := by
  have := heisenberg_sigmaFinite n
  have hcf := (centralFourier_integrable hf lam).1
  ext1 φ
  rw [groupFourierTransform_apply hf, weylTransform_apply hcf]
  let G : (Fin n → ℂ) × ℝ → L2Rn n := fun zs =>
    f ((HeisenbergGroup.measurableEquivProd n).symm zs) •
      schrodingerRep n lam ((HeisenbergGroup.measurableEquivProd n).symm zs) φ
  have hG_int : Integrable G (volume.prod volume) := by
    have hf_prod : Integrable
        (fun zs : (Fin n → ℂ) × ℝ => f ((HeisenbergGroup.measurableEquivProd n).symm zs))
        (volume.prod volume) :=
      ((HeisenbergGroup.measurePreserving_equivProd_symm n).integrable_comp_emb
        (HeisenbergGroup.measurableEquivProd n).symm.measurableEmbedding).mpr hf
    have hcont : Continuous (fun zs : (Fin n → ℂ) × ℝ =>
        schrodingerRep n lam ((HeisenbergGroup.measurableEquivProd n).symm zs) φ) := by
      have hsymm : Continuous (fun zs : (Fin n → ℂ) × ℝ =>
          (HeisenbergGroup.measurableEquivProd n).symm zs) := by
        have heq : (fun zs : (Fin n → ℂ) × ℝ =>
            (HeisenbergGroup.measurableEquivProd n).symm zs) =
            (HeisenbergGroup.homeomorphProd n).symm := by
          ext zs
          · simp [HeisenbergGroup.measurableEquivProd_symm_apply]
          · simp [HeisenbergGroup.measurableEquivProd_symm_apply]
        rw [heq]
        exact (HeisenbergGroup.homeomorphProd n).symm.continuous
      exact (continuous_schrodingerRep lam φ).comp hsymm
    refine (hf_prod.norm.mul_const ‖φ‖).mono' ?_ (.of_forall fun zs => ?_)
    · exact hf_prod.aestronglyMeasurable.smul hcont.aestronglyMeasurable
    · dsimp only [G]
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_left
        (schrodingerRep_norm_le lam ((HeisenbergGroup.measurableEquivProd n).symm zs) φ)
        (norm_nonneg _)
  have hmp_eq : (∫ p : HeisenbergGroup n, f p • schrodingerRep n lam p φ) =
      ∫ zs : (Fin n → ℂ) × ℝ, G zs :=
    ((HeisenbergGroup.measurePreserving_equivProd_symm n).integral_comp'
      (g := fun p => f p • schrodingerRep n lam p φ)).symm
  have hprod : (∫ zs : (Fin n → ℂ) × ℝ, G zs) =
      ∫ x : Fin n → ℂ, ∫ y : ℝ, G (x, y) := integral_prod G hG_int
  rw [hmp_eq, hprod]
  refine integral_congr_ae ?_
  filter_upwards [(centralFourier_integrable hf lam).2.1] with z _
  have hG_z : (fun s : ℝ => G (z, s)) =
      fun s : ℝ => (f ⟨z, s⟩ * Complex.exp (Complex.I * (s : ℂ) * (lam : ℂ))) •
        schrodingerRep n lam ⟨z, 0⟩ φ := by
    funext s
    dsimp only [G]
    rw [HeisenbergGroup.measurableEquivProd_symm_apply, schrodingerRep_z_s,
      smul_apply, smul_smul]
    congr 1
    push_cast
    ring_nf
  rw [hG_z, integral_smul_const, centralFourier_eq]

theorem groupFourierTransform_heisenbergConv {n : ℕ} {f g : HeisenbergGroup n → ℂ}
    (hf : Integrable f volume) (hg : Integrable g volume) (lam : ℝ) :
    groupFourierTransform n (heisenbergConv f g) lam =
      (groupFourierTransform n f lam).comp (groupFourierTransform n g lam) := by
  have := heisenberg_sigmaFinite n
  have hfg := (heisenbergConv_integrable hf hg).1
  ext1 φ
  rw [ContinuousLinearMap.comp_apply, groupFourierTransform_apply hfg,
    groupFourierTransform_apply hg]
  have hint_g : Integrable (fun q : HeisenbergGroup n => g q • schrodingerRep n lam q φ)
      volume := by
    refine (hg.norm.mul_const ‖φ‖).mono' ?_ (.of_forall fun q => ?_)
    · exact hg.aestronglyMeasurable.smul (continuous_schrodingerRep lam φ).aestronglyMeasurable
    · rw [norm_smul]
      exact mul_le_mul_of_nonneg_left (schrodingerRep_norm_le lam q φ) (norm_nonneg _)
  have hcomm := (groupFourierTransform n f lam).integral_comp_comm hint_g
  rw [← hcomm]
  have hq_eq : (fun q : HeisenbergGroup n =>
      groupFourierTransform n f lam (g q • schrodingerRep n lam q φ)) =
      fun q : HeisenbergGroup n =>
        ∫ u : HeisenbergGroup n, (f u * g q) • schrodingerRep n lam (u * q) φ := by
    funext q
    rw [map_smul, groupFourierTransform_apply hf, ← integral_smul]
    refine integral_congr_ae (.of_forall fun u => ?_)
    dsimp only
    rw [schrodingerRep_mul, ContinuousLinearMap.comp_apply, smul_comm (g q), smul_smul, mul_comm]
  rw [hq_eq]
  let H : HeisenbergGroup n × HeisenbergGroup n → L2Rn n :=
    fun uq => (f uq.1 * g uq.2) • schrodingerRep n lam (uq.1 * uq.2) φ
  have hH_int : Integrable H (volume.prod volume) := by
    have hprod : Integrable (fun uq : HeisenbergGroup n × HeisenbergGroup n => f uq.1 * g uq.2)
        (volume.prod volume) := hf.mul_prod hg
    refine (hprod.norm.mul_const ‖φ‖).mono' ?_ (.of_forall fun uq => ?_)
    · exact hprod.aestronglyMeasurable.smul
        ((continuous_schrodingerRep lam φ).comp continuous_mul).aestronglyMeasurable
    · dsimp only [H]
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_left (schrodingerRep_norm_le lam (uq.1 * uq.2) φ) (norm_nonneg _)
  have hswap := (integral_prod_symm H hH_int).symm
  have hcomp_eq := ((measurePreserving_shearConvEquiv n).integral_comp' (g := H)).symm
  have hrhs_eq : (∫ q : HeisenbergGroup n, ∫ u : HeisenbergGroup n,
      (f u * g q) • schrodingerRep n lam (u * q) φ) =
      ∫ pq : HeisenbergGroup n × HeisenbergGroup n, H (shearConvEquiv n pq) := by
    calc (∫ q, ∫ u, H (u, q)) = ∫ uq, H uq := hswap
      _ = ∫ pq, H (shearConvEquiv n pq) := hcomp_eq
  rw [hrhs_eq]
  let K : HeisenbergGroup n × HeisenbergGroup n → L2Rn n :=
    fun pq => (f (pq.1 * pq.2⁻¹) * g pq.2) • schrodingerRep n lam pq.1 φ
  have hK_eq : (fun pq : HeisenbergGroup n × HeisenbergGroup n => H (shearConvEquiv n pq)) = K := by
    ext pq
    dsimp only [H, K, shearConvEquiv, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk]
    simp
  rw [hK_eq]
  have hK_int : Integrable K (volume.prod volume) := by
    rw [← hK_eq]
    exact ((measurePreserving_shearConvEquiv n).integrable_comp_emb
      (shearConvEquiv n).measurableEmbedding).mpr hH_int
  have hkp := integral_prod K hK_int
  change _ = ∫ z, K z ∂volume.prod volume
  rw [hkp]
  refine integral_congr_ae ?_
  filter_upwards [(heisenbergConv_integrable hf hg).2.1] with p _
  dsimp only [K]
  rw [heisenbergConv_eq, integral_smul_const]

lemma groupFourierTransform_sub {n : ℕ} {f g : HeisenbergGroup n → ℂ}
    (hf : Integrable f volume) (hg : Integrable g volume) (lam : ℝ) :
    groupFourierTransform n (fun p => f p - g p) lam =
      groupFourierTransform n f lam - groupFourierTransform n g lam := by
  ext1 φ
  change (groupFourierTransform n (f - g) lam) φ =
    (groupFourierTransform n f lam) φ - (groupFourierTransform n g lam) φ
  rw [groupFourierTransform_apply (hf.sub hg),
    groupFourierTransform_apply hf, groupFourierTransform_apply hg]
  have hf_int : Integrable (fun p => f p • schrodingerRep n lam p φ) volume := by
    refine (hf.norm.mul_const ‖φ‖).mono' ?_ (.of_forall fun p => ?_)
    · exact hf.aestronglyMeasurable.smul (continuous_schrodingerRep lam φ).aestronglyMeasurable
    · rw [norm_smul]
      exact mul_le_mul_of_nonneg_left (schrodingerRep_norm_le lam p φ) (norm_nonneg _)
  have hg_int : Integrable (fun p => g p • schrodingerRep n lam p φ) volume := by
    refine (hg.norm.mul_const ‖φ‖).mono' ?_ (.of_forall fun p => ?_)
    · exact hg.aestronglyMeasurable.smul (continuous_schrodingerRep lam φ).aestronglyMeasurable
    · rw [norm_smul]
      exact mul_le_mul_of_nonneg_left (schrodingerRep_norm_le lam p φ) (norm_nonneg _)
  rw [← integral_sub hf_int hg_int]
  refine integral_congr_ae (.of_forall fun p => ?_)
  dsimp only [Pi.sub_apply]
  rw [sub_smul]

lemma groupFourierTransform_ae_eq {n : ℕ} {f g : HeisenbergGroup n → ℂ}
    (hf : Integrable f volume) (hg : Integrable g volume) (hfg : f =ᵐ[volume] g) (lam : ℝ) :
    groupFourierTransform n f lam = groupFourierTransform n g lam := by
  ext1 φ
  rw [groupFourierTransform_apply hf, groupFourierTransform_apply hg]
  refine integral_congr_ae ?_
  filter_upwards [hfg] with p hp
  rw [hp]

lemma groupFourierTransform_zero {n : ℕ} (lam : ℝ) :
    groupFourierTransform n (0 : HeisenbergGroup n → ℂ) lam = 0 := by
  ext1 φ
  rw [groupFourierTransform_apply (integrable_zero _ _ _)]
  simp

/-! ### 3. Heisenberg Plancherel Theorem (`heisenberg_plancherel`) -/

private lemma measurePreserving_swap_prod {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] (μ : Measure α) (ν : Measure β) (ρ : Measure γ)
    [SFinite ν] [SFinite ρ] :
    MeasurePreserving (fun p : (α × β) × γ => ((p.1.1, p.2), p.1.2))
      ((μ.prod ν).prod ρ) ((μ.prod ρ).prod ν) := by
  let f : (α × β) × γ → (α × γ) × β := fun p => ((p.1.1, p.2), p.1.2)
  have hm : Measurable f :=
    ((measurable_fst.comp measurable_fst).prodMk measurable_snd).prodMk
      (measurable_snd.comp measurable_fst)
  refine ⟨hm, ?_⟩
  ext s hs
  rw [Measure.map_apply hm hs, ← lintegral_indicator_one (hs.preimage hm),
    ← lintegral_indicator_one hs]
  rw [lintegral_prod _ (Measurable.aemeasurable (measurable_one.indicator (hs.preimage hm))),
    lintegral_prod _ (Measurable.aemeasurable (measurable_one.indicator hs))]
  have heq1 : ∫⁻ x : α × β, (∫⁻ c : γ, (f ⁻¹' s).indicator 1 (x, c) ∂ρ) ∂(μ.prod ν) =
      ∫⁻ a : α, ∫⁻ b : β, ∫⁻ c : γ, s.indicator 1 ((a, c), b) ∂ρ ∂ν ∂μ := by
    rw [lintegral_prod _
      (Measurable.aemeasurable (measurable_one.indicator (hs.preimage hm))).lintegral_prod_right']
    refine lintegral_congr fun a => lintegral_congr fun b => lintegral_congr fun c => ?_
    have hmem : ((a, b), c) ∈ f ⁻¹' s ↔ ((a, c), b) ∈ s := by rw [Set.mem_preimage]
    let _ := Classical.propDecidable
    simp only [Set.indicator_apply, hmem, Pi.one_apply]
  have heq2 : ∫⁻ x : α × γ, (∫⁻ b : β, s.indicator 1 (x, b) ∂ν) ∂(μ.prod ρ) =
      ∫⁻ a : α, ∫⁻ c : γ, ∫⁻ b : β, s.indicator 1 ((a, c), b) ∂ν ∂ρ ∂μ :=
    lintegral_prod _ (Measurable.aemeasurable (measurable_one.indicator hs)).lintegral_prod_right'
  rw [heq1, heq2]
  refine lintegral_congr fun a => ?_
  have hm_ind : AEMeasurable
      (Function.uncurry fun (b : β) (c : γ) => s.indicator (1 : (α × γ) × β → ℝ≥0∞) ((a, c), b))
      (ν.prod ρ) :=
    ((measurable_one.indicator hs).comp
      (((measurable_const.prodMk measurable_snd).prodMk measurable_fst))).aemeasurable
  exact lintegral_lintegral_swap hm_ind

private lemma heisenberg_plancherel_aux {n : ℕ} {h : HeisenbergGroup n → ℂ}
    (hh_int : Integrable h volume) (hh_l2 : MemLp h 2 volume) :
    (∀ᵐ lam : ℝ, IsHilbertSchmidt n (groupFourierTransform n h lam)) ∧
      Integrable (fun lam : ℝ => |lam| ^ n *
          hilbertSchmidtNormSq n (groupFourierTransform n h lam)) volume ∧
      ∫ lam : ℝ, |lam| ^ n * hilbertSchmidtNormSq n (groupFourierTransform n h lam) =
        (2 * Real.pi) ^ (n + 1) * ∫ p : HeisenbergGroup n, ‖h p‖ ^ 2 := by
  have := heisenberg_sigmaFinite n
  let hP : (Fin n → ℂ) × ℝ → ℂ := fun zs => h ((HeisenbergGroup.measurableEquivProd n).symm zs)
  have hP_eq : ∀ z s, hP (z, s) = h ⟨z, s⟩ := fun z s => by
    dsimp only [hP]; rw [HeisenbergGroup.measurableEquivProd_symm_apply]
  have hP_int : Integrable hP (volume.prod volume) :=
    ((HeisenbergGroup.measurePreserving_equivProd_symm n).integrable_comp_emb
      (HeisenbergGroup.measurableEquivProd n).symm.measurableEmbedding).mpr hh_int
  have hP_l2 : MemLp hP 2 (volume.prod volume) :=
    hh_l2.comp_measurePreserving (HeisenbergGroup.measurePreserving_equivProd_symm n)
  have hP_sq_int : Integrable (fun zs => ‖hP zs‖ ^ 2) (volume.prod volume) :=
    (memLp_two_iff_integrable_sq_norm hP_l2.aestronglyMeasurable).mp hP_l2
  have hae_z_int : ∀ᵐ z : Fin n → ℂ, Integrable (fun s : ℝ => hP (z, s)) volume :=
    ((integrable_prod_iff hP_int.aestronglyMeasurable).mp hP_int).1
  have hae_z_sq : ∀ᵐ z : Fin n → ℂ, Integrable (fun s : ℝ => ‖hP (z, s)‖ ^ 2) volume :=
    ((integrable_prod_iff hP_sq_int.aestronglyMeasurable).mp hP_sq_int).1
  have hae_z_meas : ∀ᵐ z : Fin n → ℂ, AEStronglyMeasurable (fun s => hP (z, s)) volume :=
    hP_l2.aestronglyMeasurable.prodMk_left
  have hae_z_l2 : ∀ᵐ z : Fin n → ℂ, MemLp (fun s : ℝ => hP (z, s)) 2 volume := by
    filter_upwards [hae_z_meas, hae_z_sq] with z hm hsq
    exact (memLp_two_iff_integrable_sq_norm hm).mpr hsq
  have hcf_meas : AEStronglyMeasurable
      (fun zl : (Fin n → ℂ) × ℝ => centralFourier h (zl.2 : ℂ) zl.1) (volume.prod volume) := by
    have hmp := measurePreserving_swap_prod
      (volume : Measure (Fin n → ℂ)) (volume : Measure ℝ) (volume : Measure ℝ)
    have hm_h : AEStronglyMeasurable
        (fun p : ((Fin n → ℂ) × ℝ) × ℝ => hP (p.1.1, p.2)) ((volume.prod volume).prod volume) :=
      hP_l2.aestronglyMeasurable.comp_fst.comp_measurePreserving hmp
    have hexp : Continuous (fun p : ((Fin n → ℂ) × ℝ) × ℝ =>
        Complex.exp (Complex.I * (p.2 : ℂ) * (p.1.2 : ℂ))) := by fun_prop
    have hi := (hm_h.mul hexp.aestronglyMeasurable).integral_prod_right'
    refine hi.congr (.of_forall fun zl => ?_)
    dsimp only
    rw [centralFourier_eq]
    refine integral_congr_ae (.of_forall fun s => ?_)
    dsimp only [Pi.mul_apply]
    rw [hP_eq]
  have hcf_slice : ∀ᵐ z : Fin n → ℂ,
      MemLp (fun lam : ℝ => centralFourier h (lam : ℂ) z) 2 volume ∧
        ∫ lam : ℝ, ‖centralFourier h (lam : ℂ) z‖ ^ 2 =
          (2 * Real.pi) * ∫ s : ℝ, ‖hP (z, s)‖ ^ 2 := by
    filter_upwards [hae_z_int, hae_z_l2] with z hz_int hz_l2
    have hpl := fourierIntegral_memLp_and_norm_sq_eq hz_int hz_l2
    let c : ℝ := (2 * Real.pi)⁻¹
    have hc : 0 < c := inv_pos.mpr (mul_pos two_pos Real.pi_pos)
    have hcf_pt (lam : ℝ) :
        centralFourier h (lam : ℂ) z = 𝓕 (fun s => hP (z, s)) (-(c * lam)) := by
      rw [centralFourier_eq, Real.fourier_eq']
      refine integral_congr_ae (.of_forall fun s => ?_)
      simp only [smul_eq_mul]
      rw [hP_eq, mul_comm (h ⟨z, s⟩)]
      congr 1
      rw [RCLike.inner_apply, conj_trivial]
      have hpi : (2 * Real.pi) ≠ 0 := (mul_pos two_pos Real.pi_pos).ne'
      have hreal : s * lam = -2 * Real.pi * (-(c * lam) * s) := by
        dsimp only [c]; field_simp [hpi]
      calc Complex.exp (Complex.I * (s : ℂ) * (lam : ℂ))
          = Complex.exp (((s * lam : ℝ) : ℂ) * Complex.I) := by
            congr 1; push_cast; ring
        _ = Complex.exp (((-2 * Real.pi * (-(c * lam) * s) : ℝ) : ℂ) * Complex.I) := by
            rw [hreal]
    have hcf_eq : (fun lam : ℝ => centralFourier h (lam : ℂ) z) =
        fun lam => 𝓕 (fun s => hP (z, s)) (-(c * lam)) := funext hcf_pt
    rw [hcf_eq]
    have hqmp_smul : QuasiMeasurePreserving (fun lam : ℝ => c • lam) volume volume := by
      refine ⟨(measurable_const_smul c).aemeasurable, ?_⟩
      rw [Measure.map_addHaar_smul volume hc.ne']
      exact Measure.AbsolutelyContinuous.smul_left .rfl _
    have hqmp : QuasiMeasurePreserving (fun lam : ℝ => -(c • lam)) volume volume :=
      (Measure.measurePreserving_neg volume).quasiMeasurePreserving.comp hqmp_smul
    have hmem_neg : MemLp (fun lam : ℝ => 𝓕 (fun s => hP (z, s)) (-lam)) 2 volume :=
      hpl.1.comp_measurePreserving (Measure.measurePreserving_neg volume)
    have hmem_c : MemLp (fun lam : ℝ => 𝓕 (fun s => hP (z, s)) (-(c * lam))) 2 volume := by
      have hm : AEStronglyMeasurable
          (fun lam : ℝ => 𝓕 (fun s => hP (z, s)) (-(c * lam))) volume := by
        have hm0 : AEStronglyMeasurable
            ((fun y => 𝓕 (fun s => hP (z, s)) y) ∘ fun lam : ℝ => -(c • lam)) volume :=
          hpl.1.aestronglyMeasurable.comp_quasiMeasurePreserving hqmp
        refine hm0.congr (.of_forall fun lam => ?_)
        simp only [Function.comp_apply, smul_eq_mul]
      have hsq : Integrable (fun lam : ℝ => ‖𝓕 (fun s => hP (z, s)) (-(c * lam))‖ ^ 2) volume := by
        have h1 : Integrable (fun lam : ℝ => ‖𝓕 (fun s => hP (z, s)) (-lam)‖ ^ 2) volume :=
          (memLp_two_iff_integrable_sq_norm hmem_neg.aestronglyMeasurable).mp hmem_neg
        have hcomp := (integrable_comp_smul_iff volume
          (fun lam : ℝ => ‖𝓕 (fun s => hP (z, s)) (-lam)‖ ^ 2) hc.ne').mpr h1
        simpa only [smul_neg, smul_eq_mul] using hcomp
      exact (memLp_two_iff_integrable_sq_norm hm).mpr hsq
    refine ⟨hmem_c, ?_⟩
    simp_rw [hcf_pt]
    have hint1 : (∫ lam : ℝ, ‖𝓕 (fun s => hP (z, s)) (-(c * lam))‖ ^ 2) =
        (c ^ Module.finrank ℝ ℝ)⁻¹ * ∫ y : ℝ, ‖𝓕 (fun s => hP (z, s)) (-y)‖ ^ 2 := by
      have hcomp := Measure.integral_comp_smul_of_nonneg (μ := (volume : Measure ℝ))
        (fun y : ℝ => ‖𝓕 (fun s => hP (z, s)) (-y)‖ ^ 2) c (hR := hc.le)
      simpa only [smul_eq_mul] using hcomp
    rw [hint1, Module.finrank_self, pow_one]
    have hc_inv : c⁻¹ = 2 * Real.pi := by dsimp only [c]; exact inv_inv _
    rw [hc_inv, integral_neg_eq_self (fun y : ℝ => ‖𝓕 (fun s => hP (z, s)) y‖ ^ 2), hpl.2]
  have hcf_sq_int : Integrable (fun zl : (Fin n → ℂ) × ℝ => ‖centralFourier h (zl.2 : ℂ) zl.1‖ ^ 2)
      (volume.prod volume) := by
    have hm : AEStronglyMeasurable
        (fun zl : (Fin n → ℂ) × ℝ => ‖centralFourier h (zl.2 : ℂ) zl.1‖ ^ 2)
        (volume.prod volume) := hcf_meas.norm.pow 2
    have hae_l : ∀ᵐ z : Fin n → ℂ,
        Integrable (fun (lam : ℝ) => ‖centralFourier h (lam : ℂ) z‖ ^ 2) volume := by
      filter_upwards [hcf_slice] with z hz
      exact (memLp_two_iff_integrable_sq_norm hz.1.aestronglyMeasurable).mp hz.1
    have hz_fin : Integrable (fun z : Fin n → ℂ => ∫ lam : ℝ, ‖centralFourier h (lam : ℂ) z‖ ^ 2)
        volume := by
      have hcongr : (fun z : Fin n → ℂ => ∫ lam : ℝ, ‖centralFourier h (lam : ℂ) z‖ ^ 2) =ᵐ[volume]
          fun z => (2 * Real.pi) * ∫ s : ℝ, ‖hP (z, s)‖ ^ 2 := by
        filter_upwards [hcf_slice] with z hz; exact hz.2
      exact (hP_sq_int.integral_prod_left.const_mul _).congr hcongr.symm
    have hz_fin' : Integrable (fun z : Fin n → ℂ =>
        ∫ lam : ℝ, ‖‖centralFourier h (lam : ℂ) z‖ ^ 2‖) volume := by
      simpa only [Real.norm_of_nonneg (sq_nonneg _)] using hz_fin
    exact (integrable_prod_iff hm).mpr ⟨hae_l, hz_fin'⟩
  have hcf_sq_swap : Integrable
      (fun lz : ℝ × (Fin n → ℂ) => ‖centralFourier h (lz.1 : ℂ) lz.2‖ ^ 2)
      (volume.prod volume) := hcf_sq_int.swap
  have hae_lam_sq : ∀ᵐ lam : ℝ,
      Integrable (fun z : Fin n → ℂ => ‖centralFourier h (lam : ℂ) z‖ ^ 2) volume :=
    ((integrable_prod_iff hcf_sq_swap.aestronglyMeasurable).mp hcf_sq_swap).1
  have hae_lam_meas : ∀ᵐ lam : ℝ, AEStronglyMeasurable (centralFourier h (lam : ℂ))
      (volume : Measure (Fin n → ℂ)) :=
    (hcf_meas.comp_measurePreserving Measure.measurePreserving_swap).prodMk_left
  have hae_lam_ne : ∀ᵐ lam : ℝ, lam ≠ 0 := by
    rw [ae_iff]
    have hset : {lam : ℝ | ¬ lam ≠ 0} = {0} := by ext x; simp
    rw [hset, Real.volume_singleton]
  have hae_hs : ∀ᵐ lam : ℝ, IsHilbertSchmidt n (groupFourierTransform n h lam) := by
    filter_upwards [hae_lam_ne, hae_lam_meas, hae_lam_sq] with lam hlam_ne hlam_meas hlam_sq
    have hlam_int : Integrable (centralFourier h (lam : ℂ)) (volume : Measure (Fin n → ℂ)) :=
      (centralFourier_integrable hh_int lam).1
    have hlam_l2 : MemLp (centralFourier h (lam : ℂ)) 2 (volume : Measure (Fin n → ℂ)) :=
      (memLp_two_iff_integrable_sq_norm hlam_meas).mpr hlam_sq
    rw [groupFourierTransform_eq_weylTransform_centralFourier hh_int lam]
    exact (weylTransform_plancherel hlam_ne hlam_int hlam_l2).1
  have hhs_ae : (fun lam : ℝ => |lam| ^ n *
      hilbertSchmidtNormSq n (groupFourierTransform n h lam)) =ᵐ[volume]
      fun lam : ℝ => (2 * Real.pi) ^ n * ∫ z : Fin n → ℂ, ‖centralFourier h (lam : ℂ) z‖ ^ 2 := by
    filter_upwards [hae_lam_ne, hae_lam_meas, hae_lam_sq] with lam hlam_ne hlam_meas hlam_sq
    have hlam_int : Integrable (centralFourier h (lam : ℂ)) (volume : Measure (Fin n → ℂ)) :=
      (centralFourier_integrable hh_int lam).1
    have hlam_l2 : MemLp (centralFourier h (lam : ℂ)) 2 (volume : Measure (Fin n → ℂ)) :=
      (memLp_two_iff_integrable_sq_norm hlam_meas).mpr hlam_sq
    have hpl := weylTransform_plancherel hlam_ne hlam_int hlam_l2
    rw [groupFourierTransform_eq_weylTransform_centralFourier hh_int lam, hpl.2, ← mul_assoc,
      mul_comm (|lam| ^ n), mul_assoc ((2 * Real.pi) ^ n), ← mul_pow,
      inv_mul_cancel₀ (abs_pos.mpr hlam_ne).ne', one_pow, mul_one]
  have hrhs_int : Integrable (fun lam : ℝ =>
      (2 * Real.pi) ^ n * ∫ z : Fin n → ℂ, ‖centralFourier h (lam : ℂ) z‖ ^ 2) volume :=
    hcf_sq_swap.integral_prod_left.const_mul _
  have hlhs_int : Integrable (fun lam : ℝ => |lam| ^ n *
      hilbertSchmidtNormSq n (groupFourierTransform n h lam)) volume :=
    hrhs_int.congr hhs_ae.symm
  refine ⟨hae_hs, hlhs_int, ?_⟩
  calc ∫ lam : ℝ, |lam| ^ n * hilbertSchmidtNormSq n (groupFourierTransform n h lam)
      = ∫ lam : ℝ, (2 * Real.pi) ^ n * ∫ z : Fin n → ℂ, ‖centralFourier h (lam : ℂ) z‖ ^ 2 :=
        integral_congr_ae hhs_ae
    _ = (2 * Real.pi) ^ n * ∫ lam : ℝ, ∫ z : Fin n → ℂ, ‖centralFourier h (lam : ℂ) z‖ ^ 2 :=
        integral_const_mul _ _
    _ = (2 * Real.pi) ^ n * ∫ z : Fin n → ℂ, ∫ lam : ℝ, ‖centralFourier h (lam : ℂ) z‖ ^ 2 := by
        congr 1; exact integral_integral_swap hcf_sq_swap
    _ = (2 * Real.pi) ^ n * ∫ z : Fin n → ℂ, (2 * Real.pi) * ∫ s : ℝ, ‖hP (z, s)‖ ^ 2 := by
        congr 1
        refine integral_congr_ae ?_
        filter_upwards [hcf_slice] with z hz
        exact hz.2
    _ = (2 * Real.pi) ^ (n + 1) * ∫ z : Fin n → ℂ, ∫ s : ℝ, ‖hP (z, s)‖ ^ 2 := by
        rw [integral_const_mul, ← mul_assoc, pow_succ]
    _ = (2 * Real.pi) ^ (n + 1) * ∫ p : HeisenbergGroup n, ‖h p‖ ^ 2 := by
        congr 1
        rw [← integral_prod _ hP_sq_int]
        exact (HeisenbergGroup.measurePreserving_equivProd_symm n).integral_comp'
          (g := fun p => ‖h p‖ ^ 2)

theorem ae_isHilbertSchmidt_groupFourierTransform {n : ℕ} {h : HeisenbergGroup n → ℂ}
    (hh_int : Integrable h volume) (hh_l2 : MemLp h 2 volume) :
    ∀ᵐ lam : ℝ, IsHilbertSchmidt n (groupFourierTransform n h lam) :=
  (heisenberg_plancherel_aux hh_int hh_l2).1

theorem heisenberg_plancherel {n : ℕ} {h : HeisenbergGroup n → ℂ}
    (hh_int : Integrable h volume) (hh_l2 : MemLp h 2 volume) :
    Integrable (fun lam : ℝ => |lam| ^ n *
        hilbertSchmidtNormSq n (groupFourierTransform n h lam)) volume ∧
      ∫ lam : ℝ, |lam| ^ n * hilbertSchmidtNormSq n (groupFourierTransform n h lam) =
        (2 * Real.pi) ^ (n + 1) * ∫ p : HeisenbergGroup n, ‖h p‖ ^ 2 :=
  (heisenberg_plancherel_aux hh_int hh_l2).2

end Papers.thangavelu_hardys_theorem_heisenberg_group_2001

end
