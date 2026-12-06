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

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.thangavelu_hardys_theorem_heisenberg_group_2001.Defs

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Papers.thangavelu_hardys_theorem_heisenberg_group_2001.ClassicalHardy
import Papers.thangavelu_hardys_theorem_heisenberg_group_2001.HeatKernel
import Papers.thangavelu_hardys_theorem_heisenberg_group_2001.HeatKernelWeyl
import Papers.thangavelu_hardys_theorem_heisenberg_group_2001.HeisenbergConv
import Papers.thangavelu_hardys_theorem_heisenberg_group_2001.HermiteFunctions
import Papers.thangavelu_hardys_theorem_heisenberg_group_2001.SchrodingerRep

/-!
# Hilbert–Schmidt Bounds, $L^2$ Convolution Uniqueness, and Central Fourier Analyticity

This module completes the harmonic-analytic machinery on $H^n$ needed for Theorems 1.1–1.3
(`main.tex:121-167`, `main.tex:215-312`):

* **Hilbert–Schmidt operator bounds**: `opNorm_le_sqrt_hilbertSchmidtNormSq` and
  `isHilbertSchmidt_comp_left`.
* **$L^2$ convolution factorization and injectivity**: `l2_conv_factorization` (extending
  $\widehat{f * g}(\lambda) = F_\lambda \widehat{g}(\lambda)$ with $F_\lambda$ Hilbert–Schmidt
  for a.e. $\lambda$) and `ae_zero_of_conv_heatKernel` ($f * p_t = 0 \implies f = 0$).
* **Central Fourier strip analyticity**: `differentiableOn_centralFourier` on
  $\{|\mathrm{Im}\lambda| < a\}$ and `ae_zero_of_exp_decay_of_centralFourier_ae_interval_zero`
  (vanishing for a.e. $\lambda \in (0, 2\delta)$ forces $u = 0$ a.e. on $H^n$).
-/

public section

noncomputable section

open MeasureTheory Complex Real Set Filter Topology
open scoped ENNReal FourierTransform InnerProductSpace ComplexInnerProductSpace

namespace Papers.thangavelu_hardys_theorem_heisenberg_group_2001

private lemma heisenberg_sigmaFinite (n : ℕ) :
    SigmaFinite (volume : Measure (HeisenbergGroup n)) :=
  (HeisenbergGroup.measurePreserving_equivProd n).sigmaFinite

private lemma hilbertSchmidtNormSq_nonneg (n : ℕ) (T : L2Rn n →L[ℂ] L2Rn n) :
    0 ≤ hilbertSchmidtNormSq n T :=
  tsum_nonneg fun _ => sq_nonneg _

/-! ### 1. Hilbert–Schmidt Operator Norm and Triangle Inequalities -/

lemma opNorm_le_sqrt_hilbertSchmidtNormSq {n : ℕ} {T : L2Rn n →L[ℂ] L2Rn n}
    (hT : IsHilbertSchmidt n T) :
    ‖T‖ ≤ Real.sqrt (hilbertSchmidtNormSq n T) := by
  let b := hermiteBasis n 1 one_ne_zero
  have hb (α : Fin n → ℕ) : b α = hermiteFunLp n 1 α :=
    congrFun (coe_hermiteBasis n 1 one_ne_zero) α
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun φ => ?_
  have hsum_φ : HasSum (fun α : Fin n → ℕ => b.repr φ α • b α) φ := b.hasSum_repr φ
  have hsum_T : HasSum (fun α : Fin n → ℕ => b.repr φ α • T (b α)) (T φ) := by
    have ht := T.continuous.continuousAt.tendsto.comp hsum_φ
    exact ht.congr fun s => by simp only [Function.comp_apply, map_sum, map_smul]
  have h1 : Summable (fun α => ‖b.repr φ α‖ ^ 2) := by
    have hpos : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
    simpa using (lp.hasSum_norm hpos (b.repr φ)).summable
  have h2 : Summable (fun α => ‖T (b α)‖ ^ 2) := by
    rw [isHilbertSchmidt_iff] at hT
    simpa only [hb] using hT
  have hsum_norm : Summable (fun α : Fin n → ℕ => ‖b.repr φ α‖ * ‖T (b α)‖) := by
    refine Summable.of_nonneg_of_le (fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
      (fun α => ?_) ((h1.mul_left (1 / 2 : ℝ)).add (h2.mul_left (1 / 2 : ℝ)))
    nlinarith [sq_nonneg (‖b.repr φ α‖ - ‖T (b α)‖)]
  have hnorm_le : ‖T φ‖ ≤ ∑' α : Fin n → ℕ, ‖b.repr φ α‖ * ‖T (b α)‖ := by
    have hle_s : ∀ s : Finset (Fin n → ℕ),
        ‖∑ α ∈ s, b.repr φ α • T (b α)‖ ≤ ∑' α : Fin n → ℕ, ‖b.repr φ α‖ * ‖T (b α)‖ := by
      intro s
      calc ‖∑ α ∈ s, b.repr φ α • T (b α)‖
          ≤ ∑ α ∈ s, ‖b.repr φ α • T (b α)‖ := norm_sum_le _ _
        _ = ∑ α ∈ s, ‖b.repr φ α‖ * ‖T (b α)‖ := by simp [norm_smul]
        _ ≤ ∑' α : Fin n → ℕ, ‖b.repr φ α‖ * ‖T (b α)‖ :=
            hsum_norm.sum_le_tsum s (fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
    exact le_of_tendsto hsum_T.norm (Eventually.of_forall hle_s)
  have hsum_φ_val : ∑' α, ‖b.repr φ α‖ ^ 2 = ‖φ‖ ^ 2 := by
    have hpos : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
    have hs := lp.hasSum_norm hpos (b.repr φ)
    rw [b.repr.norm_map φ] at hs
    simpa using hs.tsum_eq
  have hsum_T_val : ∑' α, ‖T (b α)‖ ^ 2 = hilbertSchmidtNormSq n T := by
    simp only [hilbertSchmidtNormSq_def, hb]
  have hcs_tsum : ∑' α : Fin n → ℕ, ‖b.repr φ α‖ * ‖T (b α)‖ ≤
      Real.sqrt (hilbertSchmidtNormSq n T) * ‖φ‖ := by
    have hfin : ∀ s : Finset (Fin n → ℕ),
        ∑ α ∈ s, ‖b.repr φ α‖ * ‖T (b α)‖ ≤
          Real.sqrt (hilbertSchmidtNormSq n T) * ‖φ‖ := by
      intro s
      have hsq : (∑ α ∈ s, ‖b.repr φ α‖ * ‖T (b α)‖) ^ 2 ≤
          ‖φ‖ ^ 2 * hilbertSchmidtNormSq n T := by
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq s
          (fun α => ‖b.repr φ α‖) (fun α => ‖T (b α)‖)
        have hs1 : ∑ α ∈ s, ‖b.repr φ α‖ ^ 2 ≤ ‖φ‖ ^ 2 := by
          rw [← hsum_φ_val]
          exact h1.sum_le_tsum s fun _ _ => sq_nonneg _
        have hs2 : ∑ α ∈ s, ‖T (b α)‖ ^ 2 ≤ hilbertSchmidtNormSq n T := by
          rw [← hsum_T_val]
          exact h2.sum_le_tsum s fun _ _ => sq_nonneg _
        exact hcs.trans (mul_le_mul hs1 hs2 (Finset.sum_nonneg fun _ _ => sq_nonneg _)
          (sq_nonneg _))
      have hr := Real.le_sqrt_of_sq_le hsq
      rwa [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _), mul_comm] at hr
    exact hsum_norm.tsum_le_of_sum_le hfin
  exact hnorm_le.trans hcs_tsum

private lemma hs_sqrt_triangle {n : ℕ} {T₁ T₂ : L2Rn n →L[ℂ] L2Rn n}
    (h1 : IsHilbertSchmidt n T₁) (h2 : IsHilbertSchmidt n T₂) :
    IsHilbertSchmidt n (T₁ + T₂) ∧
      Real.sqrt (hilbertSchmidtNormSq n (T₁ + T₂)) ≤
        Real.sqrt (hilbertSchmidtNormSq n T₁) + Real.sqrt (hilbertSchmidtNormSq n T₂) := by
  have hsum : IsHilbertSchmidt n (T₁ + T₂) := by
    rw [isHilbertSchmidt_iff]
    refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun α => ?_)
      ((h1.mul_left 2).add (h2.mul_left 2))
    change ‖T₁ (hermiteFunLp n 1 α) + T₂ (hermiteFunLp n 1 α)‖ ^ 2 ≤ _
    have htri := norm_add_le (T₁ (hermiteFunLp n 1 α)) (T₂ (hermiteFunLp n 1 α))
    have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
    nlinarith [sq_nonneg (‖T₁ (hermiteFunLp n 1 α)‖ - ‖T₂ (hermiteFunLp n 1 α)‖)]
  refine ⟨hsum, Real.sqrt_le_iff.mpr ⟨add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), ?_⟩⟩
  refine hsum.tsum_le_of_sum_le fun s => ?_
  let u : (Fin n → ℕ) → ℝ := fun α => ‖T₁ (hermiteFunLp n 1 α)‖
  let v : (Fin n → ℕ) → ℝ := fun α => ‖T₂ (hermiteFunLp n 1 α)‖
  have h_pt : ∑ α ∈ s, ‖(T₁ + T₂) (hermiteFunLp n 1 α)‖ ^ 2 ≤
      ∑ α ∈ s, (u α ^ 2 + 2 * (u α * v α) + v α ^ 2) := by
    refine Finset.sum_le_sum fun α _ => ?_
    change ‖T₁ (hermiteFunLp n 1 α) + T₂ (hermiteFunLp n 1 α)‖ ^ 2 ≤ _
    have htri : ‖T₁ (hermiteFunLp n 1 α) + T₂ (hermiteFunLp n 1 α)‖ ≤ u α + v α :=
      norm_add_le _ _
    have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
    linarith [show (u α + v α) ^ 2 = u α ^ 2 + 2 * (u α * v α) + v α ^ 2 by ring]
  have hs1 : ∑ α ∈ s, u α ^ 2 ≤ hilbertSchmidtNormSq n T₁ :=
    h1.sum_le_tsum s fun _ _ => sq_nonneg _
  have hs2 : ∑ α ∈ s, v α ^ 2 ≤ hilbertSchmidtNormSq n T₂ :=
    h2.sum_le_tsum s fun _ _ => sq_nonneg _
  have hcs_sq : (∑ α ∈ s, u α * v α) ^ 2 ≤ hilbertSchmidtNormSq n T₁ * hilbertSchmidtNormSq n T₂ :=
    (Finset.sum_mul_sq_le_sq_mul_sq s u v).trans
      (mul_le_mul hs1 hs2 (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        (hilbertSchmidtNormSq_nonneg n T₁))
  have hcs : ∑ α ∈ s, u α * v α ≤
      Real.sqrt (hilbertSchmidtNormSq n T₁) * Real.sqrt (hilbertSchmidtNormSq n T₂) := by
    have h := Real.le_sqrt_of_sq_le hcs_sq
    rwa [Real.sqrt_mul (hilbertSchmidtNormSq_nonneg n T₁)] at h
  have hsum_split : ∑ α ∈ s, (u α ^ 2 + 2 * (u α * v α) + v α ^ 2) =
      (∑ α ∈ s, u α ^ 2) + 2 * (∑ α ∈ s, u α * v α) + (∑ α ∈ s, v α ^ 2) := by
    simp only [Finset.sum_add_distrib, Finset.mul_sum]
  have hsq1 : Real.sqrt (hilbertSchmidtNormSq n T₁) ^ 2 = hilbertSchmidtNormSq n T₁ :=
    Real.sq_sqrt (hilbertSchmidtNormSq_nonneg n T₁)
  have hsq2 : Real.sqrt (hilbertSchmidtNormSq n T₂) ^ 2 = hilbertSchmidtNormSq n T₂ :=
    Real.sq_sqrt (hilbertSchmidtNormSq_nonneg n T₂)
  linarith [h_pt, hsum_split, hs1, hs2, hcs, hsq1, hsq2,
    show (Real.sqrt (hilbertSchmidtNormSq n T₁) + Real.sqrt (hilbertSchmidtNormSq n T₂)) ^ 2 =
      Real.sqrt (hilbertSchmidtNormSq n T₁) ^ 2 +
        2 * (Real.sqrt (hilbertSchmidtNormSq n T₁) * Real.sqrt (hilbertSchmidtNormSq n T₂)) +
        Real.sqrt (hilbertSchmidtNormSq n T₂) ^ 2 by ring]

theorem isHilbertSchmidt_comp_left {n : ℕ} (T : L2Rn n →L[ℂ] L2Rn n)
    {S : L2Rn n →L[ℂ] L2Rn n} (hS : IsHilbertSchmidt n S) :
    IsHilbertSchmidt n (T.comp S) := by
  refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun α => ?_)
    (hS.mul_left (‖T‖ ^ 2))
  rw [ContinuousLinearMap.comp_apply, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (T.le_opNorm (S (hermiteFunLp n 1 α))) 2

/-! ### 2. $L^2$ Truncation Factorization and Heat Kernel Uniqueness -/

private def truncBall {n : ℕ} (f : HeisenbergGroup n → ℂ) (R : ℝ)
    (p : HeisenbergGroup n) : ℂ :=
  if heisenbergNormSq p.z + |p.s| ≤ R then f p else 0

private lemma truncBall_integrable {n : ℕ} {f : HeisenbergGroup n → ℂ} (hf : MemLp f 2 volume)
    (R : ℝ) : Integrable (truncBall f R) volume := by
  let S : Set (HeisenbergGroup n) := {p : HeisenbergGroup n | heisenbergNormSq p.z + |p.s| ≤ R}
  let χ : HeisenbergGroup n → ℂ := fun p =>
    if heisenbergNormSq p.z + |p.s| ≤ R then 1 else 0
  have hχ_meas : Measurable χ := by
    have hset : MeasurableSet S := by
      refine measurableSet_le ?_ measurable_const
      refine Measurable.add ?_ (continuous_abs.measurable.comp (HeisenbergGroup.measurable_s n))
      have hz := HeisenbergGroup.measurable_z n
      refine Finset.measurable_sum Finset.univ fun j _ => ?_
      exact ((continuous_norm.pow 2).measurable.comp ((continuous_apply j).measurable.comp hz))
    have hchi : χ = S.indicator (fun _ => (1 : ℂ)) := by
      ext p
      by_cases hp : heisenbergNormSq p.z + |p.s| ≤ R <;>
        simp [χ, S, hp]
    rw [hchi]
    exact measurable_const.indicator hset
  have hχ_l2 : MemLp χ 2 volume := by
    refine memLp_exp_decay_heisenberg hχ_meas.aestronglyMeasurable (α := 1) (C := Real.exp R)
      one_pos fun p => ?_
    dsimp only [χ]
    split_ifs with hp
    · rw [norm_one, ← Real.exp_add, Real.one_le_exp_iff]
      linarith
    · rw [norm_zero]
      positivity
  have hprod : (fun p => χ p * f p) = truncBall f R := by
    ext p
    dsimp only [χ, truncBall]
    split_ifs <;> simp
  rw [← hprod]
  exact hχ_l2.integrable_mul hf

private lemma truncBall_memLp {n : ℕ} {f : HeisenbergGroup n → ℂ} (hf : MemLp f 2 volume)
    (R : ℝ) : MemLp (truncBall f R) 2 volume := by
  have hm : AEStronglyMeasurable (truncBall f R) volume :=
    (truncBall_integrable hf R).aestronglyMeasurable
  refine (memLp_two_iff_integrable_sq_norm hm).mpr ?_
  have hsq : Integrable (fun p : HeisenbergGroup n => ‖f p‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf
  refine hsq.mono' (hm.norm.pow 2) (.of_forall fun p => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  dsimp only [truncBall]
  split_ifs <;> simp

private lemma truncBall_tendsto_l2 {n : ℕ} {f : HeisenbergGroup n → ℂ} (hf : MemLp f 2 volume) :
    Tendsto (fun R : ℕ => ∫ p : HeisenbergGroup n, ‖truncBall f (R : ℝ) p - f p‖ ^ 2)
      atTop (𝓝 0) := by
  have hbound : Integrable (fun p : HeisenbergGroup n => ‖f p‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf
  have hmeas : ∀ R : ℕ, AEStronglyMeasurable
      (fun p : HeisenbergGroup n => ‖truncBall f (R : ℝ) p - f p‖ ^ 2) volume := fun R =>
    ((truncBall_memLp hf R).sub hf).aestronglyMeasurable.norm.pow 2
  have hle : ∀ R : ℕ, ∀ᵐ p : HeisenbergGroup n,
      ‖‖truncBall f (R : ℝ) p - f p‖ ^ 2‖ ≤ ‖f p‖ ^ 2 := fun R => .of_forall fun p => by
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    dsimp only [truncBall]
    split_ifs
    · simp
    · simp
  have hlim : ∀ᵐ p : HeisenbergGroup n,
      Tendsto (fun R : ℕ => ‖truncBall f (R : ℝ) p - f p‖ ^ 2) atTop (𝓝 0) :=
    .of_forall fun p => by
      obtain ⟨N, hN⟩ := exists_nat_ge (heisenbergNormSq p.z + |p.s|)
      refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N, fun R hR => ?_⟩)
      have hp : heisenbergNormSq p.z + |p.s| ≤ (R : ℝ) := hN.trans (by exact_mod_cast hR)
      simp [truncBall, hp]
  simpa using tendsto_integral_of_dominated_convergence (fun p => ‖f p‖ ^ 2) hmeas hbound hle hlim

private lemma l2_diff_integral_le {n : ℕ} {a b c : HeisenbergGroup n → ℂ}
    (ha : MemLp a 2 volume) (hb : MemLp b 2 volume) (hc : MemLp c 2 volume) :
    ∫ p : HeisenbergGroup n, ‖a p - b p‖ ^ 2 ≤
      (2 * ∫ p : HeisenbergGroup n, ‖a p - c p‖ ^ 2) +
        (2 * ∫ p : HeisenbergGroup n, ‖b p - c p‖ ^ 2) := by
  have hi1 : Integrable (fun p => ‖a p - c p‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm (ha.sub hc).aestronglyMeasurable).mp (ha.sub hc)
  have hi2 : Integrable (fun p => ‖b p - c p‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm (hb.sub hc).aestronglyMeasurable).mp (hb.sub hc)
  have hsq : Integrable (fun p => ‖a p - b p‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm (ha.sub hb).aestronglyMeasurable).mp (ha.sub hb)
  calc ∫ p, ‖a p - b p‖ ^ 2
      ≤ ∫ p, (2 * ‖a p - c p‖ ^ 2 + 2 * ‖b p - c p‖ ^ 2) := by
        refine integral_mono hsq ((hi1.const_mul 2).add (hi2.const_mul 2)) fun p => ?_
        have htri : ‖a p - b p‖ ≤ ‖a p - c p‖ + ‖b p - c p‖ := by
          simpa only [sub_sub_sub_cancel_right] using norm_sub_le (a p - c p) (b p - c p)
        nlinarith [sq_nonneg (‖a p - c p‖ - ‖b p - c p‖), norm_nonneg (a p - b p)]
    _ = (∫ p, 2 * ‖a p - c p‖ ^ 2) + ∫ p, 2 * ‖b p - c p‖ ^ 2 :=
        integral_add (hi1.const_mul 2) (hi2.const_mul 2)
    _ = (2 * ∫ p, ‖a p - c p‖ ^ 2) + (2 * ∫ p, ‖b p - c p‖ ^ 2) := by
        rw [integral_const_mul, integral_const_mul]

private lemma aemeasurable_tsum_nat_ennreal {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : ℕ → α → ℝ≥0∞} (hf : ∀ k, AEMeasurable (f k) μ) :
    AEMeasurable (fun x => ∑' k, f k x) μ := by
  have hm : Measurable (fun x => ⨆ s : Finset ℕ, ∑ k ∈ s, (hf k).mk (f k) x) :=
    Measurable.iSup fun s => s.measurable_sum fun k _ => (hf k).measurable_mk
  refine hm.aemeasurable.congr ?_
  have hae : ∀ᵐ x ∂μ, ∀ k : ℕ, (hf k).mk (f k) x = f k x :=
    ae_all_iff.mpr fun k => (hf k).ae_eq_mk.symm
  filter_upwards [hae] with x hx
  rw [← tsum_eq_iSup_sum]
  exact tsum_congr hx

private lemma l2_truncation_seq {n : ℕ} {f g : HeisenbergGroup n → ℂ}
    (hf_l2 : MemLp f 2 volume) (hg_int : Integrable g volume)
    (hu_int : Integrable (heisenbergConv f g) volume) :
    ∃ R : ℕ → ℕ,
      (∀ k, ∫ p : HeisenbergGroup n, ‖truncBall f (R k) p - f p‖ ^ 2 ≤ (1 / 4 : ℝ) ^ k) ∧
      ∀ᵐ lam : ℝ,
        lam ≠ 0 ∧ ∃ F_lam : L2Rn n →L[ℂ] L2Rn n,
          IsHilbertSchmidt n F_lam ∧
          groupFourierTransform n (heisenbergConv f g) lam =
            F_lam.comp (groupFourierTransform n g lam) ∧
          Tendsto (fun k => hilbertSchmidtNormSq n
            (groupFourierTransform n (truncBall f (R k)) lam - F_lam)) atTop (𝓝 0) := by
  have h_tend := truncBall_tendsto_l2 hf_l2
  have hex : ∀ k : ℕ, ∃ R : ℕ,
      ∫ p : HeisenbergGroup n, ‖truncBall f (R : ℝ) p - f p‖ ^ 2 ≤ (1 / 4 : ℝ) ^ k := by
    intro k
    have hpos : (0 : ℝ) < (1 / 4 : ℝ) ^ k := by positivity
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp h_tend) ((1 / 4 : ℝ) ^ k) hpos
    refine ⟨N, ?_⟩
    have h1 := hN N le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => sq_nonneg _)] at h1
    exact h1.le
  choose R hR using hex
  refine ⟨R, hR, ?_⟩
  let fR : ℕ → HeisenbergGroup n → ℂ := fun k => truncBall f (R k : ℝ)
  have hfR_int (k : ℕ) : Integrable (fR k) volume := truncBall_integrable hf_l2 (R k : ℝ)
  have hfR_l2 (k : ℕ) : MemLp (fR k) 2 volume := truncBall_memLp hf_l2 (R k : ℝ)
  let u := heisenbergConv f g
  have hu_l2 : MemLp u 2 volume := (heisenbergConv_memLp_two hf_l2 hg_int).1
  let d_f : ℕ → HeisenbergGroup n → ℂ := fun k p => fR (k + 1) p - fR k p
  let d_u : ℕ → HeisenbergGroup n → ℂ := fun k p => heisenbergConv (fR k) g p - u p
  have hd_f_int (k : ℕ) : Integrable (d_f k) volume := (hfR_int (k + 1)).sub (hfR_int k)
  have hd_f_l2 (k : ℕ) : MemLp (d_f k) 2 volume := (hfR_l2 (k + 1)).sub (hfR_l2 k)
  have hd_u_int (k : ℕ) : Integrable (d_u k) volume :=
    ((heisenbergConv_integrable (hfR_int k) hg_int).1).sub hu_int
  have hd_u_l2 (k : ℕ) : MemLp (d_u k) 2 volume :=
    ((heisenbergConv_memLp_two (hfR_l2 k) hg_int).1).sub hu_l2
  have hd_f_bound (k : ℕ) :
      ∫ p : HeisenbergGroup n, ‖d_f k p‖ ^ 2 ≤ 3 * (1 / 4 : ℝ) ^ k := by
    have htri := l2_diff_integral_le (hfR_l2 (k + 1)) (hfR_l2 k) hf_l2
    have h1 : ∫ p : HeisenbergGroup n, ‖fR (k + 1) p - f p‖ ^ 2 ≤
        (1 / 4 : ℝ) * (1 / 4 : ℝ) ^ k := by
      simpa only [pow_succ'] using hR (k + 1)
    have h2 : ∫ p : HeisenbergGroup n, ‖fR k p - f p‖ ^ 2 ≤ (1 / 4 : ℝ) ^ k := hR k
    have hnn : (0 : ℝ) ≤ (1 / 4 : ℝ) ^ k := by positivity
    calc ∫ p : HeisenbergGroup n, ‖d_f k p‖ ^ 2
        ≤ (2 * ∫ p : HeisenbergGroup n, ‖fR (k + 1) p - f p‖ ^ 2) +
            (2 * ∫ p : HeisenbergGroup n, ‖fR k p - f p‖ ^ 2) := htri
      _ ≤ 3 * (1 / 4 : ℝ) ^ k := by linarith
  have hd_u_bound (k : ℕ) :
      ∫ p : HeisenbergGroup n, ‖d_u k p‖ ^ 2 ≤
        (∫ q : HeisenbergGroup n, ‖g q‖) ^ 2 * (1 / 4 : ℝ) ^ k := by
    have hsub : heisenbergConv (fun p => fR k p - f p) g =ᵐ[volume] d_u k :=
      heisenbergConv_sub_ae (hfR_l2 k) hf_l2 hg_int
    have hconv := heisenbergConv_memLp_two ((hfR_l2 k).sub hf_l2) hg_int
    have heq : ∫ p : HeisenbergGroup n, ‖d_u k p‖ ^ 2 =
        ∫ p : HeisenbergGroup n, ‖heisenbergConv (fun p => fR k p - f p) g p‖ ^ 2 := by
      refine integral_congr_ae ?_
      filter_upwards [hsub] with p hp
      rw [hp]
    rw [heq]
    exact hconv.2.2.trans (mul_le_mul_of_nonneg_left (hR k) (sq_nonneg _))
  have hpl_f (k : ℕ) := heisenberg_plancherel (hd_f_int k) (hd_f_l2 k)
  have hpl_u (k : ℕ) := heisenberg_plancherel (hd_u_int k) (hd_u_l2 k)
  let S_f : ℕ → ℝ → ℝ := fun k lam =>
    (2 : ℝ) ^ k * (|lam| ^ n * hilbertSchmidtNormSq n (groupFourierTransform n (d_f k) lam))
  let S_u : ℕ → ℝ → ℝ := fun k lam =>
    (2 : ℝ) ^ k * (|lam| ^ n * hilbertSchmidtNormSq n (groupFourierTransform n (d_u k) lam))
  have hSf_nn (k : ℕ) (lam : ℝ) : 0 ≤ S_f k lam :=
    mul_nonneg (pow_nonneg (by positivity) _)
      (mul_nonneg (pow_nonneg (abs_nonneg _) _) (hilbertSchmidtNormSq_nonneg n _))
  have hSu_nn (k : ℕ) (lam : ℝ) : 0 ≤ S_u k lam :=
    mul_nonneg (pow_nonneg (by positivity) _)
      (mul_nonneg (pow_nonneg (abs_nonneg _) _) (hilbertSchmidtNormSq_nonneg n _))
  have hSf_int (k : ℕ) : Integrable (S_f k) volume := (hpl_f k).1.const_mul ((2 : ℝ) ^ k)
  have hSu_int (k : ℕ) : Integrable (S_u k) volume := (hpl_u k).1.const_mul ((2 : ℝ) ^ k)
  have h_geom_lint_sum : ∀ {S : ℕ → ℝ → ℝ} {C : ℝ}, 0 ≤ C →
      (∀ k lam, 0 ≤ S k lam) →
      (∀ k, Integrable (S k) volume) →
      (∀ k, ∫ lam : ℝ, S k lam ≤ C * (1 / 2 : ℝ) ^ k) →
      ∫⁻ lam : ℝ, ∑' k : ℕ, ENNReal.ofReal (S k lam) < ⊤ := by
    intro S C _ hS_nn hS_int hS_le
    rw [lintegral_tsum (f := fun k lam => ENNReal.ofReal (S k lam)) fun k =>
      ENNReal.measurable_ofReal.comp_aemeasurable (hS_int k).aestronglyMeasurable.aemeasurable]
    have hle : (∑' k : ℕ, ∫⁻ lam : ℝ, ENNReal.ofReal (S k lam)) ≤
        ∑' k : ℕ, ENNReal.ofReal (C * (1 / 2 : ℝ) ^ k) := by
      refine tsum_le_tsum fun k => ?_
      rw [← ofReal_integral_eq_lintegral_ofReal (hS_int k) (.of_forall (hS_nn k))]
      exact ENNReal.ofReal_le_ofReal (hS_le k)
    refine lt_of_le_of_lt hle ?_
    have hsum_geo : Summable (fun k : ℕ => C * (1 / 2 : ℝ) ^ k) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left C
    rw [tsum_eq_iSup_sum]
    refine lt_of_le_of_lt (iSup_le fun s => ?_)
      (ENNReal.ofReal_lt_top (r := ∑' k : ℕ, C * (1 / 2 : ℝ) ^ k))
    rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ => by positivity)]
    exact ENNReal.ofReal_le_ofReal (hsum_geo.sum_le_tsum s fun k _ => by positivity)
  have hSf_lint_sum : ∫⁻ lam : ℝ, ∑' k : ℕ, ENNReal.ofReal (S_f k lam) < ⊤ := by
    refine h_geom_lint_sum (C := 3 * (2 * Real.pi) ^ (n + 1)) (by positivity)
      hSf_nn hSf_int fun k => ?_
    dsimp only [S_f]
    rw [integral_const_mul, (hpl_f k).2]
    have hpow : (2 : ℝ) ^ k * (1 / 4 : ℝ) ^ k = (1 / 2 : ℝ) ^ k := by
      rw [← mul_pow]; norm_num
    calc (2 : ℝ) ^ k * ((2 * Real.pi) ^ (n + 1) * ∫ p : HeisenbergGroup n, ‖d_f k p‖ ^ 2)
        ≤ (2 : ℝ) ^ k * ((2 * Real.pi) ^ (n + 1) * (3 * (1 / 4 : ℝ) ^ k)) := by
          gcongr; exact hd_f_bound k
      _ = 3 * (2 * Real.pi) ^ (n + 1) * ((2 : ℝ) ^ k * (1 / 4 : ℝ) ^ k) := by ring
      _ = 3 * (2 * Real.pi) ^ (n + 1) * (1 / 2 : ℝ) ^ k := by rw [hpow]
  have hSu_lint_sum : ∫⁻ lam : ℝ, ∑' k : ℕ, ENNReal.ofReal (S_u k lam) < ⊤ := by
    refine h_geom_lint_sum
      (C := (∫ q : HeisenbergGroup n, ‖g q‖) ^ 2 * (2 * Real.pi) ^ (n + 1))
      (by positivity) hSu_nn hSu_int fun k => ?_
    dsimp only [S_u]
    rw [integral_const_mul, (hpl_u k).2]
    have hpow : (2 : ℝ) ^ k * (1 / 4 : ℝ) ^ k = (1 / 2 : ℝ) ^ k := by
      rw [← mul_pow]; norm_num
    calc (2 : ℝ) ^ k * ((2 * Real.pi) ^ (n + 1) * ∫ p : HeisenbergGroup n, ‖d_u k p‖ ^ 2)
        ≤ (2 : ℝ) ^ k * ((2 * Real.pi) ^ (n + 1) *
            ((∫ q : HeisenbergGroup n, ‖g q‖) ^ 2 * (1 / 4 : ℝ) ^ k)) := by
          gcongr; exact hd_u_bound k
      _ = (∫ q : HeisenbergGroup n, ‖g q‖) ^ 2 * (2 * Real.pi) ^ (n + 1) *
            ((2 : ℝ) ^ k * (1 / 4 : ℝ) ^ k) := by ring
      _ = (∫ q : HeisenbergGroup n, ‖g q‖) ^ 2 * (2 * Real.pi) ^ (n + 1) *
            (1 / 2 : ℝ) ^ k := by rw [hpow]
  have hae_lam_ne : ∀ᵐ lam : ℝ, lam ≠ 0 := by
    rw [ae_iff]
    have hset : {lam : ℝ | ¬ lam ≠ 0} = {0} := by ext x; simp
    rw [hset, Real.volume_singleton]
  have hae_Sf : ∀ᵐ lam : ℝ, ∑' k : ℕ, ENNReal.ofReal (S_f k lam) ≠ ⊤ :=
    (ae_lt_top' (aemeasurable_tsum_nat_ennreal fun k =>
      ENNReal.measurable_ofReal.comp_aemeasurable (hSf_int k).aestronglyMeasurable.aemeasurable)
      hSf_lint_sum.ne).mono fun _ h => h.ne
  have hae_Su : ∀ᵐ lam : ℝ, ∑' k : ℕ, ENNReal.ofReal (S_u k lam) ≠ ⊤ :=
    (ae_lt_top' (aemeasurable_tsum_nat_ennreal fun k =>
      ENNReal.measurable_ofReal.comp_aemeasurable (hSu_int k).aestronglyMeasurable.aemeasurable)
      hSu_lint_sum.ne).mono fun _ h => h.ne
  have hae_hs_fR : ∀ᵐ lam : ℝ, ∀ k : ℕ, IsHilbertSchmidt n (groupFourierTransform n (fR k) lam) :=
    ae_all_iff.mpr fun k => ae_isHilbertSchmidt_groupFourierTransform (hfR_int k) (hfR_l2 k)
  have hae_hs_df : ∀ᵐ lam : ℝ, ∀ k : ℕ, IsHilbertSchmidt n (groupFourierTransform n (d_f k) lam) :=
    ae_all_iff.mpr fun k => ae_isHilbertSchmidt_groupFourierTransform (hd_f_int k) (hd_f_l2 k)
  have hae_hs_du : ∀ᵐ lam : ℝ, ∀ k : ℕ, IsHilbertSchmidt n (groupFourierTransform n (d_u k) lam) :=
    ae_all_iff.mpr fun k => ae_isHilbertSchmidt_groupFourierTransform (hd_u_int k) (hd_u_l2 k)
  filter_upwards [hae_lam_ne, hae_Sf, hae_Su, hae_hs_fR, hae_hs_df, hae_hs_du] with
      lam hlam_ne hSf_ne hSu_ne hhs_fR hhs_df hhs_du
  have summable_of_tsum_ofReal_ne_top :
      ∀ {h : ℕ → ℝ}, (∀ k, 0 ≤ h k) → (∑' k : ℕ, ENNReal.ofReal (h k) ≠ ⊤) → Summable h := by
    intro h hh0 hne
    refine summable_of_sum_range_le (c := (∑' k : ℕ, ENNReal.ofReal (h k)).toReal) hh0 fun N => ?_
    have hle : ENNReal.ofReal (∑ k ∈ Finset.range N, h k) ≤ ∑' k : ℕ, ENNReal.ofReal (h k) := by
      rw [ENNReal.ofReal_sum_of_nonneg fun k _ => hh0 k]
      exact sum_le_tsum (Finset.range N)
    have htr := ENNReal.toReal_mono hne hle
    rwa [ENNReal.toReal_ofReal (Finset.sum_nonneg fun k _ => hh0 k)] at htr
  have hSf_sum : Summable (fun k : ℕ => S_f k lam) :=
    summable_of_tsum_ofReal_ne_top (fun k => hSf_nn k lam) hSf_ne
  have hSu_sum : Summable (fun k : ℕ => S_u k lam) :=
    summable_of_tsum_ofReal_ne_top (fun k => hSu_nn k lam) hSu_ne
  let F : ℕ → L2Rn n →L[ℂ] L2Rn n := fun k => groupFourierTransform n (fR k) lam
  let G : ℕ → L2Rn n →L[ℂ] L2Rn n := fun k => F (k + 1) - F k
  have hG_eq (k : ℕ) : G k = groupFourierTransform n (d_f k) lam := by
    dsimp only [G, F, d_f]
    exact (groupFourierTransform_sub (hfR_int (k + 1)) (hfR_int k) lam).symm
  have hG_hs (k : ℕ) : IsHilbertSchmidt n (G k) := by rw [hG_eq k]; exact hhs_df k
  let a : ℕ → ℝ := fun k => Real.sqrt (hilbertSchmidtNormSq n (G k))
  have ha_nn (k : ℕ) : 0 ≤ a k := Real.sqrt_nonneg _
  have ha_sum : Summable a := by
    have hlam_pos : 0 < |lam| ^ n := pow_pos (abs_pos.mpr hlam_ne) n
    have hgeom : Summable (fun k : ℕ =>
        (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ k + |lam|⁻¹ ^ n * S_f k lam)) :=
      ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).add
        (hSf_sum.mul_left (|lam|⁻¹ ^ n))).mul_left (1 / 2 : ℝ)
    refine Summable.of_nonneg_of_le ha_nn (fun k => ?_) hgeom
    have ha_sq : (2 : ℝ) ^ k * (a k) ^ 2 = |lam|⁻¹ ^ n * S_f k lam := by
      dsimp only [a, S_f]
      rw [hG_eq k, Real.sq_sqrt (hilbertSchmidtNormSq_nonneg n _)]
      have hne : |lam| ^ n ≠ 0 := hlam_pos.ne'
      rw [inv_pow]
      field_simp [hne]
    have hu : 2 * ((Real.sqrt 2)⁻¹ ^ k * ((Real.sqrt 2) ^ k * a k)) ≤
        ((Real.sqrt 2)⁻¹ ^ k) ^ 2 + ((Real.sqrt 2) ^ k * a k) ^ 2 := by
      nlinarith [sq_nonneg ((Real.sqrt 2)⁻¹ ^ k - (Real.sqrt 2) ^ k * a k)]
    have h1 : (Real.sqrt 2)⁻¹ ^ k * ((Real.sqrt 2) ^ k * a k) = a k := by
      rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ (Real.sqrt_pos.mpr two_pos).ne', one_pow, one_mul]
    have h2 : ((Real.sqrt 2)⁻¹ ^ k) ^ 2 = (1 / 2 : ℝ) ^ k := by
      rw [← pow_mul, mul_comm k 2, pow_mul, inv_pow, Real.sq_sqrt (by norm_num), one_div]
    have h3 : ((Real.sqrt 2) ^ k * a k) ^ 2 = (2 : ℝ) ^ k * (a k) ^ 2 := by
      rw [mul_pow, ← pow_mul, mul_comm k 2, pow_mul, Real.sq_sqrt (by norm_num)]
    rw [h1, h2, h3, ha_sq] at hu
    linarith
  have hG_norm (k : ℕ) : ‖G k‖ ≤ a k := opNorm_le_sqrt_hilbertSchmidtNormSq (hG_hs k)
  have hG_sum : Summable G := ha_sum.of_norm_bounded hG_norm
  let F_lam : L2Rn n →L[ℂ] L2Rn n := F 0 + ∑' k : ℕ, G k
  have hF_tend : Tendsto F atTop (𝓝 F_lam) := by
    have hsum := hG_sum.hasSum.tendsto_sum_nat
    have hadd := tendsto_const_nhds (x := F 0) |>.add hsum
    refine hadd.congr fun m => ?_
    change F 0 + ∑ k ∈ Finset.range m, (F (k + 1) - F k) = F m
    rw [Finset.sum_range_sub]
    abel
  have hdiff_hs : ∀ k m : ℕ, k ≤ m →
      IsHilbertSchmidt n (F m - F k) ∧
        Real.sqrt (hilbertSchmidtNormSq n (F m - F k)) ≤ ∑ j ∈ Finset.Ico k m, a j := by
    intro k m hkm
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkm
    induction d with
    | zero =>
      simp only [Nat.add_zero, sub_self, Finset.Ico_self, Finset.sum_empty]
      refine ⟨?_, ?_⟩
      · simp [isHilbertSchmidt_iff, summable_zero]
      · simp [hilbertSchmidtNormSq_def]
    | succ d ih =>
      have ih' := ih (Nat.le_add_right k d)
      have hsplit : F (k + (d + 1)) - F k = (F (k + d) - F k) + G (k + d) := by
        change F (k + (d + 1)) - F k = (F (k + d) - F k) + (F (k + d + 1) - F (k + d))
        rw [Nat.add_assoc k d 1]
        abel
      rw [hsplit]
      have htri := hs_sqrt_triangle ih'.1 (hG_hs (k + d))
      refine ⟨htri.1, htri.2.trans ?_⟩
      have hico : Finset.Ico k (k + (d + 1)) = insert (k + d) (Finset.Ico k (k + d)) := by
        ext j
        simp only [Finset.mem_insert, Finset.mem_Ico]
        omega
      rw [hico, Finset.sum_insert (by simp only [Finset.mem_Ico]; omega)]
      linarith [ih'.2]
  let tail : ℕ → ℝ := fun k => ∑' j : ℕ, a (j + k)
  have htail_tend : Tendsto tail atTop (𝓝 0) := by
    have hshift : ∀ k : ℕ, tail k = (∑' j : ℕ, a j) - ∑ j ∈ Finset.range k, a j := by
      intro k
      have hadd_ts := Summable.sum_add_tsum_nat_add k ha_sum
      have hcomm : (∑' j : ℕ, a (j + k)) = ∑' j : ℕ, a (k + j) := by
        congr 1; ext j; rw [Nat.add_comm]
      dsimp only [tail]
      rw [hcomm]
      linarith
    have htail_eq : tail = fun k => (∑' j : ℕ, a j) - ∑ j ∈ Finset.range k, a j := funext hshift
    rw [htail_eq]
    have ht := ha_sum.hasSum.tendsto_sum_nat
    simpa only [sub_self] using (tendsto_const_nhds (x := ∑' j : ℕ, a j)).sub ht
  have hFk_Fl_hs (k : ℕ) : IsHilbertSchmidt n (F k - F_lam) ∧
      hilbertSchmidtNormSq n (F k - F_lam) ≤ (tail k) ^ 2 := by
    have hfin : ∀ s : Finset (Fin n → ℕ),
        ∑ α ∈ s, ‖(F k - F_lam) (hermiteFunLp n 1 α)‖ ^ 2 ≤ (tail k) ^ 2 := by
      intro s
      have h_eval (α : Fin n → ℕ) :
          Tendsto (fun m : ℕ => ‖(F m - F k) (hermiteFunLp n 1 α)‖ ^ 2)
            atTop (𝓝 (‖(F_lam - F k) (hermiteFunLp n 1 α)‖ ^ 2)) := by
        have hsub : Tendsto (fun m => F m - F k) atTop (𝓝 (F_lam - F k)) :=
          hF_tend.sub tendsto_const_nhds
        have hev : Tendsto (fun m : ℕ => (F m - F k) (hermiteFunLp n 1 α))
            atTop (𝓝 ((F_lam - F k) (hermiteFunLp n 1 α))) :=
          ((ContinuousLinearMap.apply ℂ (L2Rn n) (hermiteFunLp n 1 α)).continuous.tendsto _).comp
            hsub
        exact hev.norm.pow 2
      have hlim : Tendsto (fun m : ℕ => ∑ α ∈ s, ‖(F m - F k) (hermiteFunLp n 1 α)‖ ^ 2)
          atTop (𝓝 (∑ α ∈ s, ‖(F_lam - F k) (hermiteFunLp n 1 α)‖ ^ 2)) := by
        induction s using Finset.induction with
        | empty => simp
        | insert α s' hα ih =>
          simp only [Finset.sum_insert hα]
          exact (h_eval α).add ih
      have hle_m : ∀ᶠ m : ℕ in atTop,
          ∑ α ∈ s, ‖(F m - F k) (hermiteFunLp n 1 α)‖ ^ 2 ≤ (tail k) ^ 2 := by
        refine eventually_atTop.mpr ⟨k, fun m hm => ?_⟩
        have hsub := hdiff_hs k m hm
        have hs_le : ∑ α ∈ s, ‖(F m - F k) (hermiteFunLp n 1 α)‖ ^ 2 ≤
            hilbertSchmidtNormSq n (F m - F k) :=
          hsub.1.sum_le_tsum s fun α _ => sq_nonneg _
        have hico_le : ∑ j ∈ Finset.Ico k m, a j ≤ tail k := by
          have hsub_sum : ∑ j ∈ Finset.Ico k m, a j = ∑ j ∈ Finset.range (m - k), a (j + k) := by
            refine Finset.sum_bij (fun j _ => j - k) ?_ ?_ ?_ ?_
            · intro j hj; simp only [Finset.mem_Ico] at hj; simp only [Finset.mem_range]; omega
            · intro j₁ hj₁ j₂ hj₂ h; simp only [Finset.mem_Ico] at hj₁ hj₂; omega
            · intro j hj; simp only [Finset.mem_range] at hj
              refine ⟨j + k, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
            · intro j hj; simp only [Finset.mem_Ico] at hj; congr 1; omega
          rw [hsub_sum]
          exact (ha_sum.comp_injective (add_left_injective k)).sum_le_tsum _ fun j _ => ha_nn _
        have hsq_le : hilbertSchmidtNormSq n (F m - F k) ≤ (tail k) ^ 2 := by
          rw [← Real.sq_sqrt (hilbertSchmidtNormSq_nonneg n _)]
          exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (hsub.2.trans hico_le) 2
        exact hs_le.trans hsq_le
      have hres := le_of_tendsto hlim hle_m
      have hneg : (∑ α ∈ s, ‖(F_lam - F k) (hermiteFunLp n 1 α)‖ ^ 2) =
          ∑ α ∈ s, ‖(F k - F_lam) (hermiteFunLp n 1 α)‖ ^ 2 := by
        refine Finset.sum_congr rfl fun α _ => ?_
        change ‖F_lam (hermiteFunLp n 1 α) - F k (hermiteFunLp n 1 α)‖ ^ 2 =
          ‖F k (hermiteFunLp n 1 α) - F_lam (hermiteFunLp n 1 α)‖ ^ 2
        rw [norm_sub_rev]
      rwa [hneg] at hres
    have hsum_k : Summable (fun α : Fin n → ℕ => ‖(F k - F_lam) (hermiteFunLp n 1 α)‖ ^ 2) :=
      summable_of_sum_le (fun _ => sq_nonneg _) hfin
    exact ⟨hsum_k, hsum_k.tsum_le_of_sum_le hfin⟩
  have hFl_hs : IsHilbertSchmidt n F_lam := by
    have heq : F_lam = F 0 + (-(F 0 - F_lam)) := by abel
    have hneg : IsHilbertSchmidt n (-(F 0 - F_lam)) := by
      rw [isHilbertSchmidt_iff]
      have h0 := (hFk_Fl_hs 0).1
      rw [isHilbertSchmidt_iff] at h0
      refine h0.congr fun α => ?_
      simp only [neg_apply, norm_neg]
    rw [heq]
    exact (hs_sqrt_triangle (hhs_fR 0) hneg).1
  have hu_tend_op : Tendsto
      (fun k => groupFourierTransform n (heisenbergConv (fR k) g) lam)
      atTop (𝓝 (groupFourierTransform n u lam)) := by
    have hdu_tend : Tendsto (fun k => hilbertSchmidtNormSq n (groupFourierTransform n (d_u k) lam))
        atTop (𝓝 0) := by
      have hSu_tend : Tendsto (fun k => S_u k lam) atTop (𝓝 0) := hSu_sum.tendsto_atTop_zero
      have hlam_pos : 0 < |lam| ^ n := pow_pos (abs_pos.mpr hlam_ne) n
      have hle : ∀ k, hilbertSchmidtNormSq n (groupFourierTransform n (d_u k) lam) ≤
          |lam|⁻¹ ^ n * S_u k lam := by
        intro k
        dsimp only [S_u]
        have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
        have hnn : 0 ≤ |lam| ^ n * hilbertSchmidtNormSq n (groupFourierTransform n (d_u k) lam) :=
          mul_nonneg (pow_nonneg (abs_nonneg _) _) (hilbertSchmidtNormSq_nonneg n _)
        calc hilbertSchmidtNormSq n (groupFourierTransform n (d_u k) lam)
            = |lam|⁻¹ ^ n * (|lam| ^ n *
                hilbertSchmidtNormSq n (groupFourierTransform n (d_u k) lam)) := by
              rw [← mul_assoc, inv_pow, inv_mul_cancel₀ hlam_pos.ne', one_mul]
          _ ≤ |lam|⁻¹ ^ n * ((2 : ℝ) ^ k * (|lam| ^ n *
                hilbertSchmidtNormSq n (groupFourierTransform n (d_u k) lam))) :=
              mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hnn h1) (by positivity)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa using hSu_tend.const_mul (|lam|⁻¹ ^ n))
        (fun k => hilbertSchmidtNormSq_nonneg n _) hle
    have hdu_norm : Tendsto (fun k => ‖groupFourierTransform n (d_u k) lam‖) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa using hdu_tend.sqrt) (fun _ => norm_nonneg _) fun k =>
        opNorm_le_sqrt_hilbertSchmidtNormSq (hhs_du k)
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine hdu_norm.congr fun k => ?_
    dsimp only [d_u]
    rw [groupFourierTransform_sub ((heisenbergConv_integrable (hfR_int k) hg_int).1) hu_int lam]
  have hu_tend_comp : Tendsto
      (fun k => groupFourierTransform n (heisenbergConv (fR k) g) lam)
      atTop (𝓝 (F_lam.comp (groupFourierTransform n g lam))) := by
    have heq : (fun k => groupFourierTransform n (heisenbergConv (fR k) g) lam) =
        fun k => (F k).comp (groupFourierTransform n g lam) := by
      ext1 k
      exact groupFourierTransform_heisenbergConv (hfR_int k) hg_int lam
    rw [heq]
    have hcomp_cont : Continuous (fun T : L2Rn n →L[ℂ] L2Rn n =>
        T.comp (groupFourierTransform n g lam)) :=
      (ContinuousLinearMap.compL ℂ (L2Rn n) (L2Rn n) (L2Rn n)).continuous₂.comp
        (continuous_id.prodMk continuous_const)
    exact hcomp_cont.tendsto F_lam |>.comp hF_tend
  have hu_fac : groupFourierTransform n u lam = F_lam.comp (groupFourierTransform n g lam) :=
    tendsto_nhds_unique hu_tend_op hu_tend_comp
  have hhs_tend : Tendsto (fun k => hilbertSchmidtNormSq n (F k - F_lam)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using htail_tend.pow 2)
      (fun k => hilbertSchmidtNormSq_nonneg n _)
      (fun k => (hFk_Fl_hs k).2)
  exact ⟨hlam_ne, F_lam, hFl_hs, hu_fac, hhs_tend⟩

theorem l2_conv_factorization {n : ℕ} {f g : HeisenbergGroup n → ℂ}
    (hf_l2 : MemLp f 2 volume) (hg_int : Integrable g volume)
    (hu_int : Integrable (heisenbergConv f g) volume) :
    ∀ᵐ lam : ℝ,
      lam ≠ 0 ∧ ∃ F_lam : L2Rn n →L[ℂ] L2Rn n,
        IsHilbertSchmidt n F_lam ∧
        groupFourierTransform n (heisenbergConv f g) lam =
          F_lam.comp (groupFourierTransform n g lam) := by
  obtain ⟨_, _, hae⟩ := l2_truncation_seq hf_l2 hg_int hu_int
  filter_upwards [hae] with lam ⟨hlam, F_lam, hFl_hs, hfac, _⟩
  exact ⟨hlam, F_lam, hFl_hs, hfac⟩

theorem ae_zero_of_conv_hermite_range {n : ℕ} {g f : HeisenbergGroup n → ℂ}
    (hf_l2 : MemLp f 2 volume) (hg_int : Integrable g volume)
    (hu : heisenbergConv f g =ᵐ[volume] 0)
    (hrange : ∀ᵐ lam : ℝ, lam ≠ 0 → ∀ α : Fin n → ℕ,
      hermiteFunLp n |lam| α ∈ Set.range (groupFourierTransform n g lam)) :
    f =ᵐ[volume] 0 := by
  have hu_int : Integrable (heisenbergConv f g) volume :=
    (integrable_zero _ _ _).congr hu.symm
  obtain ⟨R, hR, hae⟩ := l2_truncation_seq hf_l2 hg_int hu_int
  let fR : ℕ → HeisenbergGroup n → ℂ := fun k => truncBall f (R k : ℝ)
  have hfR_int (k : ℕ) : Integrable (fR k) volume := truncBall_integrable hf_l2 (R k : ℝ)
  have hfR_l2 (k : ℕ) : MemLp (fR k) 2 volume := truncBall_memLp hf_l2 (R k : ℝ)
  have hae_Fk_tend : ∀ᵐ lam : ℝ,
      Tendsto (fun k => hilbertSchmidtNormSq n (groupFourierTransform n (fR k) lam))
        atTop (𝓝 0) := by
    filter_upwards [hae, hrange] with lam ⟨hlam_ne, F_lam, _, hfac, htend⟩ hlam_range
    have hu_zero : groupFourierTransform n (heisenbergConv f g) lam = 0 := by
      rw [groupFourierTransform_ae_eq hu_int (integrable_zero _ _ _) hu lam,
        groupFourierTransform_zero]
    rw [hu_zero] at hfac
    have hFl_zero : F_lam = 0 := by
      let b := hermiteBasis n |lam| (abs_ne_zero.mpr hlam_ne)
      ext1 φ
      rw [zero_apply]
      refine ext_inner_left ℂ fun ψ => ?_
      rw [inner_zero_right]
      have hadj_zero : F_lam.adjoint ψ = 0 := by
        apply b.repr.injective
        ext1
        funext α
        rw [map_zero, lp.coeFn_zero, Pi.zero_apply]
        rw [HilbertBasis.repr_apply_apply]
        dsimp only [b]
        rw [coe_hermiteBasis]
        change ⟪hermiteFunLp n |lam| α, F_lam.adjoint ψ⟫_ℂ = 0
        rw [ContinuousLinearMap.adjoint_inner_right]
        have hF_α : F_lam (hermiteFunLp n |lam| α) = 0 := by
          obtain ⟨χ, hχ⟩ := hlam_range hlam_ne α
          have hev := congrFun (congrArg DFunLike.coe hfac) χ
          rw [zero_apply, ContinuousLinearMap.comp_apply, hχ] at hev
          exact hev.symm
        rw [hF_α, inner_zero_left]
      rw [← ContinuousLinearMap.adjoint_inner_left, hadj_zero, inner_zero_left]
    simpa only [hFl_zero, sub_zero] using htend
  have hfR_norm_le (k : ℕ) : ∫ p : HeisenbergGroup n, ‖fR k p‖ ^ 2 ≤ 2 * (1 / 4 : ℝ) ^ k := by
    have h_l2_diff (m : ℕ) :
        ∫ p : HeisenbergGroup n, ‖fR m p - fR k p‖ ^ 2 ≤
          2 * (1 / 4 : ℝ) ^ m + 2 * (1 / 4 : ℝ) ^ k := by
      have hm : ∫ p : HeisenbergGroup n, ‖fR m p - f p‖ ^ 2 ≤ (1 / 4 : ℝ) ^ m := hR m
      have hk : ∫ p : HeisenbergGroup n, ‖fR k p - f p‖ ^ 2 ≤ (1 / 4 : ℝ) ^ k := hR k
      have htri := l2_diff_integral_le (hfR_l2 m) (hfR_l2 k) hf_l2
      linarith
    have hpl_k := heisenberg_plancherel (hfR_int k) (hfR_l2 k)
    have hae_hs_k := ae_isHilbertSchmidt_groupFourierTransform (hfR_int k) (hfR_l2 k)
    have hae_hs_m :
        ∀ᵐ lam : ℝ, ∀ m : ℕ, IsHilbertSchmidt n (groupFourierTransform n (fR m) lam) :=
      ae_all_iff.mpr fun m => ae_isHilbertSchmidt_groupFourierTransform (hfR_int m) (hfR_l2 m)
    let fn : ℕ → ℝ → ℝ≥0∞ := fun m lam => ENNReal.ofReal
      (|lam| ^ n * hilbertSchmidtNormSq n (groupFourierTransform n (fR m - fR k) lam))
    have hpl_fk :
        ∫ lam : ℝ, |lam| ^ n * hilbertSchmidtNormSq n (groupFourierTransform n (fR k) lam) ≤
          (2 * Real.pi) ^ (n + 1) * (2 * (1 / 4 : ℝ) ^ k) := by
      have hae_lim : ∀ᵐ lam : ℝ,
          Tendsto (fun m : ℕ =>
            |lam| ^ n * hilbertSchmidtNormSq n (groupFourierTransform n (fR m - fR k) lam))
            atTop
            (𝓝 (|lam| ^ n * hilbertSchmidtNormSq n (groupFourierTransform n (fR k) lam))) := by
        filter_upwards [hae_Fk_tend, hae_hs_k, hae_hs_m] with lam hFm_tend hhs_k hhs_m
        have hneg_k : IsHilbertSchmidt n (-(groupFourierTransform n (fR k) lam)) := by
          simpa [isHilbertSchmidt_iff] using hhs_k
        have hsqrt_eq (m : ℕ) :
            Real.sqrt (hilbertSchmidtNormSq n (groupFourierTransform n (fR k) lam)) -
              Real.sqrt (hilbertSchmidtNormSq n (groupFourierTransform n (fR m) lam)) ≤
              Real.sqrt (hilbertSchmidtNormSq n (groupFourierTransform n (fR m - fR k) lam)) ∧
            Real.sqrt (hilbertSchmidtNormSq n (groupFourierTransform n (fR m - fR k) lam)) ≤
              Real.sqrt (hilbertSchmidtNormSq n (groupFourierTransform n (fR k) lam)) +
                Real.sqrt (hilbertSchmidtNormSq n (groupFourierTransform n (fR m) lam)) := by
          have hsub_eq : groupFourierTransform n (fR m - fR k) lam =
              groupFourierTransform n (fR m) lam - groupFourierTransform n (fR k) lam :=
            groupFourierTransform_sub (hfR_int m) (hfR_int k) lam
          have hhs_mk : IsHilbertSchmidt n (groupFourierTransform n (fR m - fR k) lam) := by
            rw [hsub_eq, sub_eq_add_neg]; exact (hs_sqrt_triangle (hhs_m m) hneg_k).1
          have htri1 := hs_sqrt_triangle (hhs_m m) hneg_k
          have heq1 : groupFourierTransform n (fR m) lam + (-groupFourierTransform n (fR k) lam) =
              groupFourierTransform n (fR m - fR k) lam := by rw [hsub_eq]; abel
          have hneg_mk : IsHilbertSchmidt n (-groupFourierTransform n (fR m - fR k) lam) := by
            simpa [isHilbertSchmidt_iff] using hhs_mk
          have htri2 := hs_sqrt_triangle (hhs_m m) hneg_mk
          have heq2 :
              groupFourierTransform n (fR m) lam + (-groupFourierTransform n (fR m - fR k) lam) =
                groupFourierTransform n (fR k) lam := by rw [hsub_eq]; abel
          have hns1 : hilbertSchmidtNormSq n (-groupFourierTransform n (fR k) lam) =
              hilbertSchmidtNormSq n (groupFourierTransform n (fR k) lam) := by
            simp [hilbertSchmidtNormSq_def]
          have hns2 : hilbertSchmidtNormSq n (-groupFourierTransform n (fR m - fR k) lam) =
              hilbertSchmidtNormSq n (groupFourierTransform n (fR m - fR k) lam) := by
            simp [hilbertSchmidtNormSq_def]
          rw [heq1, hns1] at htri1
          rw [heq2, hns2] at htri2
          exact ⟨by linarith [htri2.2], by linarith [htri1.2]⟩
        have hsqrt_tend : Tendsto (fun m : ℕ =>
            Real.sqrt (hilbertSchmidtNormSq n (groupFourierTransform n (fR m - fR k) lam)))
            atTop (𝓝 (Real.sqrt (hilbertSchmidtNormSq n (groupFourierTransform n (fR k) lam)))) :=
          tendsto_of_tendsto_of_tendsto_of_le_of_le
            (by simpa using tendsto_const_nhds.sub hFm_tend.sqrt)
            (by simpa using tendsto_const_nhds.add hFm_tend.sqrt)
            (fun m => (hsqrt_eq m).1) (fun m => (hsqrt_eq m).2)
        have hsq_tend : Tendsto (fun m : ℕ =>
            hilbertSchmidtNormSq n (groupFourierTransform n (fR m - fR k) lam))
            atTop (𝓝 (hilbertSchmidtNormSq n (groupFourierTransform n (fR k) lam))) := by
          simpa only [Real.sq_sqrt (hilbertSchmidtNormSq_nonneg n _)] using hsqrt_tend.pow 2
        exact hsq_tend.const_mul (|lam| ^ n)
      have hfatou : ∫⁻ lam : ℝ, ENNReal.ofReal
          (|lam| ^ n * hilbertSchmidtNormSq n (groupFourierTransform n (fR k) lam)) ≤
          atTop.liminf fun m : ℕ => ∫⁻ lam : ℝ, fn m lam := by
        have hliminf_ae : (fun lam : ℝ => ENNReal.ofReal
            (|lam| ^ n * hilbertSchmidtNormSq n (groupFourierTransform n (fR k) lam))) ≤ᵐ[volume]
            fun lam => atTop.liminf (fun m => fn m lam) := by
          filter_upwards [hae_lim] with lam hlam
          have hfn_t : Tendsto (fun m => fn m lam) atTop (𝓝 (ENNReal.ofReal
              (|lam| ^ n * hilbertSchmidtNormSq n (groupFourierTransform n (fR k) lam)))) :=
            ENNReal.continuous_ofReal.tendsto _ |>.comp hlam
          exact hfn_t.liminf_eq.ge
        refine (lintegral_mono_ae hliminf_ae).trans ?_
        exact lintegral_liminf_le' fun m =>
          ENNReal.measurable_ofReal.comp_aemeasurable
            ((heisenberg_plancherel ((hfR_int m).sub (hfR_int k))
              ((hfR_l2 m).sub (hfR_l2 k))).1.aestronglyMeasurable.aemeasurable)
      have hrhs_lim : Tendsto (fun m : ℕ => ENNReal.ofReal
          ((2 * Real.pi) ^ (n + 1) * (2 * (1 / 4 : ℝ) ^ m + 2 * (1 / 4 : ℝ) ^ k)))
          atTop (𝓝 (ENNReal.ofReal ((2 * Real.pi) ^ (n + 1) * (2 * (1 / 4 : ℝ) ^ k)))) := by
        have hgeom : Tendsto (fun m : ℕ => (1 / 4 : ℝ) ^ m) atTop (𝓝 0) :=
          tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
        refine ENNReal.continuous_ofReal.tendsto _ |>.comp ?_
        simpa using (tendsto_const_nhds.mul ((hgeom.const_mul 2).add tendsto_const_nhds))
      have hm_le (m : ℕ) : ∫⁻ lam : ℝ, fn m lam ≤ ENNReal.ofReal
          ((2 * Real.pi) ^ (n + 1) * (2 * (1 / 4 : ℝ) ^ m + 2 * (1 / 4 : ℝ) ^ k)) := by
        have hpl_mk := heisenberg_plancherel ((hfR_int m).sub (hfR_int k))
          ((hfR_l2 m).sub (hfR_l2 k))
        dsimp only [fn]
        rw [← ofReal_integral_eq_lintegral_ofReal hpl_mk.1 (.of_forall fun lam =>
          mul_nonneg (pow_nonneg (abs_nonneg _) _) (hilbertSchmidtNormSq_nonneg n _)),
          hpl_mk.2]
        exact ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_left (h_l2_diff m) (by positivity))
      have hfatou_le : ∫⁻ lam : ℝ, ENNReal.ofReal
          (|lam| ^ n * hilbertSchmidtNormSq n (groupFourierTransform n (fR k) lam)) ≤
          ENNReal.ofReal ((2 * Real.pi) ^ (n + 1) * (2 * (1 / 4 : ℝ) ^ k)) := by
        refine hfatou.trans ?_
        rw [← hrhs_lim.liminf_eq]
        exact liminf_le_liminf (.of_forall hm_le)
      rw [← ofReal_integral_eq_lintegral_ofReal hpl_k.1 (.of_forall fun lam =>
        mul_nonneg (pow_nonneg (abs_nonneg _) _) (hilbertSchmidtNormSq_nonneg n _))] at hfatou_le
      have hpos_r : 0 ≤ (2 * Real.pi) ^ (n + 1) * (2 * (1 / 4 : ℝ) ^ k) := by positivity
      exact (ENNReal.ofReal_le_ofReal_iff hpos_r).mp hfatou_le
    rw [hpl_k.2] at hpl_fk
    have hpi_pos : (0 : ℝ) < (2 * Real.pi) ^ (n + 1) := by positivity
    exact le_of_mul_le_mul_left hpl_fk hpi_pos
  have hf_norm_le (k : ℕ) : ∫ p : HeisenbergGroup n, ‖f p‖ ^ 2 ≤ 6 * (1 / 4 : ℝ) ^ k := by
    have hsq := l2_diff_integral_le hf_l2 (MemLp.zero) (hfR_l2 k)
    simp only [Pi.zero_apply, sub_zero, zero_sub, norm_neg] at hsq
    have hk : ∫ p : HeisenbergGroup n, ‖f p - fR k p‖ ^ 2 ≤ (1 / 4 : ℝ) ^ k := by
      have heq : (fun p => ‖f p - fR k p‖ ^ 2) = fun p => ‖truncBall f (R k : ℝ) p - f p‖ ^ 2 :=
        funext fun p => by dsimp only [fR]; rw [norm_sub_rev]
      rw [heq]
      exact hR k
    have hk2 := hfR_norm_le k
    calc ∫ p : HeisenbergGroup n, ‖f p‖ ^ 2
        ≤ (2 * ∫ p : HeisenbergGroup n, ‖f p - fR k p‖ ^ 2) +
            (2 * ∫ p : HeisenbergGroup n, ‖fR k p‖ ^ 2) := hsq
      _ ≤ 6 * (1 / 4 : ℝ) ^ k := by linarith
  have hf_int_zero : ∫ p : HeisenbergGroup n, ‖f p‖ ^ 2 = 0 := by
    have hgeom : Tendsto (fun k : ℕ => 6 * (1 / 4 : ℝ) ^ k) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 4 : ℝ))
        (by norm_num) (by norm_num)).const_mul 6
    exact le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds hgeom hf_norm_le)
      (integral_nonneg fun _ => sq_nonneg _)
  have hsq_int : Integrable (fun p : HeisenbergGroup n => ‖f p‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm hf_l2.aestronglyMeasurable).mp hf_l2
  have hae_sq : (fun p : HeisenbergGroup n => ‖f p‖ ^ 2) =ᵐ[volume] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (.of_forall fun _ => sq_nonneg _) hsq_int).mp hf_int_zero
  filter_upwards [hae_sq] with p hp
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hp)

theorem ae_zero_of_conv_heatKernel {n : ℕ} (hn : 0 < n) {t : ℝ} (ht : 0 < t)
    {f : HeisenbergGroup n → ℂ} (hf_l2 : MemLp f 2 volume)
    (hu : heisenbergConv f (fun p => (heatKernel n t p : ℂ)) =ᵐ[volume] 0) :
    f =ᵐ[volume] 0 := by
  let g : HeisenbergGroup n → ℂ := fun p => (heatKernel n t p : ℂ)
  have hg_int : Integrable g volume := heatKernel_integrable hn ht
  refine ae_zero_of_conv_hermite_range hf_l2 hg_int hu (.of_forall fun lam hlam_ne α => ?_)
  have hg_eq : groupFourierTransform n g lam = expNegTHarmite n lam t := by
    rw [groupFourierTransform_eq_weylTransform_centralFourier hg_int lam]
    have hcf : centralFourier g (lam : ℂ) = heatKernelCentral n t lam := by
      ext z; exact centralFourier_heatKernel hn ht lam z
    rw [hcf, weylTransform_heatKernelCentral ht hlam_ne]
  let c : ℂ := (Real.exp (t * ((2 * multiIndexLen α + n : ℕ) : ℝ) * |lam|) : ℂ)
  refine ⟨c • hermiteFunLp n |lam| α, ?_⟩
  rw [hg_eq, map_smul, expNegTHarmite_hermiteFunLp hlam_ne ht.le α, smul_smul,
    ← Complex.ofReal_mul, ← Real.exp_add]
  have h0 : t * ((2 * multiIndexLen α + n : ℕ) : ℝ) * |lam| +
      -t * ((2 * multiIndexLen α + n : ℕ) : ℝ) * |lam| = 0 := by ring
  rw [h0, Real.exp_zero, Complex.ofReal_one, one_smul]

/-! ### 3. Strip Analyticity and Interval-Vanishing Uniqueness for Central Fourier Transform -/

private lemma integrable_rexp_neg_abs {η : ℝ} (hη : 0 < η) :
    Integrable (fun s : ℝ => Real.exp (-η * |s|)) volume := by
  have hIoi : IntegrableOn (fun x : ℝ => Real.exp (-η * x)) (Ioi 0) volume :=
    integrableOn_exp_mul_Ioi (by linarith) 0
  have hIic : IntegrableOn (fun x : ℝ => Real.exp (η * x)) (Iic 0) volume :=
    integrableOn_exp_mul_Iic hη 0
  rw [← integrableOn_univ, (Iic_union_Ioi (a := (0 : ℝ))).symm]
  refine IntegrableOn.union ?_ ?_
  · refine hIic.congr_fun (fun x hx => ?_) measurableSet_Iic
    rw [abs_of_nonpos hx]; ring_nf
  · refine hIoi.congr_fun (fun x hx => ?_) measurableSet_Ioi
    rw [abs_of_pos hx]

private lemma integrable_abs_mul_rexp_neg_abs {η : ℝ} (hη : 0 < η) :
    Integrable (fun s : ℝ => |s| * Real.exp (-η * |s|)) volume := by
  have hhalf : 0 < η / 2 := half_pos hη
  refine ((integrable_rexp_neg_abs hhalf).const_mul (2 / η)).mono' ?_ (.of_forall fun s => ?_)
  · exact (continuous_abs.mul (continuous_const.mul continuous_abs).rexp).aestronglyMeasurable
  · rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le)]
    have hexp_le : (η / 2) * |s| ≤ Real.exp ((η / 2) * |s|) := by
      linarith [Real.add_one_le_exp ((η / 2) * |s|)]
    have h1 : |s| ≤ (2 / η) * Real.exp ((η / 2) * |s|) := by
      calc |s| = (2 / η) * ((η / 2) * |s|) := by field_simp [hη.ne']
        _ ≤ (2 / η) * Real.exp ((η / 2) * |s|) := mul_le_mul_of_nonneg_left hexp_le (by positivity)
    calc |s| * Real.exp (-η * |s|)
        ≤ ((2 / η) * Real.exp ((η / 2) * |s|)) * Real.exp (-η * |s|) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = (2 / η) * Real.exp (-(η / 2) * |s|) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring

theorem differentiableOn_centralFourier {n : ℕ} {u : HeisenbergGroup n → ℂ}
    {a C : ℝ} (ha : 0 < a)
    (hu : ∀ p : HeisenbergGroup n,
      ‖u p‖ ≤ C * Real.exp (-a * (heisenbergNormSq p.z + |p.s|)))
    (z : Fin n → ℂ) (hz_meas : AEStronglyMeasurable (fun s : ℝ => u ⟨z, s⟩) volume) :
    DifferentiableOn ℂ (fun lam : ℂ => centralFourier u lam z) {lam : ℂ | |lam.im| < a} := by
  intro lam₀ hlam₀
  change |lam₀.im| < a at hlam₀
  have hC0 : 0 ≤ C := by
    have h0 := hu 1
    simp only [HeisenbergGroup.one_z, heisenbergNormSq_zero, HeisenbergGroup.one_s, abs_zero,
      add_zero, mul_zero, Real.exp_zero, mul_one] at h0
    exact (norm_nonneg _).trans h0
  let r : ℝ := (a - |lam₀.im|) / 2
  have hr : 0 < r := half_pos (sub_pos.mpr hlam₀)
  let F : ℂ → ℝ → ℂ := fun lam s => u ⟨z, s⟩ * Complex.exp (Complex.I * (s : ℂ) * lam)
  let F' : ℂ → ℝ → ℂ := fun lam s =>
    u ⟨z, s⟩ * (Complex.I * (s : ℂ)) * Complex.exp (Complex.I * (s : ℂ) * lam)
  let bound : ℝ → ℝ := fun s => C * (|s| * Real.exp (-r * |s|))
  have hF_meas : ∀ᶠ lam in 𝓝 lam₀, AEStronglyMeasurable (F lam) volume := .of_forall fun lam =>
    hz_meas.mul (by fun_prop : Continuous fun s : ℝ =>
      Complex.exp (Complex.I * (s : ℂ) * lam)).aestronglyMeasurable
  have hF_int : Integrable (F lam₀) volume := by
    have hmaj : Integrable (fun s : ℝ => C * Real.exp (-(a - |lam₀.im|) * |s|)) volume :=
      (integrable_rexp_neg_abs (sub_pos.mpr hlam₀)).const_mul C
    refine hmaj.mono' (hz_meas.mul (by fun_prop : Continuous fun s : ℝ =>
        Complex.exp (Complex.I * (s : ℂ) * lam₀)).aestronglyMeasurable) (.of_forall fun s => ?_)
    dsimp only [F]
    rw [norm_mul, Complex.norm_exp,
      show (Complex.I * (s : ℂ) * lam₀).re = -s * lam₀.im by simp [Complex.mul_re]]
    have him : -s * lam₀.im ≤ |s| * |lam₀.im| :=
      (le_abs_self _).trans (by rw [abs_mul, abs_neg])
    have hz_nn : 0 ≤ heisenbergNormSq z := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hexp_z : Real.exp (-a * (heisenbergNormSq z + |s|)) ≤ Real.exp (-a * |s|) :=
      Real.exp_le_exp.mpr (by nlinarith)
    calc ‖u ⟨z, s⟩‖ * Real.exp (-s * lam₀.im)
        ≤ (C * Real.exp (-a * |s|)) * Real.exp (|s| * |lam₀.im|) := by
          gcongr; exact (hu ⟨z, s⟩).trans (mul_le_mul_of_nonneg_left hexp_z hC0)
      _ = C * Real.exp (-(a - |lam₀.im|) * |s|) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  have hF'_meas : AEStronglyMeasurable (F' lam₀) volume :=
    (hz_meas.mul (by fun_prop : Continuous fun s : ℝ =>
      Complex.I * (s : ℂ)).aestronglyMeasurable).mul
      (by fun_prop : Continuous fun s : ℝ =>
        Complex.exp (Complex.I * (s : ℂ) * lam₀)).aestronglyMeasurable
  have hbound_int : Integrable bound volume :=
    (integrable_abs_mul_rexp_neg_abs hr).const_mul C
  have hdiff : ∀ᵐ s ∂volume, ∀ lam ∈ Metric.ball lam₀ r, HasDerivAt (F · s) (F' lam s) lam :=
    .of_forall fun s lam _ => by
      have hlin : HasDerivAt (fun w : ℂ => Complex.I * (s : ℂ) * w) (Complex.I * (s : ℂ)) lam :=
        ((hasDerivAt_id lam).const_mul (Complex.I * (s : ℂ))).congr_deriv (by ring)
      have hexp := (hlin.cexp.const_mul (u ⟨z, s⟩))
      exact hexp.congr_deriv (by simp only [F']; ring)
  have hdom : ∀ᵐ s ∂volume, ∀ lam ∈ Metric.ball lam₀ r, ‖F' lam s‖ ≤ bound s := by
    refine .of_forall fun s lam hlam => ?_
    have hlam_im : |lam.im| ≤ |lam₀.im| + r := by
      have hdist : ‖lam - lam₀‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hlam
      have him_diff : |lam.im - lam₀.im| ≤ ‖lam - lam₀‖ := by
        simpa [Complex.sub_im] using Complex.abs_im_le_norm (lam - lam₀)
      have habs : |lam.im| - |lam₀.im| ≤ |lam.im - lam₀.im| := abs_sub_abs_le_abs_sub _ _
      linarith
    dsimp only [F', bound]
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_exp,
      show (Complex.I * (s : ℂ) * lam).re = -s * lam.im by simp [Complex.mul_re]]
    have him : -s * lam.im ≤ |s| * (|lam₀.im| + r) :=
      (le_abs_self _).trans
        (by rw [abs_mul, abs_neg]; exact mul_le_mul_of_nonneg_left hlam_im (abs_nonneg _))
    have hz_nn : 0 ≤ heisenbergNormSq z := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hexp_z : Real.exp (-a * (heisenbergNormSq z + |s|)) ≤ Real.exp (-a * |s|) :=
      Real.exp_le_exp.mpr (by nlinarith)
    calc ‖u ⟨z, s⟩‖ * |s| * Real.exp (-s * lam.im)
        ≤ (C * Real.exp (-a * |s|)) * |s| * Real.exp (|s| * (|lam₀.im| + r)) := by
          gcongr; exact (hu ⟨z, s⟩).trans (mul_le_mul_of_nonneg_left hexp_z hC0)
      _ = C * (|s| * Real.exp (-r * |s|)) := by
          have hr_eq : -a * |s| + |s| * (|lam₀.im| + r) = -r * |s| := by
            dsimp only [r]; ring
          rw [mul_assoc (C * Real.exp _), mul_comm |s| _, ← mul_assoc, mul_assoc C, ← Real.exp_add,
            hr_eq]
          ring
  have hderiv := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds lam₀ hr)
    hF_meas hF_int hF'_meas hdom hbound_int hdiff).2
  change HasDerivAt (fun lam : ℂ => centralFourier u lam z) _ lam₀ at hderiv
  exact hderiv.differentiableAt.differentiableWithinAt

theorem ae_zero_of_exp_decay_of_centralFourier_ae_interval_zero {n : ℕ}
    {u : HeisenbergGroup n → ℂ} (hu_meas : AEStronglyMeasurable u volume)
    {a C δ : ℝ} (ha : 0 < a) (hδ : 0 < δ)
    (hu : ∀ p : HeisenbergGroup n,
      ‖u p‖ ≤ C * Real.exp (-a * (heisenbergNormSq p.z + |p.s|)))
    (hcf : ∀ᵐ lam : ℝ, lam ∈ Ioo 0 (2 * δ) → centralFourier u (lam : ℂ) =ᵐ[volume] 0) :
    u =ᵐ[volume] 0 := by
  have := heisenberg_sigmaFinite n
  have hC0 : 0 ≤ C := by
    have h0 := hu 1
    simp only [HeisenbergGroup.one_z, heisenbergNormSq_zero, HeisenbergGroup.one_s, abs_zero,
      add_zero, mul_zero, Real.exp_zero, mul_one] at h0
    exact (norm_nonneg _).trans h0
  have hseq_ex : ∀ k : ℕ, ∃ lam : ℝ,
      lam ∈ Ioo δ (δ + min δ (1 / ((k : ℝ) + 1))) ∧
        centralFourier u (lam : ℂ) =ᵐ[volume] 0 := by
    intro k
    let r : ℝ := min δ (1 / ((k : ℝ) + 1))
    have hr : 0 < r := lt_min hδ (by positivity)
    have hpos_vol : 0 < volume (Ioo δ (δ + r)) := by
      rw [Real.volume_Ioo]
      exact ENNReal.ofReal_pos.mpr (by linarith)
    have hnot_sub : ¬ Ioo δ (δ + r) ⊆
        {lam : ℝ | ¬ (lam ∈ Ioo 0 (2 * δ) → centralFourier u (lam : ℂ) =ᵐ[volume] 0)} := by
      intro hsub
      have hle : volume (Ioo δ (δ + r)) ≤
          volume {lam : ℝ | ¬ (lam ∈ Ioo 0 (2 * δ) → centralFourier u (lam : ℂ) =ᵐ[volume] 0)} :=
        measure_mono hsub
      rw [ae_iff.mp hcf] at hle
      exact (not_le.mpr hpos_vol) hle
    rw [Set.not_subset] at hnot_sub
    obtain ⟨lam, hlam_mem, hlam_ok⟩ := hnot_sub
    dsimp only [Set.mem_ofPred_eq] at hlam_ok
    rw [not_not] at hlam_ok
    have hsub_oo : lam ∈ Ioo 0 (2 * δ) := by
      have h1 : r ≤ δ := min_le_left _ _
      exact ⟨by linarith [hlam_mem.1], by linarith [hlam_mem.2]⟩
    exact ⟨lam, hlam_mem, hlam_ok hsub_oo⟩
  choose seq hseq_mem hseq_ae using hseq_ex
  have hae_z_seq : ∀ᵐ z : Fin n → ℂ, ∀ k : ℕ, centralFourier u (seq k : ℂ) z = 0 :=
    ae_all_iff.mpr hseq_ae
  let uP : (Fin n → ℂ) × ℝ → ℂ := fun zs => u ((HeisenbergGroup.measurableEquivProd n).symm zs)
  have hu_int : Integrable u volume := integrable_exp_decay_heisenberg hu_meas ha hu
  have huP_int : Integrable uP (volume.prod volume) :=
    ((HeisenbergGroup.measurePreserving_equivProd_symm n).integrable_comp_emb
      (HeisenbergGroup.measurableEquivProd n).symm.measurableEmbedding).mpr hu_int
  have huP_meas : AEStronglyMeasurable uP (volume.prod volume) := huP_int.aestronglyMeasurable
  have hae_z_meas : ∀ᵐ z : Fin n → ℂ, AEStronglyMeasurable (fun s : ℝ => u ⟨z, s⟩) volume := by
    filter_upwards [huP_meas.prodMk_left] with z hz
    simpa only [uP, HeisenbergGroup.measurableEquivProd_symm_apply] using hz
  have hae_z_zero : ∀ᵐ z : Fin n → ℂ, (fun s : ℝ => u ⟨z, s⟩) =ᵐ[volume] 0 := by
    filter_upwards [hae_z_meas, hae_z_seq] with z hz_meas hz_seq
    let U : Set ℂ := {lam : ℂ | |lam.im| < a}
    have hU_open : IsOpen U :=
      isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const
    have hU_conv : Convex ℝ U := by
      intro x hx y hy p q hp hq hpq
      change |((p • x + q • y) : ℂ).im| < a
      simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, add_zero]
      have htri : |p * x.im + q * y.im| ≤ p * |x.im| + q * |y.im| := by
        calc |p * x.im + q * y.im|
            ≤ |p * x.im| + |q * y.im| := abs_add_le _ _
          _ = p * |x.im| + q * |y.im| := by
              rw [abs_mul, abs_mul, abs_of_nonneg hp, abs_of_nonneg hq]
      have hlt : p * |x.im| + q * |y.im| < p * a + q * a := by
        have hx' : |x.im| < a := hx
        have hy' : |y.im| < a := hy
        rcases hp.eq_or_lt with rfl | hp_pos
        · rw [zero_mul, zero_add, zero_mul, zero_add] at *
          have hq1 : q = 1 := by linarith
          simpa [hq1] using hy'
        · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hx' hp_pos)
            (mul_le_mul_of_nonneg_left hy'.le hq)
      calc |p * x.im + q * y.im|
          ≤ p * |x.im| + q * |y.im| := htri
        _ < p * a + q * a := hlt
        _ = (p + q) * a := by ring
        _ = a := by rw [hpq, one_mul]
    have hU_pre : IsPreconnected U := hU_conv.isPreconnected
    have h_ana : AnalyticOnNhd ℂ (fun lam : ℂ => centralFourier u lam z) U :=
      (differentiableOn_centralFourier ha hu z hz_meas).analyticOnNhd hU_open
    have hδ_mem : (δ : ℂ) ∈ U := by simp [U, ha]
    have hseq_tend : Tendsto (fun k : ℕ => (seq k : ℂ)) atTop (𝓝[≠] (δ : ℂ)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, .of_forall fun k => ?_⟩
      · have hreal : Tendsto seq atTop (𝓝 δ) := by
          have hzero : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1)) atTop (𝓝 0) :=
            tendsto_one_div_add_atTop_nhds_zero_nat
          refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
            (by simpa using tendsto_const_nhds.add hzero)
            (fun k => (hseq_mem k).1.le) (fun k => ?_)
          have hmin : min δ (1 / ((k : ℝ) + 1)) ≤ ((k : ℝ) + 1)⁻¹ := by
            simpa only [one_div] using min_le_right δ (1 / ((k : ℝ) + 1))
          exact (hseq_mem k).2.le.trans (by gcongr)
        exact Complex.continuous_ofReal.tendsto δ |>.comp hreal
      · simp only [Set.mem_compl_iff, Set.mem_singleton_iff, Complex.ofReal_inj]
        exact (hseq_mem k).1.ne'
    have hfreq : ∃ᶠ lam in 𝓝[≠] (δ : ℂ), centralFourier u lam z = 0 :=
      hseq_tend.frequently (.of_forall fun k => hz_seq k)
    have hU_eq_zero : Set.EqOn (fun lam : ℂ => centralFourier u lam z) 0 U :=
      h_ana.eqOn_zero_of_preconnected_of_frequently_eq_zero hU_pre hδ_mem hfreq
    have hF_zero : ∀ ξ : ℝ, 𝓕 (fun s : ℝ => u ⟨z, s⟩) ξ = 0 := by
      intro ξ
      have hlam_mem : ((-2 * Real.pi * ξ : ℝ) : ℂ) ∈ U := by simp [U, ha]
      have hcf0 := hU_eq_zero hlam_mem
      rw [Pi.zero_apply] at hcf0
      rw [Real.fourier_eq', ← hcf0]
      dsimp only
      rw [centralFourier_def]
      refine integral_congr_ae (.of_forall fun s => ?_)
      simp only [smul_eq_mul, RCLike.inner_apply, conj_trivial]
      rw [mul_comm _ (u ⟨z, s⟩)]
      congr 2
      push_cast
      ring_nf
    have hz_bd : ∀ s : ℝ, ‖u ⟨z, s⟩‖ ≤ C * Real.exp (-a * |s|) := by
      intro s
      have hz_nn : 0 ≤ heisenbergNormSq z := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hexp : Real.exp (-a * (heisenbergNormSq z + |s|)) ≤ Real.exp (-a * |s|) :=
        Real.exp_le_exp.mpr (by nlinarith)
      exact (hu ⟨z, s⟩).trans (mul_le_mul_of_nonneg_left hexp hC0)
    have hz_int : Integrable (fun s : ℝ => u ⟨z, s⟩) volume :=
      ((integrable_rexp_neg_abs ha).const_mul C).mono' hz_meas (.of_forall hz_bd)
    have hz_l2 : MemLp (fun s : ℝ => u ⟨z, s⟩) 2 volume := by
      have hsq_bd : Integrable (fun s : ℝ => ‖u ⟨z, s⟩‖ ^ 2) volume := by
        have hmaj : Integrable (fun s : ℝ => C ^ 2 * Real.exp (-(2 * a) * |s|)) volume :=
          (integrable_rexp_neg_abs (by linarith)).const_mul (C ^ 2)
        refine hmaj.mono' (hz_meas.norm.pow 2) (.of_forall fun s => ?_)
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        have hsq := pow_le_pow_left₀ (norm_nonneg _) (hz_bd s) 2
        rw [mul_pow, ← Real.exp_nat_mul] at hsq
        simpa only [Nat.cast_ofNat, show (2 : ℝ) * (-a * |s|) = -(2 * a) * |s| by ring] using hsq
      exact (memLp_two_iff_integrable_sq_norm hz_meas).mpr hsq_bd
    exact ae_eq_zero_of_integrable_of_memLp_of_fourier_eq_zero hz_int hz_l2 hF_zero
  have hint_zero : ∫ p : HeisenbergGroup n, ‖u p‖ = 0 := by
    have heq1 : ∫ p : HeisenbergGroup n, ‖u p‖ = ∫ zs : (Fin n → ℂ) × ℝ, ‖uP zs‖ :=
      ((HeisenbergGroup.measurePreserving_equivProd_symm n).integral_comp'
        (g := fun p => ‖u p‖)).symm
    have hprod : (∫ zs : (Fin n → ℂ) × ℝ, ‖uP zs‖) =
        ∫ z : Fin n → ℂ, ∫ s : ℝ, ‖uP (z, s)‖ := integral_prod _ huP_int.norm
    rw [heq1, hprod]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hae_z_zero] with z hz
    have hz' : (fun s : ℝ => ‖uP (z, s)‖) =ᵐ[volume] 0 := by
      filter_upwards [hz] with s hs
      simp only [uP, HeisenbergGroup.measurableEquivProd_symm_apply, hs, Pi.zero_apply, norm_zero]
    exact integral_eq_zero_of_ae hz'
  have hae_norm : (fun p : HeisenbergGroup n => ‖u p‖) =ᵐ[volume] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (.of_forall fun _ => norm_nonneg _) hu_int.norm).mp hint_zero
  filter_upwards [hae_norm] with p hp
  exact norm_eq_zero.mp hp

end Papers.thangavelu_hardys_theorem_heisenberg_group_2001

end
