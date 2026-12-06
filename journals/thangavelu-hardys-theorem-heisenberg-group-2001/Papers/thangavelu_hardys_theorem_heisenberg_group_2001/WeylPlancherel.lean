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

public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.thangavelu_hardys_theorem_heisenberg_group_2001.Defs

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Papers.thangavelu_hardys_theorem_heisenberg_group_2001.HermiteFunctions
import Papers.thangavelu_hardys_theorem_heisenberg_group_2001.SchrodingerRep

/-!
# Plancherel Theorems for the Euclidean Fourier Transform and the Weyl Transform

This module proves:

* `fourierIntegral_memLp_and_norm_sq_eq`: Plancherel's identity on $L^1(E) \cap L^2(E)$ for any
  finite-dimensional real inner product space $E$.
* `hilbertSchmidtNormSq_conj`: unitary invariance of the Hilbert–Schmidt norm squared.
* `weylTransform_plancherel`: Plancherel's theorem for the Weyl transform $\pi_\lambda(g)$
  (`g ∈ L¹(ℂⁿ) ∩ L²(ℂⁿ)`, `λ ≠ 0`):
  $$\|\pi_\lambda(g)\|_{\mathrm{HS}}^2 = (2\pi)^n |\lambda|^{-n} \int_{\mathbb{C}^n} |g(z)|^2\,dz.$$
-/

public section

noncomputable section

open MeasureTheory Complex Real Set Filter Topology
open scoped ENNReal FourierTransform InnerProductSpace ComplexInnerProductSpace

namespace Papers.thangavelu_hardys_theorem_heisenberg_group_2001

private lemma schrodingerApply_eq {n : ℕ} (lam : ℝ) (p : HeisenbergGroup n)
    (φ : (Fin n → ℝ) → ℂ) (x : Fin n → ℝ) :
    schrodingerApply lam p φ x =
      Complex.exp (Complex.I * (lam : ℂ) *
        ((p.s + (∑ j : Fin n, (p.z j).re * x j) +
          (∑ j : Fin n, (p.z j).re * (p.z j).im) / 2 : ℝ) : ℂ)) *
        φ (x + fun j => (p.z j).im) := rfl

private lemma l2_norm_sq_eq_integral {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (φ : Lp ℂ 2 μ) :
    ‖φ‖ ^ 2 = ∫ x : α, ‖φ x‖ ^ 2 ∂μ := by
  have h1 : ((‖φ‖ ^ 2 : ℝ) : ℂ) = ⟪φ, φ⟫_ℂ := by
    rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
  have h2 : ⟪φ, φ⟫_ℂ = ∫ x : α, ((‖φ x‖ ^ 2 : ℝ) : ℂ) ∂μ := by
    rw [MeasureTheory.L2.inner_def]
    refine integral_congr_ae (.of_forall fun x => ?_)
    dsimp only
    rw [RCLike.inner_apply, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have h3 : ∫ x : α, ((‖φ x‖ ^ 2 : ℝ) : ℂ) ∂μ = ((∫ x : α, ‖φ x‖ ^ 2 ∂μ : ℝ) : ℂ) :=
    integral_ofReal
  exact_mod_cast h1.trans (h2.trans h3)

private lemma hasSum_ofReal_of_nonneg {α : Type*} {f : α → ℝ} {r : ℝ}
    (hf0 : ∀ a, 0 ≤ f a) (hf : HasSum f r) :
    HasSum (fun a => ENNReal.ofReal (f a)) (ENNReal.ofReal r) := by
  rw [← hf.tsum_eq]
  exact ENNReal.hasSum_coe.2 (NNReal.hasSum_real_toNNReal_of_nonneg hf0 hf.summable)

/-! ### 1. Euclidean $L^1 \cap L^2$ Plancherel and Unitary Invariance of HS Norm -/

theorem fourierIntegral_memLp_and_norm_sq_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {h : E → ℂ} (hh_int : Integrable h volume) (hh_l2 : MemLp h 2 volume) :
    MemLp (𝓕 h) 2 volume ∧ ∫ ξ : E, ‖𝓕 h ξ‖ ^ 2 = ∫ x : E, ‖h x‖ ^ 2 := by
  let hLp : Lp ℂ 2 (volume : Measure E) := hh_l2.toLp h
  let FLp : Lp ℂ 2 (volume : Measure E) := (Lp.fourierTransformₗᵢ E ℂ) hLp
  have hcont_F : Continuous (𝓕 h) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar continuous_inner hh_int
  have hpair (ψ : SchwartzMap E ℂ) :
      ⟪ψ.toLp 2 (volume : Measure E), FLp⟫_ℂ = ∫ ξ : E, starRingEnd ℂ (ψ ξ) * 𝓕 h ξ := by
    let ψc : SchwartzMap E ℂ := ψ.postcompCLM (Complex.conjCLE : ℂ →L[ℝ] ℂ)
    have hunit : ⟪ψ.toLp 2 (volume : Measure E), FLp⟫_ℂ =
        ⟪(𝓕⁻ ψ).toLp 2 (volume : Measure E), hLp⟫_ℂ := by
      have h1 : 𝓕 ((𝓕⁻ ψ).toLp 2 (volume : Measure E)) = ψ.toLp 2 (volume : Measure E) := by
        rw [SchwartzMap.toLp_fourier_eq, FourierTransform.fourier_fourierInv_eq]
      change ⟪ψ.toLp 2 volume, (Lp.fourierTransformₗᵢ E ℂ) hLp⟫_ℂ = _
      rw [← h1]
      exact Lp.inner_fourier_eq ((𝓕⁻ ψ).toLp 2 volume) hLp
    rw [hunit, MeasureTheory.L2.inner_def]
    have hconj_eq (x : E) : starRingEnd ℂ ((𝓕⁻ ψ) x) = (𝓕 ψc) x := by
      rw [SchwartzMap.fourierInv_coe, SchwartzMap.fourier_coe,
        Real.fourierInv_eq', Real.fourier_eq', ← integral_conj]
      refine integral_congr_ae (.of_forall fun ξ => ?_)
      dsimp only
      rw [smul_eq_mul, smul_eq_mul, map_mul, ← Complex.exp_conj]
      simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg, Complex.ofReal_neg,
        Complex.ofReal_mul, neg_mul]
      rfl
    have hcongr : (fun x : E => ⟪((𝓕⁻ ψ).toLp 2 (volume : Measure E)) x, hLp x⟫_ℂ) =ᵐ[volume]
        fun x : E => (𝓕 ψc) x * h x := by
      filter_upwards [(𝓕⁻ ψ).coeFn_toLp 2 volume, hh_l2.coeFn_toLp] with x hx1 hx2
      rw [hx1, hx2, RCLike.inner_apply, mul_comm (h x), hconj_eq]
    rw [integral_congr_ae hcongr]
    have hflip := VectorFourier.integral_fourierIntegral_smul_eq_flip
      (L := innerₗ E) Real.continuous_fourierChar continuous_inner
      (ψc.integrable (μ := volume)) hh_int
    have hL : (fun x : E => VectorFourier.fourierIntegral Real.fourierChar volume
        (innerₗ E) (ψc : E → ℂ) x • h x) = fun x => (𝓕 ψc) x * h x := by
      ext x
      rw [smul_eq_mul]
      rfl
    have hR : (fun ξ : E => (ψc ξ) • VectorFourier.fourierIntegral Real.fourierChar volume
        (innerₗ E).flip h ξ) = fun ξ => starRingEnd ℂ (ψ ξ) * 𝓕 h ξ := by
      ext ξ
      have hfl : VectorFourier.fourierIntegral Real.fourierChar volume (innerₗ E).flip h ξ =
          𝓕 h ξ := by
        rw [Real.fourier_eq']
        change (∫ v : E, Real.fourierChar (-((innerₗ E).flip v ξ)) • h v) =
          ∫ v : E, Complex.exp (((-2 * Real.pi * ⟪v, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I) • h v
        refine integral_congr_ae (.of_forall fun v => ?_)
        dsimp only
        change (Real.fourierChar (-((innerₗ E).flip v ξ)) : ℂ) * h v = _
        rw [Real.fourierChar_apply, LinearMap.flip_apply]
        congr 2
        push_cast
        have hin : (innerₗ E ξ v : ℝ) = ⟪v, ξ⟫_ℝ := real_inner_comm v ξ
        rw [show (innerₗ E ξ v : ℝ) = ⟪v, ξ⟫_ℝ from hin]
        ring
      rw [hfl, smul_eq_mul]
      rfl
    rw [hL, hR] at hflip
    exact hflip
  have hae_eq : (FLp : E → ℂ) =ᵐ[volume] 𝓕 h := by
    have hball : ∀ R : ℕ, 0 < R →
        (FLp : E → ℂ) =ᵐ[volume.restrict (Metric.closedBall (0 : E) R)] 𝓕 h := by
      intro R hR
      let b : ContDiffBump (0 : E) := ⟨(R : ℝ), (R : ℝ) + 1, Nat.cast_pos.mpr hR, by linarith⟩
      let δ : E → ℂ := fun ξ => ((b ξ : ℝ) : ℂ) * (FLp ξ - 𝓕 h ξ)
      have hbd : ∀ ξ : E, ‖𝓕 h ξ‖ ≤ ∫ x : E, ‖h x‖ := fun ξ => by
        rw [Real.fourier_eq']
        calc ‖∫ x : E, Complex.exp (((-2 * Real.pi * ⟪x, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I) • h x‖
            ≤ ∫ x : E,
                ‖Complex.exp (((-2 * Real.pi * ⟪x, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I) • h x‖ :=
              norm_integral_le_integral_norm _
          _ = ∫ x : E, ‖h x‖ := by
              refine integral_congr_ae (.of_forall fun x => ?_)
              dsimp only
              rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul]
      have hδ_l2 : MemLp δ 2 volume := by
        have hF_sub : MemLp (fun ξ => ((b ξ : ℝ) : ℂ) * FLp ξ) 2 volume := by
          refine MemLp.mono (Lp.memLp FLp) ?_ (.of_forall fun ξ => ?_)
          · exact (Complex.continuous_ofReal.comp b.continuous).aestronglyMeasurable.mul
              (Lp.aestronglyMeasurable FLp)
          · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg b.nonneg]
            exact mul_le_of_le_one_left (norm_nonneg _) b.le_one
        have hh_sub : MemLp (fun ξ => ((b ξ : ℝ) : ℂ) * 𝓕 h ξ) 2 volume := by
          have hb_l2 : MemLp (fun ξ => ((b ξ : ℝ) : ℂ)) 2 volume :=
            (Complex.continuous_ofReal.comp b.continuous).memLp_of_hasCompactSupport
              (b.hasCompactSupport.comp_left Complex.ofReal_zero)
          refine MemLp.mono (hb_l2.const_mul ((∫ x : E, ‖h x‖ : ℝ) : ℂ)) ?_
            (.of_forall fun ξ => ?_)
          · exact (Complex.continuous_ofReal.comp b.continuous).aestronglyMeasurable.mul
              hcont_F.aestronglyMeasurable
          · rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
              Real.norm_of_nonneg b.nonneg,
              Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _),
              mul_comm (∫ x : E, ‖h x‖)]
            exact mul_le_mul_of_nonneg_left (hbd ξ) b.nonneg
        have heq_δ : δ = fun ξ => ((b ξ : ℝ) : ℂ) * FLp ξ - ((b ξ : ℝ) : ℂ) * 𝓕 h ξ := by
          ext ξ; dsimp only [δ]; ring
        rw [heq_δ]
        exact hF_sub.sub hh_sub
      let δLp : Lp ℂ 2 (volume : Measure E) := hδ_l2.toLp δ
      have hortho : ∀ ψ : SchwartzMap E ℂ, ⟪ψ.toLp 2 (volume : Measure E), δLp⟫_ℂ = 0 := by
        intro ψ
        let χf : E → ℂ := fun ξ => ((b ξ : ℝ) : ℂ) * ψ ξ
        have hχ_supp : HasCompactSupport χf :=
          (b.hasCompactSupport.comp_left Complex.ofReal_zero).mul_right
        have hχ_smooth : ContDiff ℝ (⊤ : ℕ∞) χf :=
          (Complex.ofRealCLM.contDiff.comp b.contDiff).mul ψ.smooth'
        let χ : SchwartzMap E ℂ := hχ_supp.toSchwartzMap hχ_smooth
        have hχ_mem : MemLp (fun ξ => starRingEnd ℂ (χ ξ)) 2 volume := by
          refine MemLp.mono (χ.memLp 2 volume) ?_ (.of_forall fun ξ => ?_)
          · exact (Complex.conjCLE.continuous.comp χ.continuous).aestronglyMeasurable
          · simp
        have hint1 : Integrable (fun ξ => starRingEnd ℂ (χ ξ) * FLp ξ) volume :=
          hχ_mem.integrable_mul (Lp.memLp FLp)
        have hint2 : Integrable (fun ξ => starRingEnd ℂ (χ ξ) * 𝓕 h ξ) volume := by
          refine ((χ.integrable (μ := volume)).norm.mul_const (∫ x : E, ‖h x‖)).mono' ?_
            (.of_forall fun ξ => ?_)
          · exact (Complex.conjCLE.continuous.comp χ.continuous).aestronglyMeasurable.mul
              hcont_F.aestronglyMeasurable
          · rw [norm_mul, Complex.norm_conj]
            exact mul_le_mul_of_nonneg_left (hbd ξ) (norm_nonneg _)
        have hcongr_lhs :
            (fun ξ => ⟪(ψ.toLp 2 (volume : Measure E)) ξ, δLp ξ⟫_ℂ) =ᵐ[volume]
              fun ξ => starRingEnd ℂ (χ ξ) * FLp ξ - starRingEnd ℂ (χ ξ) * 𝓕 h ξ := by
          filter_upwards [ψ.coeFn_toLp 2 volume, hδ_l2.coeFn_toLp] with ξ hψ hδ
          rw [hψ, hδ, RCLike.inner_apply, mul_comm (δ ξ)]
          have hχ_app : χ ξ = ((b ξ : ℝ) : ℂ) * ψ ξ := rfl
          dsimp only [δ]
          rw [hχ_app, map_mul, Complex.conj_ofReal]
          ring
        rw [MeasureTheory.L2.inner_def, integral_congr_ae hcongr_lhs, integral_sub hint1 hint2]
        have hp := hpair χ
        rw [MeasureTheory.L2.inner_def] at hp
        have hcongr_hp :
            (fun ξ => ⟪(χ.toLp 2 (volume : Measure E)) ξ, FLp ξ⟫_ℂ) =ᵐ[volume]
              fun ξ => starRingEnd ℂ (χ ξ) * FLp ξ := by
          filter_upwards [χ.coeFn_toLp 2 volume] with ξ hχc
          rw [hχc, RCLike.inner_apply, mul_comm (FLp ξ)]
        rw [integral_congr_ae hcongr_hp] at hp
        rw [hp, sub_self]
      have hdense : DenseRange (SchwartzMap.toLpCLM ℂ (E := E) ℂ 2 (volume : Measure E)) :=
        SchwartzMap.denseRange_toLpCLM (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
      have hinner0 : ⟪δLp, δLp⟫_ℂ = 0 := by
        have hcont : Continuous (fun u : Lp ℂ 2 (volume : Measure E) => ⟪u, δLp⟫_ℂ) :=
          Continuous.inner continuous_id continuous_const
        have hfun : (fun u : Lp ℂ 2 (volume : Measure E) => ⟪u, δLp⟫_ℂ) = fun _ => 0 :=
          hdense.equalizer hcont continuous_const (funext hortho)
        exact congrArg (fun f => f δLp) hfun
      have hδLp0 : δLp = 0 := inner_self_eq_zero.mp hinner0
      have hδ0 : δ =ᵐ[volume] 0 := by
        filter_upwards [hδ_l2.coeFn_toLp, Lp.coeFn_zero ℂ 2 (volume : Measure E)] with ξ hx1 hx0
        have hx2 : δLp ξ = (0 : Lp ℂ 2 (volume : Measure E)) ξ := by rw [hδLp0]
        rw [← hx1, hx2, hx0]
      change ∀ᵐ ξ ∂(volume.restrict (Metric.closedBall (0 : E) R)), FLp ξ = 𝓕 h ξ
      rw [ae_restrict_iff' measurableSet_closedBall]
      filter_upwards [hδ0] with ξ hξ hmem
      have hb1 : b ξ = 1 := b.one_of_mem_closedBall hmem
      dsimp only [δ] at hξ
      rw [hb1, Complex.ofReal_one, one_mul, Pi.zero_apply, sub_eq_zero] at hξ
      exact hξ
    have huniv : (Set.univ : Set E) = ⋃ R : ℕ, Metric.closedBall (0 : E) (R + 1 : ℕ) := by
      ext x
      simp only [Set.mem_univ, Set.mem_iUnion, Metric.mem_closedBall, dist_zero_right, true_iff]
      obtain ⟨N, hN⟩ := exists_nat_ge ‖x‖
      exact ⟨N, hN.trans (by norm_cast; omega)⟩
    have hae_univ : ∀ᵐ ξ ∂(volume.restrict (Set.univ : Set E)), (FLp : E → ℂ) ξ = 𝓕 h ξ := by
      rw [huniv, ae_restrict_iUnion_iff]
      intro R
      exact hball (R + 1) (Nat.succ_pos R)
    change ∀ᵐ ξ ∂volume, (FLp : E → ℂ) ξ = 𝓕 h ξ
    simpa [Measure.restrict_univ] using hae_univ
  have hmem : MemLp (𝓕 h) 2 volume := (Lp.memLp FLp).ae_eq hae_eq
  have hnorm : ∫ ξ : E, ‖𝓕 h ξ‖ ^ 2 = ∫ x : E, ‖h x‖ ^ 2 := by
    have h1 : ‖FLp‖ ^ 2 = ‖hLp‖ ^ 2 := by
      congr 1
      exact (Lp.fourierTransformₗᵢ E ℂ).norm_map hLp
    rw [l2_norm_sq_eq_integral FLp, l2_norm_sq_eq_integral hLp] at h1
    have hL : ∫ ξ : E, ‖FLp ξ‖ ^ 2 = ∫ ξ : E, ‖𝓕 h ξ‖ ^ 2 := by
      refine integral_congr_ae ?_
      filter_upwards [hae_eq] with ξ hξ
      rw [hξ]
    have hR : ∫ x : E, ‖hLp x‖ ^ 2 = ∫ x : E, ‖h x‖ ^ 2 := by
      refine integral_congr_ae ?_
      filter_upwards [hh_l2.coeFn_toLp] with x hx
      rw [hx]
    rw [← hL, ← hR]
    exact h1
  exact ⟨hmem, hnorm⟩

private lemma hilbertSchmidtNormSq_eq_ennreal {n : ℕ} (T : L2Rn n →L[ℂ] L2Rn n)
    (hT : IsHilbertSchmidt n T) :
    ENNReal.ofReal (hilbertSchmidtNormSq n T) =
      ∑' α : Fin n → ℕ, (‖T (hermiteFunLp n 1 α)‖ₑ) ^ 2 := by
  have hsum : HasSum (fun α : Fin n → ℕ => ‖T (hermiteFunLp n 1 α)‖ ^ 2)
      (hilbertSchmidtNormSq n T) := hT.hasSum
  have hofReal : HasSum (fun α : Fin n → ℕ => ENNReal.ofReal (‖T (hermiteFunLp n 1 α)‖ ^ 2))
      (ENNReal.ofReal (hilbertSchmidtNormSq n T)) :=
    hasSum_ofReal_of_nonneg (fun _ => sq_nonneg _) hsum
  have heq : (fun α : Fin n → ℕ => ENNReal.ofReal (‖T (hermiteFunLp n 1 α)‖ ^ 2)) =
      fun α => (‖T (hermiteFunLp n 1 α)‖ₑ) ^ 2 := by
    ext α
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  rw [heq] at hofReal
  exact hofReal.tsum_eq.symm

private lemma l2_parseval_ennreal_wp {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (b : HilbertBasis ι ℂ E) (x : E) :
    ‖x‖ₑ ^ 2 = ∑' i : ι, ‖⟪x, b i⟫_ℂ‖ₑ ^ 2 := by
  have hp := b.hasSum_inner_mul_inner x x
  have hsum : HasSum (fun i => ‖⟪x, b i⟫_ℂ‖ ^ 2) (‖x‖ ^ 2) := by
    have h_of : HasSum (fun i => ((‖⟪x, b i⟫_ℂ‖ ^ 2 : ℝ) : ℂ)) ((‖x‖ ^ 2 : ℝ) : ℂ) := by
      have hnorm : ((‖x‖ ^ 2 : ℝ) : ℂ) = ⟪x, x⟫_ℂ := by
        rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
      rw [hnorm]
      refine hp.congr_fun fun i => ?_
      rw [← inner_conj_symm (b i) x, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    exact hasSum_ofReal.mp h_of
  have hsum_r : Summable (fun i => ‖⟪x, b i⟫_ℂ‖ ^ 2) := hsum.summable
  have heq : (∑' i : ι, ‖⟪x, b i⟫_ℂ‖ₑ ^ 2) =
      ENNReal.ofReal (∑' i : ι, ‖⟪x, b i⟫_ℂ‖ ^ 2) := by
    rw [ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) hsum_r]
    refine tsum_congr fun i => ?_
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  rw [heq, hsum.tsum_eq, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

lemma hilbertSchmidtNormSq_conj {n : ℕ} (U : L2Rn n ≃ₗᵢ[ℂ] L2Rn n)
    {T : L2Rn n →L[ℂ] L2Rn n} (hT : IsHilbertSchmidt n T) :
    let S := (U.symm.toContinuousLinearEquiv.toContinuousLinearMap).comp
      (T.comp U.toContinuousLinearEquiv.toContinuousLinearMap)
    IsHilbertSchmidt n S ∧ hilbertSchmidtNormSq n S = hilbertSchmidtNormSq n T := by
  intro S
  have hS : IsHilbertSchmidt n S := isHilbertSchmidt_conj U hT
  let b := hermiteBasis n 1 one_ne_zero
  have hb (α : Fin n → ℕ) : b α = hermiteFunLp n 1 α := by simp [b, coe_hermiteBasis]
  have hAdj : ∑' β : Fin n → ℕ, ‖T.adjoint (b β)‖ₑ ^ 2 =
      ∑' α : Fin n → ℕ, ‖T (b α)‖ₑ ^ 2 := by
    have h1 (β : Fin n → ℕ) : ‖T.adjoint (b β)‖ₑ ^ 2 =
        ∑' α : Fin n → ℕ, ‖⟪T (b α), b β⟫_ℂ‖ₑ ^ 2 := by
      rw [l2_parseval_ennreal_wp b (T.adjoint (b β))]
      refine tsum_congr fun α => ?_
      rw [ContinuousLinearMap.adjoint_inner_left, ← inner_conj_symm, ← ofReal_norm,
        ← ofReal_norm, Complex.norm_conj]
    have h2 (α : Fin n → ℕ) : ‖T (b α)‖ₑ ^ 2 =
        ∑' β : Fin n → ℕ, ‖⟪T (b α), b β⟫_ℂ‖ₑ ^ 2 :=
      l2_parseval_ennreal_wp b (T (b α))
    simp_rw [h1, h2]
    exact tsum_comm
  have hS_eq : ∑' α : Fin n → ℕ, ‖S (b α)‖ₑ ^ 2 =
      ∑' α : Fin n → ℕ, ‖T (b α)‖ₑ ^ 2 := by
    have hL (α : Fin n → ℕ) : ‖S (b α)‖ₑ ^ 2 =
        ∑' β : Fin n → ℕ, ‖⟪U.symm (T.adjoint (b β)), b α⟫_ℂ‖ₑ ^ 2 := by
      have hnrm : ‖S (b α)‖ₑ ^ 2 = ‖T (U (b α))‖ₑ ^ 2 := by
        have h : ‖S (b α)‖ = ‖T (U (b α))‖ := U.symm.norm_map _
        rw [← ofReal_norm, ← ofReal_norm, h]
      rw [hnrm, l2_parseval_ennreal_wp b (T (U (b α)))]
      refine tsum_congr fun β => ?_
      have hadj : ⟪T (U (b α)), b β⟫_ℂ = ⟪b α, U.symm (T.adjoint (b β))⟫_ℂ := by
        rw [← ContinuousLinearMap.adjoint_inner_right, ← U.inner_map_map (b α),
          U.apply_symm_apply]
      rw [hadj, ← inner_conj_symm, ← ofReal_norm, ← ofReal_norm, Complex.norm_conj]
    have hR (β : Fin n → ℕ) : ‖T.adjoint (b β)‖ₑ ^ 2 =
        ∑' α : Fin n → ℕ, ‖⟪U.symm (T.adjoint (b β)), b α⟫_ℂ‖ₑ ^ 2 := by
      have hnrm : ‖T.adjoint (b β)‖ₑ ^ 2 = ‖U.symm (T.adjoint (b β))‖ₑ ^ 2 := by
        have h : ‖T.adjoint (b β)‖ = ‖U.symm (T.adjoint (b β))‖ := (U.symm.norm_map _).symm
        rw [← ofReal_norm, ← ofReal_norm, h]
      rw [hnrm, l2_parseval_ennreal_wp b (U.symm (T.adjoint (b β)))]
    simp_rw [hL]
    rw [tsum_comm]
    simp_rw [← hR, hAdj]
  have henn :
      ENNReal.ofReal (hilbertSchmidtNormSq n S) = ENNReal.ofReal (hilbertSchmidtNormSq n T) := by
    rw [hilbertSchmidtNormSq_eq_ennreal S hS, hilbertSchmidtNormSq_eq_ennreal T hT]
    calc ∑' α, ‖S (hermiteFunLp n 1 α)‖ₑ ^ 2
        = ∑' α, ‖S (b α)‖ₑ ^ 2 := tsum_congr fun α => by rw [hb]
      _ = ∑' α, ‖T (b α)‖ₑ ^ 2 := hS_eq
      _ = ∑' α, ‖T (hermiteFunLp n 1 α)‖ₑ ^ 2 := tsum_congr fun α => by rw [hb]
  have heq : hilbertSchmidtNormSq n S = hilbertSchmidtNormSq n T := by
    have hS0 : 0 ≤ hilbertSchmidtNormSq n S := tsum_nonneg fun _ => sq_nonneg _
    have hT0 : 0 ≤ hilbertSchmidtNormSq n T := tsum_nonneg fun _ => sq_nonneg _
    have h1 := congrArg ENNReal.toReal henn
    rwa [ENNReal.toReal_ofReal hS0, ENNReal.toReal_ofReal hT0] at h1
  exact ⟨hS, heq⟩

/-! ### 2. Weyl Transform Plancherel Theorem (`weylTransform_plancherel`) -/

private def realProdEquivComplex (n : ℕ) : (Fin n → ℝ) × (Fin n → ℝ) ≃ᵐ (Fin n → ℂ) :=
  ((MeasurableEquiv.piCongrRight fun _ => Complex.measurableEquivRealProd).trans
    (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin n))).symm

private lemma measurePreserving_realProdEquivComplex (n : ℕ) :
    MeasurePreserving (realProdEquivComplex n) volume volume := by
  have h1 : MeasurePreserving (MeasurableEquiv.piCongrRight fun _ : Fin n =>
      Complex.measurableEquivRealProd) volume volume :=
    MeasureTheory.volume_preserving_pi fun _ => Complex.volume_preserving_equiv_real_prod
  have h2 : MeasurePreserving (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin n)) volume volume :=
    MeasureTheory.volume_measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin n)
  exact (h2.comp h1).symm

private lemma realProdEquivComplex_apply {n : ℕ} (uv : (Fin n → ℝ) × (Fin n → ℝ)) (j : Fin n) :
    realProdEquivComplex n uv j = (uv.1 j : ℂ) + (uv.2 j : ℂ) * Complex.I := by
  change (Complex.measurableEquivRealProd.symm (uv.1 j, uv.2 j)) = _
  apply Complex.ext <;> simp

private def shearSubEquiv (n : ℕ) :
    (Fin n → ℝ) × (Fin n → ℝ) ≃ᵐ (Fin n → ℝ) × (Fin n → ℝ) where
  toFun wv := (wv.1 - (1 / 2 : ℝ) • wv.2, wv.2)
  invFun xv := (xv.1 + (1 / 2 : ℝ) • xv.2, xv.2)
  left_inv wv := by ext j <;> simp
  right_inv xv := by ext j <;> simp
  measurable_toFun := by
    change Measurable (fun wv : (Fin n → ℝ) × (Fin n → ℝ) =>
      (wv.1 - (1 / 2 : ℝ) • wv.2, wv.2))
    exact (measurable_fst.sub (measurable_snd.const_smul (1 / 2 : ℝ))).prodMk measurable_snd
  measurable_invFun := by
    change Measurable (fun xv : (Fin n → ℝ) × (Fin n → ℝ) =>
      (xv.1 + (1 / 2 : ℝ) • xv.2, xv.2))
    exact (measurable_fst.add (measurable_snd.const_smul (1 / 2 : ℝ))).prodMk measurable_snd

private lemma measurePreserving_shearSubEquiv (n : ℕ) :
    MeasurePreserving (shearSubEquiv n) volume volume := by
  refine ⟨(shearSubEquiv n).measurable, ?_⟩
  ext s hs
  rw [Measure.map_apply (shearSubEquiv n).measurable hs,
    ← lintegral_indicator_one (hs.preimage (shearSubEquiv n).measurable),
    ← lintegral_indicator_one hs]
  change (∫⁻ wv, ((shearSubEquiv n) ⁻¹' s).indicator 1 wv ∂(volume.prod volume)) =
    ∫⁻ xv, s.indicator 1 xv ∂(volume.prod volume)
  rw [lintegral_prod_symm _ (Measurable.aemeasurable
        (measurable_one.indicator (hs.preimage (shearSubEquiv n).measurable))),
    lintegral_prod_symm _ (Measurable.aemeasurable (measurable_one.indicator hs))]
  refine lintegral_congr fun v => ?_
  have hshift := lintegral_add_right_eq_self (μ := (volume : Measure (Fin n → ℝ)))
    (fun w => s.indicator 1 (w, v)) (-(1 / 2 : ℝ) • v)
  rw [← hshift]
  refine lintegral_congr fun w => ?_
  have hmem : (w, v) ∈ shearSubEquiv n ⁻¹' s ↔ (w + -(1 / 2 : ℝ) • v, v) ∈ s := by
    rw [Set.mem_preimage]
    have heq : shearSubEquiv n (w, v) = (w + -(1 / 2 : ℝ) • v, v) := by
      dsimp only [shearSubEquiv, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk]
      ext <;> simp [sub_eq_add_neg]
    rw [heq]
  let _ := Classical.propDecidable
  simp only [Set.indicator_apply, hmem, Pi.one_apply]

private def shearAddEquiv (n : ℕ) :
    (Fin n → ℝ) × (Fin n → ℝ) ≃ᵐ (Fin n → ℝ) × (Fin n → ℝ) where
  toFun xv := (xv.1, xv.1 + xv.2)
  invFun xy := (xy.1, xy.2 - xy.1)
  left_inv xv := by ext j <;> simp
  right_inv xy := by ext j <;> simp
  measurable_toFun := measurable_fst.prodMk (measurable_fst.add measurable_snd)
  measurable_invFun := measurable_fst.prodMk (measurable_snd.sub measurable_fst)

private lemma measurePreserving_shearAddEquiv (n : ℕ) :
    MeasurePreserving (shearAddEquiv n) volume volume := by
  refine ⟨(shearAddEquiv n).measurable, ?_⟩
  ext s hs
  rw [Measure.map_apply (shearAddEquiv n).measurable hs,
    ← lintegral_indicator_one (hs.preimage (shearAddEquiv n).measurable),
    ← lintegral_indicator_one hs]
  change (∫⁻ xv, ((shearAddEquiv n) ⁻¹' s).indicator 1 xv ∂(volume.prod volume)) =
    ∫⁻ xy, s.indicator 1 xy ∂(volume.prod volume)
  rw [lintegral_prod _ (Measurable.aemeasurable
      (measurable_one.indicator (hs.preimage (shearAddEquiv n).measurable))),
    lintegral_prod _ (Measurable.aemeasurable (measurable_one.indicator hs))]
  refine lintegral_congr fun x => ?_
  have hshift := lintegral_add_left_eq_self (μ := (volume : Measure (Fin n → ℝ)))
    (fun v => s.indicator 1 (x, v)) x
  rw [← hshift]
  refine lintegral_congr fun v => ?_
  have hmem : (x, v) ∈ shearAddEquiv n ⁻¹' s ↔ (x, x + v) ∈ s := by
    rw [Set.mem_preimage]; rfl
  let _ := Classical.propDecidable
  simp only [Set.indicator_apply, hmem, Pi.one_apply]

private lemma measurePreserving_swap3 {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] (μ : Measure α) (ν : Measure β) (ρ : Measure γ)
    [SFinite μ] [SFinite ν] [SFinite ρ] :
    MeasurePreserving (fun p : (α × β) × γ => ((p.2, p.1.2), p.1.1))
      ((μ.prod ν).prod ρ) ((ρ.prod ν).prod μ) := by
  let f : (α × β) × γ → (γ × β) × α := fun p => ((p.2, p.1.2), p.1.1)
  have hm : Measurable f :=
    (measurable_snd.prodMk (measurable_snd.comp measurable_fst)).prodMk
      (measurable_fst.comp measurable_fst)
  refine ⟨hm, ?_⟩
  ext s hs
  rw [Measure.map_apply hm hs, ← lintegral_indicator_one (hs.preimage hm),
    ← lintegral_indicator_one hs]
  rw [lintegral_prod _ (Measurable.aemeasurable (measurable_one.indicator (hs.preimage hm))),
    lintegral_prod _ (Measurable.aemeasurable (measurable_one.indicator hs))]
  have heq1 : ∫⁻ x : α × β, (∫⁻ c : γ, (f ⁻¹' s).indicator 1 (x, c) ∂ρ) ∂(μ.prod ν) =
      ∫⁻ a : α, ∫⁻ b : β, ∫⁻ c : γ, s.indicator 1 ((c, b), a) ∂ρ ∂ν ∂μ := by
    rw [lintegral_prod _
      (Measurable.aemeasurable (measurable_one.indicator (hs.preimage hm))).lintegral_prod_right']
    refine lintegral_congr fun a => lintegral_congr fun b => lintegral_congr fun c => ?_
    have hmem : ((a, b), c) ∈ f ⁻¹' s ↔ ((c, b), a) ∈ s := Set.mem_preimage
    let _ := Classical.propDecidable
    simp only [Set.indicator_apply, hmem, Pi.one_apply]
  have heq2 : ∫⁻ x : γ × β, (∫⁻ a : α, s.indicator 1 (x, a) ∂μ) ∂(ρ.prod ν) =
      ∫⁻ c : γ, ∫⁻ b : β, ∫⁻ a : α, s.indicator 1 ((c, b), a) ∂μ ∂ν ∂ρ :=
    lintegral_prod _ (Measurable.aemeasurable (measurable_one.indicator hs)).lintegral_prod_right'
  rw [heq1, heq2]
  have hm_ab : AEMeasurable (Function.uncurry fun a : α => fun b : β =>
      ∫⁻ c : γ, s.indicator 1 ((c, b), a) ∂ρ) (μ.prod ν) :=
    ((Measurable.indicator measurable_one hs).comp
      ((measurable_snd.prodMk (measurable_snd.comp measurable_fst)).prodMk
        (measurable_fst.comp measurable_fst))).aemeasurable.lintegral_prod_right'
  have hm_bc : AEMeasurable (Function.uncurry fun b : β => fun c : γ =>
      ∫⁻ a : α, s.indicator 1 ((c, b), a) ∂μ) (ν.prod ρ) :=
    ((Measurable.indicator measurable_one hs).comp
      (((measurable_snd.comp measurable_fst).prodMk
        (measurable_fst.comp measurable_fst)).prodMk
          measurable_snd)).aemeasurable.lintegral_prod_right'
  calc ∫⁻ a : α, ∫⁻ b : β, ∫⁻ c : γ, s.indicator 1 ((c, b), a) ∂ρ ∂ν ∂μ
      = ∫⁻ b : β, ∫⁻ a : α, ∫⁻ c : γ, s.indicator 1 ((c, b), a) ∂ρ ∂μ ∂ν :=
        lintegral_lintegral_swap hm_ab
    _ = ∫⁻ b : β, ∫⁻ c : γ, ∫⁻ a : α, s.indicator 1 ((c, b), a) ∂μ ∂ρ ∂ν := by
        refine lintegral_congr fun b => ?_
        have hm_ac : AEMeasurable (Function.uncurry fun a : α => fun c : γ =>
            s.indicator 1 ((c, b), a)) (μ.prod ρ) :=
          ((Measurable.indicator (measurable_one : Measurable fun _ : (γ × β) × α => (1 : ℝ≥0∞))
            hs).comp ((measurable_snd.prodMk measurable_const).prodMk measurable_fst)).aemeasurable
        exact lintegral_lintegral_swap hm_ac
    _ = ∫⁻ c : γ, ∫⁻ b : β, ∫⁻ a : α, s.indicator 1 ((c, b), a) ∂μ ∂ν ∂ρ :=
        lintegral_lintegral_swap hm_bc

private lemma fourier_pi_memLp_and_norm_sq_eq {n : ℕ} {h : (Fin n → ℝ) → ℂ}
    (hh_int : Integrable h (volume : Measure (Fin n → ℝ)))
    (hh_l2 : MemLp h 2 (volume : Measure (Fin n → ℝ))) :
    MemLp (fun ξ : Fin n → ℝ => ∫ u : Fin n → ℝ,
      h u * Complex.exp (((-2 * Real.pi * ∑ j : Fin n, u j * ξ j : ℝ) : ℂ) * Complex.I))
      2 (volume : Measure (Fin n → ℝ)) ∧
    ∫ ξ : Fin n → ℝ, ‖∫ u : Fin n → ℝ,
      h u * Complex.exp (((-2 * Real.pi * ∑ j : Fin n, u j * ξ j : ℝ) : ℂ) * Complex.I)‖ ^ 2 =
      ∫ u : Fin n → ℝ, ‖h u‖ ^ 2 := by
  let eLp : (Fin n → ℝ) ≃ᵐ EuclideanSpace ℝ (Fin n) := MeasurableEquiv.toLp 2 (Fin n → ℝ)
  have heLp : MeasurePreserving eLp volume volume :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin n)).symm
  let hE : EuclideanSpace ℝ (Fin n) → ℂ := fun y => h (eLp.symm y)
  have hhE_int : Integrable hE volume :=
    (heLp.symm.integrable_comp_emb eLp.symm.measurableEmbedding).mpr hh_int
  have hhE_l2 : MemLp hE 2 volume :=
    hh_l2.comp_measurePreserving heLp.symm
  have hpl := fourierIntegral_memLp_and_norm_sq_eq hhE_int hhE_l2
  have hF_eq : (fun ξ : Fin n → ℝ => ∫ u : Fin n → ℝ,
      h u * Complex.exp (((-2 * Real.pi * ∑ j : Fin n, u j * ξ j : ℝ) : ℂ) * Complex.I)) =
      fun ξ => 𝓕 hE (eLp ξ) := by
    ext ξ
    rw [Real.fourier_eq', ← heLp.symm.integral_comp' (g := fun u =>
      h u * Complex.exp (((-2 * Real.pi * ∑ j : Fin n, u j * ξ j : ℝ) : ℂ) * Complex.I))]
    refine integral_congr_ae (.of_forall fun y => ?_)
    dsimp only [hE]
    rw [smul_eq_mul, mul_comm (h (eLp.symm y))]
    congr 1
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    refine congrArg (fun s : ℝ => Complex.exp (((-2 * Real.pi * s : ℝ) : ℂ) * Complex.I)) ?_
    refine Finset.sum_congr rfl fun j _ => ?_
    change y j * ξ j = ξ j * y j
    exact mul_comm _ _
  refine ⟨?_, ?_⟩
  · rw [hF_eq]
    exact hpl.1.comp_measurePreserving heLp
  · simp_rw [congrFun hF_eq]
    rw [heLp.integral_comp' (g := fun y => ‖𝓕 hE y‖ ^ 2), hpl.2,
      heLp.symm.integral_comp' (g := fun x => ‖h x‖ ^ 2)]

private lemma weylTransform_plancherel_unit {n : ℕ} {g : (Fin n → ℂ) → ℂ}
    (hg_int : Integrable g (volume : Measure (Fin n → ℂ)))
    (hg_l2 : MemLp g 2 (volume : Measure (Fin n → ℂ))) :
    IsHilbertSchmidt n (weylTransform n 1 g) ∧
      hilbertSchmidtNormSq n (weylTransform n 1 g) =
        (2 * Real.pi) ^ n * ∫ z : Fin n → ℂ, ‖g z‖ ^ 2 := by
  let gUV : (Fin n → ℝ) × (Fin n → ℝ) → ℂ := fun uv => g (realProdEquivComplex n uv)
  have hgUV_int : Integrable gUV (volume.prod volume) :=
    ((measurePreserving_realProdEquivComplex n).integrable_comp_emb
      (realProdEquivComplex n).measurableEmbedding).mpr hg_int
  have hgUV_l2 : MemLp gUV 2 (volume.prod volume) :=
    hg_l2.comp_measurePreserving (measurePreserving_realProdEquivComplex n)
  have hgUV_sq_int : Integrable (fun uv => ‖gUV uv‖ ^ 2) (volume.prod volume) :=
    (memLp_two_iff_integrable_sq_norm hgUV_l2.aestronglyMeasurable).mp hgUV_l2
  have hae_v_int : ∀ᵐ v : Fin n → ℝ, Integrable (fun u : Fin n → ℝ => gUV (u, v)) volume :=
    ((integrable_prod_iff' hgUV_int.aestronglyMeasurable).mp hgUV_int).1
  have hae_v_sq : ∀ᵐ v : Fin n → ℝ, Integrable (fun u : Fin n → ℝ => ‖gUV (u, v)‖ ^ 2) volume :=
    ((integrable_prod_iff' hgUV_sq_int.aestronglyMeasurable).mp hgUV_sq_int).1
  have hae_v_meas : ∀ᵐ v : Fin n → ℝ, AEStronglyMeasurable (fun u => gUV (u, v)) volume :=
    hgUV_l2.aestronglyMeasurable.prodMk_right
  have hae_v_l2 : ∀ᵐ v : Fin n → ℝ, MemLp (fun u : Fin n → ℝ => gUV (u, v)) 2 volume := by
    filter_upwards [hae_v_meas, hae_v_sq] with v hm hsq
    exact (memLp_two_iff_integrable_sq_norm hm).mpr hsq
  let equivWV : (Fin n → ℝ) × (Fin n → ℝ) ≃ᵐ (Fin n → ℝ) × (Fin n → ℝ) :=
    (shearSubEquiv n).trans (shearAddEquiv n)
  have hmp_WV : MeasurePreserving equivWV volume volume :=
    (measurePreserving_shearAddEquiv n).comp (measurePreserving_shearSubEquiv n)
  let K_wv : (Fin n → ℝ) → (Fin n → ℝ) → ℂ := fun w v =>
    ∫ u : Fin n → ℝ, gUV (u, v) *
      Complex.exp (Complex.I * ((∑ j : Fin n, u j * w j : ℝ) : ℂ))
  have hK_wv_meas : AEStronglyMeasurable (Function.uncurry K_wv) (volume.prod volume) := by
    have hmp_s := measurePreserving_swap3
      (volume : Measure (Fin n → ℝ)) (volume : Measure (Fin n → ℝ)) (volume : Measure (Fin n → ℝ))
    have hg3 : AEStronglyMeasurable
        (fun p : ((Fin n → ℝ) × (Fin n → ℝ)) × (Fin n → ℝ) => gUV (p.2, p.1.2))
        ((volume.prod volume).prod volume) :=
      hgUV_l2.aestronglyMeasurable.comp_fst.comp_measurePreserving hmp_s
    have hexp3 : Continuous (fun p : ((Fin n → ℝ) × (Fin n → ℝ)) × (Fin n → ℝ) =>
        Complex.exp (Complex.I * ((∑ j : Fin n, p.2 j * p.1.1 j : ℝ) : ℂ))) := by fun_prop
    exact (hg3.mul hexp3.aestronglyMeasurable).integral_prod_right'
  let K : (Fin n → ℝ) → (Fin n → ℝ) → ℂ := fun x y =>
    Function.uncurry K_wv (equivWV.symm (x, y))
  have hK_eq (x y : Fin n → ℝ) :
      K x y = ∫ u : Fin n → ℝ, gUV (u, y - x) *
        Complex.exp (Complex.I * ((∑ j : Fin n, u j * ((x j + y j) / 2) : ℝ) : ℂ)) := by
    dsimp only [K, K_wv, equivWV, MeasurableEquiv.trans_symm, MeasurableEquiv.symm_mk,
      MeasurableEquiv.coe_trans, Function.comp_apply, shearAddEquiv, shearSubEquiv,
      MeasurableEquiv.coe_mk, Equiv.coe_fn_symm_mk, Function.uncurry_apply_pair]
    refine integral_congr_ae (.of_forall fun u => ?_)
    refine congrArg (fun z : ℝ => gUV (u, y - x) * Complex.exp (Complex.I * (z : ℂ))) ?_
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply]
    ring
  have hK_meas : AEStronglyMeasurable (Function.uncurry K) (volume.prod volume) :=
    hK_wv_meas.comp_quasiMeasurePreserving hmp_WV.symm.quasiMeasurePreserving
  have hK_wv_slice : ∀ᵐ v : Fin n → ℝ,
      MemLp (fun w : Fin n → ℝ => K_wv w v) 2 volume ∧
        ∫ w : Fin n → ℝ, ‖K_wv w v‖ ^ 2 =
          (2 * Real.pi) ^ n * ∫ u : Fin n → ℝ, ‖gUV (u, v)‖ ^ 2 := by
    filter_upwards [hae_v_int, hae_v_l2] with v hv_int hv_l2
    have hpl := fourier_pi_memLp_and_norm_sq_eq hv_int hv_l2
    let Fv : (Fin n → ℝ) → ℂ := fun ξ => ∫ u : Fin n → ℝ,
      gUV (u, v) * Complex.exp (((-2 * Real.pi * ∑ j : Fin n, u j * ξ j : ℝ) : ℂ) * Complex.I)
    have hkw_eq : (fun w : Fin n → ℝ => K_wv w v) =
        fun w => Fv (-((2 * Real.pi)⁻¹ • w)) := by
      ext w
      dsimp only [K_wv, Fv]
      refine integral_congr_ae (.of_forall fun u => ?_)
      dsimp only
      rw [mul_comm _ Complex.I]
      congr 2
      have hpi : (2 * Real.pi) ≠ 0 := (mul_pos two_pos Real.pi_pos).ne'
      have hdot : ∑ j : Fin n, u j * (-((2 * Real.pi)⁻¹ • w)) j =
          -(2 * Real.pi)⁻¹ * ∑ j : Fin n, u j * w j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
        ring
      rw [hdot]
      congr 1
      push_cast
      field_simp [hpi]
    simp_rw [congrFun hkw_eq]
    let c : ℝ := (2 * Real.pi)⁻¹
    have hc : 0 < c := inv_pos.mpr (mul_pos two_pos Real.pi_pos)
    have hqmp_smul : QuasiMeasurePreserving (fun w : Fin n → ℝ => c • w) volume volume := by
      refine ⟨(measurable_const_smul c).aemeasurable, ?_⟩
      rw [Measure.map_addHaar_smul volume hc.ne']
      exact Measure.AbsolutelyContinuous.smul_left .rfl _
    have hqmp : QuasiMeasurePreserving (fun w : Fin n → ℝ => -(c • w)) volume volume :=
      (Measure.measurePreserving_neg volume).quasiMeasurePreserving.comp hqmp_smul
    have hmem_neg : MemLp (fun w : Fin n → ℝ => Fv (-w)) 2 volume :=
      hpl.1.comp_measurePreserving (Measure.measurePreserving_neg volume)
    have hmem_c : MemLp (fun w : Fin n → ℝ => Fv (-(c • w))) 2 volume := by
      have hm : AEStronglyMeasurable (fun w : Fin n → ℝ => Fv (-(c • w))) volume :=
        hpl.1.aestronglyMeasurable.comp_quasiMeasurePreserving hqmp
      have hsq : Integrable (fun w : Fin n → ℝ => ‖Fv (-(c • w))‖ ^ 2) volume := by
        have h1 : Integrable (fun w : Fin n → ℝ => ‖Fv (-w)‖ ^ 2) volume :=
          (memLp_two_iff_integrable_sq_norm hmem_neg.aestronglyMeasurable).mp hmem_neg
        have hcomp := (integrable_comp_smul_iff volume
          (fun w : Fin n → ℝ => ‖Fv (-w)‖ ^ 2) hc.ne').mpr h1
        simpa only [smul_neg] using hcomp
      exact (memLp_two_iff_integrable_sq_norm hm).mpr hsq
    refine ⟨hmem_c, ?_⟩
    have hint1 : (∫ w : Fin n → ℝ, ‖Fv (-(c • w))‖ ^ 2) =
        (c ^ Module.finrank ℝ (Fin n → ℝ))⁻¹ *
          ∫ y : Fin n → ℝ, ‖Fv (-y)‖ ^ 2 := by
      have hcomp := Measure.integral_comp_smul_of_nonneg
        (μ := (volume : Measure (Fin n → ℝ)))
        (fun y : Fin n → ℝ => ‖Fv (-y)‖ ^ 2) c (hR := hc.le)
      simpa only [smul_neg, smul_eq_mul] using hcomp
    rw [hint1, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_fin,
      Module.finrank_self, smul_eq_mul, mul_one]
    have hc_pow : (c ^ n)⁻¹ = (2 * Real.pi) ^ n := by dsimp only [c]; rw [inv_pow, inv_inv]
    rw [hc_pow, integral_neg_eq_self (fun y : Fin n → ℝ => ‖Fv y‖ ^ 2), hpl.2]
  have hK_norm_sq : MemLp (Function.uncurry K) 2 (volume.prod volume) ∧
      ∫ x : Fin n → ℝ, ∫ y : Fin n → ℝ, ‖K x y‖ ^ 2 =
        (2 * Real.pi) ^ n * ∫ z : Fin n → ℂ, ‖g z‖ ^ 2 := by
    have hK_wv_sq_int :
        Integrable (fun wv : (Fin n → ℝ) × (Fin n → ℝ) => ‖Function.uncurry K_wv wv‖ ^ 2)
          (volume.prod volume) := by
      have hm : AEStronglyMeasurable (fun wv => ‖Function.uncurry K_wv wv‖ ^ 2)
          (volume.prod volume) := hK_wv_meas.norm.pow 2
      have hv_int_fin : Integrable (fun v : Fin n → ℝ =>
          ∫ w : Fin n → ℝ, ‖‖Function.uncurry K_wv (w, v)‖ ^ 2‖) volume := by
        have hcongr : (fun v : Fin n → ℝ =>
            ∫ w : Fin n → ℝ, ‖‖Function.uncurry K_wv (w, v)‖ ^ 2‖) =ᵐ[volume]
            fun v => (2 * Real.pi) ^ n * ∫ u : Fin n → ℝ, ‖gUV (u, v)‖ ^ 2 := by
          filter_upwards [hK_wv_slice] with v hv
          simp only [Real.norm_of_nonneg (sq_nonneg _), Function.uncurry_apply_pair]
          exact hv.2
        have h_rhs : Integrable (fun v : Fin n → ℝ =>
            (2 * Real.pi) ^ n * ∫ u : Fin n → ℝ, ‖gUV (u, v)‖ ^ 2) volume :=
          hgUV_sq_int.integral_prod_right.const_mul _
        exact h_rhs.congr hcongr.symm
      have hae_w : ∀ᵐ v : Fin n → ℝ, Integrable (fun w => ‖K_wv w v‖ ^ 2) volume := by
        filter_upwards [hK_wv_slice] with v hv
        exact (memLp_two_iff_integrable_sq_norm hv.1.aestronglyMeasurable).mp hv.1
      rw [integrable_prod_iff' hm]
      exact ⟨hae_w, hv_int_fin⟩
    have hK_sq_int :
        Integrable (fun xy : (Fin n → ℝ) × (Fin n → ℝ) => ‖Function.uncurry K xy‖ ^ 2)
          (volume.prod volume) :=
      (hmp_WV.symm.integrable_comp_emb equivWV.symm.measurableEmbedding).mpr hK_wv_sq_int
    have hK_mem : MemLp (Function.uncurry K) 2 (volume.prod volume) :=
      (memLp_two_iff_integrable_sq_norm hK_meas).mpr hK_sq_int
    have hint_eq : ∫ x : Fin n → ℝ, ∫ y : Fin n → ℝ, ‖K x y‖ ^ 2 =
        (2 * Real.pi) ^ n * ∫ z : Fin n → ℂ, ‖g z‖ ^ 2 := by
      calc ∫ x : Fin n → ℝ, ∫ y : Fin n → ℝ, ‖K x y‖ ^ 2
          = ∫ xy : (Fin n → ℝ) × (Fin n → ℝ), ‖Function.uncurry K xy‖ ^ 2 :=
            (integral_prod _ hK_sq_int).symm
        _ = ∫ wv : (Fin n → ℝ) × (Fin n → ℝ), ‖Function.uncurry K_wv wv‖ ^ 2 :=
            hmp_WV.symm.integral_comp' (g := fun wv => ‖Function.uncurry K_wv wv‖ ^ 2)
        _ = ∫ v : Fin n → ℝ, ∫ w : Fin n → ℝ, ‖K_wv w v‖ ^ 2 :=
            integral_prod_symm _ hK_wv_sq_int
        _ = ∫ v : Fin n → ℝ, (2 * Real.pi) ^ n * ∫ u : Fin n → ℝ, ‖gUV (u, v)‖ ^ 2 := by
            refine integral_congr_ae ?_
            filter_upwards [hK_wv_slice] with v hv
            exact hv.2
        _ = (2 * Real.pi) ^ n * ∫ v : Fin n → ℝ, ∫ u : Fin n → ℝ, ‖gUV (u, v)‖ ^ 2 :=
            integral_const_mul _ _
        _ = (2 * Real.pi) ^ n * ∫ uv : (Fin n → ℝ) × (Fin n → ℝ), ‖gUV uv‖ ^ 2 := by
            congr 1
            exact (integral_prod_symm _ hgUV_sq_int).symm
        _ = (2 * Real.pi) ^ n * ∫ z : Fin n → ℂ, ‖g z‖ ^ 2 := by
            congr 1
            exact (measurePreserving_realProdEquivComplex n).integral_comp'
              (g := fun z : Fin n → ℂ => ‖g z‖ ^ 2)
    exact ⟨hK_mem, hint_eq⟩
  let K_sq_xy := (memLp_two_iff_integrable_sq_norm hK_meas).mp hK_norm_sq.1
  have hae_x_K : ∀ᵐ x : Fin n → ℝ, MemLp (fun y : Fin n → ℝ => K x y) 2 volume := by
    have hae_m := hK_meas.prodMk_left
    have hae_i := ((integrable_prod_iff K_sq_xy.aestronglyMeasurable).mp K_sq_xy).1
    filter_upwards [hae_m, hae_i] with x hx_m hx_i
    exact (memLp_two_iff_integrable_sq_norm hx_m).mpr hx_i
  let T : L2Rn n →L[ℂ] L2Rn n := weylTransform n 1 g
  let k : (Fin n → ℕ) → (Fin n → ℝ) → ℂ := fun α x =>
    ∫ y : Fin n → ℝ, K x y * (hermiteFun n α y : ℂ)
  have hnorm_hermite (γ : Fin n → ℕ) : ‖hermiteFunLp n 1 γ‖ = 1 := by
    have hn1 := inner_hermiteFunLp (n := n) one_ne_zero γ γ
    simp only [↓reduceIte] at hn1
    rw [inner_self_eq_norm_sq_to_K] at hn1
    have hsq : ‖hermiteFunLp n 1 γ‖ ^ 2 = 1 := by exact_mod_cast (congrArg Complex.re hn1)
    nlinarith [norm_nonneg (hermiteFunLp n 1 γ)]
  have hk_mem (α : Fin n → ℕ) : MemLp (k α) 2 volume := by
    have hmeas : AEStronglyMeasurable (k α) volume := by
      have hm2 : AEStronglyMeasurable (fun xy : (Fin n → ℝ) × (Fin n → ℝ) =>
          K xy.1 xy.2 * (hermiteFun n α xy.2 : ℂ)) (volume.prod volume) :=
        hK_meas.mul
          (Complex.continuous_ofReal.comp (continuous_hermiteFun n α)).aestronglyMeasurable.comp_snd
      simpa only [k] using hm2.integral_prod_right'
    have hsq : Integrable (fun x : Fin n → ℝ => ‖k α x‖ ^ 2) volume := by
      have hdom : Integrable (fun x : Fin n → ℝ => ∫ y : Fin n → ℝ, ‖K x y‖ ^ 2) volume :=
        K_sq_xy.integral_prod_left
      refine hdom.mono' (hmeas.norm.pow 2) ?_
      filter_upwards [hae_x_K] with x hx_K
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have hφ_mem : MemLp (fun y : Fin n → ℝ => (hermiteFun n α y : ℂ)) 2 volume :=
        hermiteFun_memLp n α
      have h1 : hermiteFunLp n 1 α = hφ_mem.toLp _ := by
        rw [hermiteFunLp_eq_toLp]
        · congr 1; ext y; rw [hermiteFunScaled_one]
        · simpa only [hermiteFunScaled_one] using hφ_mem
      have hnorm_φ : ‖hφ_mem.toLp (fun y : Fin n → ℝ => (hermiteFun n α y : ℂ))‖ = 1 := by
        rw [← h1]; exact hnorm_hermite α
      have hnorm_K : ‖hx_K.toLp (K x)‖ ^ 2 = ∫ y : Fin n → ℝ, ‖K x y‖ ^ 2 := by
        rw [l2_norm_sq_eq_integral]
        refine integral_congr_ae ?_
        filter_upwards [hx_K.coeFn_toLp] with y hy
        rw [hy]
      have hinn : ‖k α x‖ ≤ ‖hx_K.toLp (K x)‖ *
          ‖hφ_mem.toLp (fun y : Fin n → ℝ => (hermiteFun n α y : ℂ))‖ := by
        have hcongr : (fun y => ⟪(hx_K.toLp (K x)) y,
            (hφ_mem.toLp (fun y : Fin n → ℝ => (hermiteFun n α y : ℂ))) y⟫_ℂ) =ᵐ[volume]
            fun y => starRingEnd ℂ (K x y) * (hermiteFun n α y : ℂ) := by
          filter_upwards [hx_K.coeFn_toLp, hφ_mem.coeFn_toLp] with y hy1 hy2
          rw [hy1, hy2, RCLike.inner_apply, mul_comm]
        rw [← Complex.norm_conj (k α x)]
        have hcs' := @norm_inner_le_norm ℂ (L2Rn n) _ _ _ (hx_K.toLp (K x))
          (hφ_mem.toLp (fun y : Fin n → ℝ => (hermiteFun n α y : ℂ)))
        have hstar : starRingEnd ℂ (k α x) =
            ⟪hx_K.toLp (K x), hφ_mem.toLp (fun y : Fin n → ℝ => (hermiteFun n α y : ℂ))⟫_ℂ := by
          dsimp only [k]
          rw [MeasureTheory.L2.inner_def, integral_congr_ae hcongr, ← integral_conj]
          refine integral_congr_ae (.of_forall fun y => ?_)
          dsimp only
          rw [map_mul, Complex.conj_ofReal]
        rwa [← hstar] at hcs'
      rw [hnorm_φ, mul_one] at hinn
      calc ‖k α x‖ ^ 2 ≤ ‖hx_K.toLp (K x)‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hinn 2
        _ = ∫ y : Fin n → ℝ, ‖K x y‖ ^ 2 := hnorm_K
    exact (memLp_two_iff_integrable_sq_norm hmeas).mpr hsq
  have hinner_match (α β : Fin n → ℕ) :
      ⟪hermiteFunLp n 1 β, T (hermiteFunLp n 1 α)⟫_ℂ =
        ⟪hermiteFunLp n 1 β, (hk_mem α).toLp (k α)⟫_ℂ := by
    rw [inner_weylTransform hg_int]
    let F_trip : ((Fin n → ℝ) × (Fin n → ℝ)) × (Fin n → ℝ) → ℂ := fun p =>
      gUV p.1 * (hermiteFun n β p.2 : ℂ) *
        Complex.exp (Complex.I * ((∑ j : Fin n, p.1.1 j * p.2 j +
          (∑ j : Fin n, p.1.1 j * p.1.2 j) / 2 : ℝ) : ℂ)) *
        (hermiteFun n α (p.2 + p.1.2) : ℂ)
    have hF_meas : AEStronglyMeasurable F_trip ((volume.prod volume).prod volume) := by
      have hm1 : AEStronglyMeasurable (fun p : ((Fin n → ℝ) × (Fin n → ℝ)) × (Fin n → ℝ) =>
          gUV p.1) ((volume.prod volume).prod volume) := hgUV_int.aestronglyMeasurable.comp_fst
      have hm2 : Continuous (fun p : ((Fin n → ℝ) × (Fin n → ℝ)) × (Fin n → ℝ) =>
          (hermiteFun n β p.2 : ℂ) *
            Complex.exp (Complex.I * ((∑ j : Fin n, p.1.1 j * p.2 j +
              (∑ j : Fin n, p.1.1 j * p.1.2 j) / 2 : ℝ) : ℂ)) *
            (hermiteFun n α (p.2 + p.1.2) : ℂ)) := by
        refine ((Complex.continuous_ofReal.comp (continuous_hermiteFun n β)).comp
          continuous_snd).mul ?_ |>.mul ?_
        · fun_prop
        · exact (Complex.continuous_ofReal.comp (continuous_hermiteFun n α)).comp
            (continuous_snd.add (continuous_snd.comp continuous_fst))
      have heq : F_trip = fun p => gUV p.1 * ((hermiteFun n β p.2 : ℂ) *
          Complex.exp (Complex.I * ((∑ j : Fin n, p.1.1 j * p.2 j +
            (∑ j : Fin n, p.1.1 j * p.1.2 j) / 2 : ℝ) : ℂ)) *
          (hermiteFun n α (p.2 + p.1.2) : ℂ)) := by ext p; dsimp only [F_trip]; ring
      rw [heq]
      exact hm1.mul hm2.aestronglyMeasurable
    have hF_int : Integrable F_trip ((volume.prod volume).prod volume) := by
      have hae_uv : ∀ᵐ uv : (Fin n → ℝ) × (Fin n → ℝ),
          Integrable (fun x : Fin n → ℝ => F_trip (uv, x)) volume := by
        filter_upwards with uv
        have h1 : MemLp (fun x : Fin n → ℝ => (hermiteFun n β x : ℂ)) 2 volume :=
          hermiteFun_memLp n β
        have h2 : MemLp (fun x : Fin n → ℝ => (hermiteFun n α (x + uv.2) : ℂ)) 2 volume :=
          (hermiteFun_memLp n α).comp_measurePreserving (measurePreserving_add_right volume uv.2)
        have h12 : Integrable (fun x : Fin n → ℝ =>
            (hermiteFun n β x : ℂ) * (hermiteFun n α (x + uv.2) : ℂ)) volume :=
          h1.integrable_mul h2
        have hm_slice : AEStronglyMeasurable (fun x : Fin n → ℝ => F_trip (uv, x)) volume := by
          have hc1 : Continuous (fun x : Fin n → ℝ => (hermiteFun n β x : ℂ)) :=
            Complex.continuous_ofReal.comp (continuous_hermiteFun n β)
          have hc2 : Continuous (fun x : Fin n → ℝ => (hermiteFun n α (x + uv.2) : ℂ)) :=
            (Complex.continuous_ofReal.comp (continuous_hermiteFun n α)).comp
              (continuous_id.add continuous_const)
          have hc3 : Continuous (fun x : Fin n → ℝ =>
              Complex.exp (Complex.I * ((∑ j : Fin n, uv.1 j * x j +
                (∑ j : Fin n, uv.1 j * uv.2 j) / 2 : ℝ) : ℂ))) := by fun_prop
          exact (((continuous_const (y := gUV uv)).mul hc1).mul hc3 |>.mul hc2).aestronglyMeasurable
        refine (h12.norm.const_mul ‖gUV uv‖).mono' hm_slice (.of_forall fun x => ?_)
        dsimp only [F_trip]
        rw [norm_mul, norm_mul, norm_mul, norm_mul]
        have hexp : ‖Complex.exp (Complex.I * ((∑ j : Fin n, uv.1 j * x j +
            (∑ j : Fin n, uv.1 j * uv.2 j) / 2 : ℝ) : ℂ))‖ = 1 := by
          rw [mul_comm Complex.I]; exact Complex.norm_exp_ofReal_mul_I _
        rw [hexp, mul_one, mul_assoc]
      have hint_uv : Integrable (fun uv : (Fin n → ℝ) × (Fin n → ℝ) =>
          ∫ x : Fin n → ℝ, ‖F_trip (uv, x)‖) (volume.prod volume) := by
        refine hgUV_int.norm.mono' ?_ (.of_forall fun uv => ?_)
        · exact hF_meas.norm.integral_prod_right'
        · rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
          have hnorm_x : (fun x : Fin n → ℝ => ‖F_trip (uv, x)‖) =
              fun x => ‖gUV uv‖ * (|hermiteFun n β x| * |hermiteFun n α (x + uv.2)|) := by
            ext x
            dsimp only [F_trip]
            rw [norm_mul, norm_mul, norm_mul]
            have hexp : ‖Complex.exp (Complex.I * ((∑ j : Fin n, uv.1 j * x j +
                (∑ j : Fin n, uv.1 j * uv.2 j) / 2 : ℝ) : ℂ))‖ = 1 := by
              rw [mul_comm Complex.I]; exact Complex.norm_exp_ofReal_mul_I _
            rw [hexp, mul_one, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
              Real.norm_eq_abs, mul_assoc]
          rw [hnorm_x, integral_const_mul]
          have hcs_x : ∫ x : Fin n → ℝ, |hermiteFun n β x| * |hermiteFun n α (x + uv.2)| ≤ 1 := by
            let f1 : L2Rn n := (hermiteFun_memLp n β).toLp _
            let f2 : L2Rn n := ((hermiteFun_memLp n α).comp_measurePreserving
              (measurePreserving_add_right volume uv.2)).toLp _
            have hf1_norm : ‖f1‖ = 1 := by
              have : hermiteFunLp n 1 β = f1 := by
                rw [hermiteFunLp_eq_toLp]
                · congr 1; ext x; rw [hermiteFunScaled_one]
                · simpa only [hermiteFunScaled_one] using hermiteFun_memLp n β
              rw [← this]; exact hnorm_hermite β
            have hf2_norm : ‖f2‖ = 1 := by
              have hsq : ‖f2‖ ^ 2 = 1 := by
                rw [l2_norm_sq_eq_integral f2]
                have hc : (fun x : Fin n → ℝ => ‖f2 x‖ ^ 2) =ᵐ[volume]
                    fun x => ‖(hermiteFun n α (x + uv.2) : ℂ)‖ ^ 2 := by
                  filter_upwards [((hermiteFun_memLp n α).comp_measurePreserving
                    (measurePreserving_add_right volume uv.2)).coeFn_toLp] with x hx
                  change f2 x = (hermiteFun n α (x + uv.2) : ℂ) at hx
                  rw [hx]
                rw [integral_congr_ae hc]
                rw [integral_add_right_eq_self (fun x : Fin n → ℝ => ‖(hermiteFun n α x : ℂ)‖ ^ 2)
                  uv.2]
                have hc1 : (fun x => ‖(hermiteFun n α x : ℂ)‖ ^ 2) =
                    fun x => hermiteFun n α x * hermiteFun n α x := by
                  ext x; rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, sq]
                rw [hc1, integral_hermiteFun_mul n α α]
                simp
              nlinarith [norm_nonneg f2]
            have hint12 : ∫ x : Fin n → ℝ, |hermiteFun n β x| * |hermiteFun n α (x + uv.2)| ≤
                ‖f1‖ * ‖f2‖ := by
              have hm_a : MemLp (fun x : Fin n → ℝ => ((|hermiteFun n β x| : ℝ) : ℂ)) 2 volume :=
                (hermiteFun_memLp n β).mono
                  (Complex.continuous_ofReal.comp
                    (Continuous.abs (continuous_hermiteFun n β))).aestronglyMeasurable
                  (.of_forall fun x => by
                    simp only [Complex.norm_real, Real.norm_eq_abs, abs_abs]
                    exact le_rfl)
              have hm_b :
                  MemLp (fun x : Fin n → ℝ => ((|hermiteFun n α (x + uv.2)| : ℝ) : ℂ)) 2 volume :=
                ((hermiteFun_memLp n α).comp_measurePreserving
                  (measurePreserving_add_right volume uv.2)).mono
                  (Complex.continuous_ofReal.comp
                    (Continuous.abs ((continuous_hermiteFun n α).comp
                      (continuous_id.add continuous_const)))).aestronglyMeasurable
                  (.of_forall fun x => by
                    dsimp only [Function.comp_apply]
                    simp only [Complex.norm_real, Real.norm_eq_abs, abs_abs]
                    exact le_rfl)
              have hcs_ab := @norm_inner_le_norm ℂ (L2Rn n) _ _ _ (hm_a.toLp _) (hm_b.toLp _)
              have hin_eq : ⟪hm_a.toLp _, hm_b.toLp _⟫_ℂ =
                  ((∫ x : Fin n → ℝ,
                    |hermiteFun n β x| * |hermiteFun n α (x + uv.2)| : ℝ) : ℂ) := by
                rw [MeasureTheory.L2.inner_def]
                have hce : (fun x => ⟪(hm_a.toLp _) x, (hm_b.toLp _) x⟫_ℂ) =ᵐ[volume]
                    fun x => ((|hermiteFun n β x| * |hermiteFun n α (x + uv.2)| : ℝ) : ℂ) := by
                  filter_upwards [hm_a.coeFn_toLp, hm_b.coeFn_toLp] with x hxa hxb
                  rw [hxa, hxb, RCLike.inner_apply, Complex.conj_ofReal, ← Complex.ofReal_mul,
                    mul_comm]
                rw [integral_congr_ae hce]
                exact integral_ofReal
              rw [hin_eq, Complex.norm_real, Real.norm_of_nonneg (integral_nonneg fun _ =>
                mul_nonneg (abs_nonneg _) (abs_nonneg _))] at hcs_ab
              have hna : ‖hm_a.toLp _‖ = ‖f1‖ := by
                rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), l2_norm_sq_eq_integral,
                  l2_norm_sq_eq_integral]
                refine integral_congr_ae ?_
                filter_upwards [hm_a.coeFn_toLp, (hermiteFun_memLp n β).coeFn_toLp] with x hx1 hx2
                rw [hx1, hx2]; simp
              have hnb : ‖hm_b.toLp _‖ = ‖f2‖ := by
                rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), l2_norm_sq_eq_integral,
                  l2_norm_sq_eq_integral]
                refine integral_congr_ae ?_
                filter_upwards [hm_b.coeFn_toLp, ((hermiteFun_memLp n α).comp_measurePreserving
                  (measurePreserving_add_right volume uv.2)).coeFn_toLp] with x hx1 hx2
                rw [hx1, hx2]; simp
              rwa [hna, hnb] at hcs_ab
            rw [hf1_norm, hf2_norm, mul_one] at hint12
            exact hint12
          calc ‖gUV uv‖ * ∫ x : Fin n → ℝ, |hermiteFun n β x| * |hermiteFun n α (x + uv.2)|
              ≤ ‖gUV uv‖ * 1 := mul_le_mul_of_nonneg_left hcs_x (norm_nonneg _)
            _ = ‖gUV uv‖ := mul_one _
      exact (integrable_prod_iff hF_meas).mpr ⟨hae_uv, hint_uv⟩
    have hL_eq :
        (∫ z : Fin n → ℂ,
          g z * ⟪hermiteFunLp n 1 β, schrodingerRep n 1 ⟨z, 0⟩ (hermiteFunLp n 1 α)⟫_ℂ) =
          ∫ p : ((Fin n → ℝ) × (Fin n → ℝ)) × (Fin n → ℝ), F_trip p := by
      change _ = ∫ p : ((Fin n → ℝ) × (Fin n → ℝ)) × (Fin n → ℝ),
        F_trip p ∂((volume.prod volume).prod volume)
      rw [← (measurePreserving_realProdEquivComplex n).integral_comp' (g := fun z =>
          g z * ⟪hermiteFunLp n 1 β, schrodingerRep n 1 ⟨z, 0⟩ (hermiteFunLp n 1 α)⟫_ℂ),
        integral_prod F_trip hF_int]
      refine integral_congr_ae (.of_forall fun uv => ?_)
      dsimp only [gUV]
      let z := realProdEquivComplex n uv
      have hz_re : ∀ j, (z j).re = uv.1 j := fun j => by
        dsimp only [z]; rw [realProdEquivComplex_apply]; simp
      have hz_im : ∀ j, (z j).im = uv.2 j := fun j => by
        dsimp only [z]; rw [realProdEquivComplex_apply]; simp
      rw [MeasureTheory.L2.inner_def, ← integral_const_mul]
      have hα_shift : (fun x => (hermiteFunLp n 1 α) (x + fun j => (z j).im)) =ᵐ[volume]
          fun x => (hermiteFun n α (x + uv.2) : ℂ) := by
        have h1 : (fun j => (z j).im) = uv.2 := funext hz_im
        rw [h1]
        have hmp := measurePreserving_add_right (volume : Measure (Fin n → ℝ)) uv.2
        filter_upwards [hmp.quasiMeasurePreserving.ae_eq_comp
          (hermiteFunLp_coeFn one_ne_zero α)] with x hx
        have h2 : (hermiteFunLp n 1 α) (x + uv.2) =
            (hermiteFunScaled n 1 α (x + uv.2) : ℂ) := hx
        rw [h2, hermiteFunScaled_one]
      refine integral_congr_ae ?_
      filter_upwards [hermiteFunLp_coeFn one_ne_zero β,
        schrodingerRep_coeFn 1 ⟨z, 0⟩ (hermiteFunLp n 1 α), hα_shift] with x hxβ hrep hxα
      rw [hxβ, hrep, schrodingerApply_eq, hermiteFunScaled_one, RCLike.inner_apply,
        Complex.conj_ofReal, hxα]
      simp only [Complex.ofReal_one, mul_one, zero_add, hz_re, hz_im, div_eq_mul_inv]
      rw [← show gUV uv = g (realProdEquivComplex n uv) from rfl]
      dsimp only [F_trip]
      simp only [div_eq_mul_inv]
      ring
    let equivTrip : ((Fin n → ℝ) × (Fin n → ℝ)) × (Fin n → ℝ) ≃ᵐ
        ((Fin n → ℝ) × (Fin n → ℝ)) × (Fin n → ℝ) :=
      { toFun := fun ⟨⟨u, v⟩, x⟩ => ⟨⟨x, x + v⟩, u⟩
        invFun := fun ⟨⟨x, y⟩, u⟩ => ⟨⟨u, y - x⟩, x⟩
        left_inv := fun ⟨⟨u, v⟩, x⟩ => by ext j <;> simp
        right_inv := fun ⟨⟨x, y⟩, u⟩ => by ext j <;> simp
        measurable_toFun :=
          (measurable_snd.prodMk (measurable_snd.add (measurable_snd.comp measurable_fst))).prodMk
            (measurable_fst.comp measurable_fst)
        measurable_invFun :=
          ((measurable_snd).prodMk ((measurable_snd.comp measurable_fst).sub
            (measurable_fst.comp measurable_fst))).prodMk (measurable_fst.comp measurable_fst) }
    have hmp_trip : MeasurePreserving equivTrip ((volume.prod volume).prod volume)
        ((volume.prod volume).prod volume) := by
      have h1 : MeasurePreserving (fun p : ((Fin n → ℝ) × (Fin n → ℝ)) × (Fin n → ℝ) =>
          ((p.2, p.1.2), p.1.1))
          ((volume.prod volume).prod volume) ((volume.prod volume).prod volume) :=
        measurePreserving_swap3 volume volume volume
      have h2 : MeasurePreserving (fun p : ((Fin n → ℝ) × (Fin n → ℝ)) × (Fin n → ℝ) =>
          (shearAddEquiv n p.1, p.2))
          ((volume.prod volume).prod volume) ((volume.prod volume).prod volume) :=
        (measurePreserving_shearAddEquiv n).prod (MeasurePreserving.id volume)
      have heq : ⇑equivTrip = (fun p => (shearAddEquiv n p.1, p.2)) ∘
          (fun p : ((Fin n → ℝ) × (Fin n → ℝ)) × (Fin n → ℝ) => ((p.2, p.1.2), p.1.1)) := by
        ext ⟨⟨u, v⟩, x⟩ <;> rfl
      refine ⟨equivTrip.measurable, ?_⟩
      change Measure.map (⇑equivTrip) _ = _
      rw [heq]
      exact (h2.comp h1).map_eq
    have hR_eq :
        (∫ p : ((Fin n → ℝ) × (Fin n → ℝ)) × (Fin n → ℝ), F_trip p) =
          ⟪hermiteFunLp n 1 β, (hk_mem α).toLp (k α)⟫_ℂ := by
      let G_trip : ((Fin n → ℝ) × (Fin n → ℝ)) × (Fin n → ℝ) → ℂ := fun q =>
        F_trip (equivTrip.symm q)
      have hG_int : Integrable G_trip ((volume.prod volume).prod volume) :=
        (hmp_trip.symm.integrable_comp_emb equivTrip.symm.measurableEmbedding).mpr hF_int
      change (∫ p : ((Fin n → ℝ) × (Fin n → ℝ)) × (Fin n → ℝ),
        F_trip p ∂((volume.prod volume).prod volume)) = _
      rw [← hmp_trip.symm.integral_comp' (g := F_trip)]
      change (∫ q : ((Fin n → ℝ) × (Fin n → ℝ)) × (Fin n → ℝ),
        G_trip q ∂((volume.prod volume).prod volume)) = _
      rw [integral_prod G_trip hG_int]
      have hinner_u : (fun xy : (Fin n → ℝ) × (Fin n → ℝ) => ∫ u : Fin n → ℝ, G_trip (xy, u)) =
          fun xy =>
            (hermiteFun n β xy.1 : ℂ) * Function.uncurry K xy * (hermiteFun n α xy.2 : ℂ) := by
        ext ⟨x, y⟩
        have hG_app : (fun u : Fin n → ℝ => G_trip ((x, y), u)) =
            fun u : Fin n → ℝ => (hermiteFun n β x : ℂ) * (gUV (u, y - x) *
              Complex.exp (Complex.I * ((∑ j : Fin n, u j * ((x j + y j) / 2) : ℝ) : ℂ))) *
              (hermiteFun n α y : ℂ) := by
          ext u
          change F_trip ((u, y - x), x) = _
          dsimp only [F_trip]
          rw [add_sub_cancel]
          have harg : (∑ j : Fin n, u j * x j + (∑ j : Fin n, u j * (y - x) j) / 2 : ℝ) =
              ∑ j : Fin n, u j * ((x j + y j) / 2) := by
            simp only [Pi.sub_apply]
            rw [Finset.sum_div, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun j _ => by ring
          rw [harg]
          ring
        rw [hG_app, integral_mul_const, integral_const_mul, ← hK_eq x y]
        dsimp only [Function.uncurry_apply_pair]
      rw [hinner_u]
      have hxy_int : Integrable (fun xy : (Fin n → ℝ) × (Fin n → ℝ) =>
          (hermiteFun n β xy.1 : ℂ) * Function.uncurry K xy * (hermiteFun n α xy.2 : ℂ))
          (volume.prod volume) := by
        have hK2 : MemLp (Function.uncurry K) 2 (volume.prod volume) := hK_norm_sq.1
        have hβα2 : MemLp (fun xy : (Fin n → ℝ) × (Fin n → ℝ) =>
            (hermiteFun n β xy.1 : ℂ) * (hermiteFun n α xy.2 : ℂ)) 2 (volume.prod volume) := by
          have hb2 := hermiteFun_memLp n β
          have ha2 := hermiteFun_memLp n α
          have hm : AEStronglyMeasurable (fun xy : (Fin n → ℝ) × (Fin n → ℝ) =>
              (hermiteFun n β xy.1 : ℂ) * (hermiteFun n α xy.2 : ℂ)) (volume.prod volume) :=
            ((Complex.continuous_ofReal.comp
                (continuous_hermiteFun n β)).aestronglyMeasurable.comp_fst).mul
              ((Complex.continuous_ofReal.comp
                  (continuous_hermiteFun n α)).aestronglyMeasurable.comp_snd)
          have hsq : Integrable (fun xy : (Fin n → ℝ) × (Fin n → ℝ) =>
              ‖(hermiteFun n β xy.1 : ℂ) * (hermiteFun n α xy.2 : ℂ)‖ ^ 2)
              (volume.prod volume) := by
            have heq : (fun xy : (Fin n → ℝ) × (Fin n → ℝ) =>
                ‖(hermiteFun n β xy.1 : ℂ) * (hermiteFun n α xy.2 : ℂ)‖ ^ 2) =
                fun xy => ‖(hermiteFun n β xy.1 : ℂ)‖ ^ 2 * ‖(hermiteFun n α xy.2 : ℂ)‖ ^ 2 := by
              ext xy; rw [norm_mul, mul_pow]
            rw [heq]
            exact ((memLp_two_iff_integrable_sq_norm hb2.aestronglyMeasurable).mp hb2).mul_prod
              ((memLp_two_iff_integrable_sq_norm ha2.aestronglyMeasurable).mp ha2)
          exact (memLp_two_iff_integrable_sq_norm hm).mpr hsq
        exact (hβα2.integrable_mul hK2).congr (.of_forall fun xy => by
          dsimp only [Pi.mul_apply]; ring)
      rw [integral_prod _ hxy_int, MeasureTheory.L2.inner_def]
      simp only [Function.uncurry_apply_pair]
      have hcongr_k : (fun x : Fin n → ℝ =>
          ∫ y : Fin n → ℝ, (hermiteFun n β x : ℂ) * K x y * (hermiteFun n α y : ℂ)) =
          fun x => (hermiteFun n β x : ℂ) * k α x := by
        ext x
        dsimp only [k]
        rw [← integral_const_mul]
        refine integral_congr_ae (.of_forall fun y => ?_)
        ring
      rw [hcongr_k]
      refine integral_congr_ae ?_
      filter_upwards [hermiteFunLp_coeFn one_ne_zero β, (hk_mem α).coeFn_toLp] with x hxβ hxk
      rw [hxβ, hxk, hermiteFunScaled_one, RCLike.inner_apply, Complex.conj_ofReal, mul_comm]
    exact hL_eq.trans hR_eq
  let b := hermiteBasis n 1 one_ne_zero
  have hb (α : Fin n → ℕ) : b α = hermiteFunLp n 1 α :=
    congrFun (coe_hermiteBasis n 1 one_ne_zero) α
  have hT_norm_sq (α : Fin n → ℕ) :
      ‖T (hermiteFunLp n 1 α)‖ ^ 2 = ∫ x : Fin n → ℝ, ‖k α x‖ ^ 2 := by
    have hparseval (φ : L2Rn n) : ‖φ‖ ^ 2 = ∑' β : Fin n → ℕ, ‖⟪b β, φ⟫_ℂ‖ ^ 2 := by
      have hsp := b.repr.norm_map φ
      have hpos : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
      have hsum := lp.hasSum_norm hpos (b.repr φ)
      rw [hsp] at hsum
      have hcongr : (fun β => ‖b.repr φ β‖ ^ (2 : ℝ≥0∞).toReal) = fun β => ‖⟪b β, φ⟫_ℂ‖ ^ 2 := by
        ext β; simp [b.repr_apply_apply]
      rw [hcongr] at hsum
      have hnorm2 : ‖φ‖ ^ (2 : ℝ≥0∞).toReal = ‖φ‖ ^ 2 := by simp
      rw [hnorm2] at hsum
      exact hsum.tsum_eq.symm
    have h1 := hparseval (T (hermiteFunLp n 1 α))
    have h2 := hparseval ((hk_mem α).toLp (k α))
    have hts : (∑' β : Fin n → ℕ, ‖⟪b β, T (hermiteFunLp n 1 α)⟫_ℂ‖ ^ 2) =
        ∑' β : Fin n → ℕ, ‖⟪b β, (hk_mem α).toLp (k α)⟫_ℂ‖ ^ 2 := by
      refine tsum_congr fun β => ?_
      rw [hb, hinner_match α β]
    rw [h1, hts, ← h2, l2_norm_sq_eq_integral]
    refine integral_congr_ae ?_
    filter_upwards [(hk_mem α).coeFn_toLp] with x hx
    rw [hx]
  have hK_slice_parseval : ∀ᵐ x : Fin n → ℝ,
      ∫ y : Fin n → ℝ, ‖K x y‖ ^ 2 = ∑' α : Fin n → ℕ, ‖k α x‖ ^ 2 := by
    filter_upwards [hae_x_K] with x hx_K
    have hparseval (φ : L2Rn n) : ‖φ‖ ^ 2 = ∑' α : Fin n → ℕ, ‖⟪b α, φ⟫_ℂ‖ ^ 2 := by
      have hsp := b.repr.norm_map φ
      have hpos : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
      have hsum := lp.hasSum_norm hpos (b.repr φ)
      rw [hsp] at hsum
      have hcongr : (fun α => ‖b.repr φ α‖ ^ (2 : ℝ≥0∞).toReal) = fun α => ‖⟪b α, φ⟫_ℂ‖ ^ 2 := by
        ext α; simp [b.repr_apply_apply]
      rw [hcongr] at hsum
      have hnorm2 : ‖φ‖ ^ (2 : ℝ≥0∞).toReal = ‖φ‖ ^ 2 := by simp
      rw [hnorm2] at hsum
      exact hsum.tsum_eq.symm
    have h1 := hparseval (hx_K.toLp (K x))
    have hnorm_K : ‖hx_K.toLp (K x)‖ ^ 2 = ∫ y : Fin n → ℝ, ‖K x y‖ ^ 2 := by
      rw [l2_norm_sq_eq_integral]
      refine integral_congr_ae ?_
      filter_upwards [hx_K.coeFn_toLp] with y hy
      rw [hy]
    have hinner_k (α : Fin n → ℕ) : ⟪b α, hx_K.toLp (K x)⟫_ℂ = k α x := by
      rw [hb, MeasureTheory.L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hermiteFunLp_coeFn one_ne_zero α, hx_K.coeFn_toLp] with y hyα hyK
      rw [hyα, hyK, hermiteFunScaled_one, RCLike.inner_apply, Complex.conj_ofReal, mul_comm]
    rw [hnorm_K] at h1
    rw [h1]
    exact tsum_congr fun α => by rw [hinner_k α]
  have htonelli_enn :
      (∑' α : Fin n → ℕ, ‖T (hermiteFunLp n 1 α)‖ₑ ^ 2) =
        ENNReal.ofReal ((2 * Real.pi) ^ n * ∫ z : Fin n → ℂ, ‖g z‖ ^ 2) := by
    have heq_α (α : Fin n → ℕ) :
        ‖T (hermiteFunLp n 1 α)‖ₑ ^ 2 = ∫⁻ x : Fin n → ℝ, ‖k α x‖ₑ ^ 2 := by
      have hk_int : Integrable (fun x : Fin n → ℝ => ‖k α x‖ ^ 2) volume :=
        (memLp_two_iff_integrable_sq_norm (hk_mem α).aestronglyMeasurable).mp (hk_mem α)
      have h1 : ENNReal.ofReal (‖T (hermiteFunLp n 1 α)‖ ^ 2) =
          ENNReal.ofReal (∫ x : Fin n → ℝ, ‖k α x‖ ^ 2) := by rw [hT_norm_sq α]
      rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm] at h1
      rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ => sq_nonneg _)
        hk_int.aestronglyMeasurable, ENNReal.ofReal_toReal] at h1
      · refine h1.trans (lintegral_congr fun x => ?_)
        rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
      · have heq : (∫⁻ a : Fin n → ℝ, ENNReal.ofReal (‖k α a‖ ^ 2)) =
            ∫⁻ a : Fin n → ℝ, ‖‖k α a‖ ^ 2‖ₑ := lintegral_congr fun a => by
          rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (sq_nonneg _)]
        rw [heq]
        exact hk_int.hasFiniteIntegral.ne
    simp_rw [heq_α]
    rw [← lintegral_tsum fun α =>
      ((hk_mem α).aestronglyMeasurable.aemeasurable.eNorm.pow_const 2).congr
        (by filter_upwards with x; simp)]
    have hae_x_enn : (fun x : Fin n → ℝ => ∑' α : Fin n → ℕ, ‖k α x‖ₑ ^ 2) =ᵐ[volume]
        fun x : Fin n → ℝ => ∫⁻ y : Fin n → ℝ, ‖K x y‖ₑ ^ 2 := by
      filter_upwards [hae_x_K, hK_slice_parseval] with x hx_K hx_p
      have hKx_int : Integrable (fun y : Fin n → ℝ => ‖K x y‖ ^ 2) volume :=
        (memLp_two_iff_integrable_sq_norm hx_K.aestronglyMeasurable).mp hx_K
      have hsum_k : Summable (fun α : Fin n → ℕ => ‖k α x‖ ^ 2) := by
        have hpos : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
        have hs := (lp.hasSum_norm hpos (b.repr (hx_K.toLp (K x)))).summable
        have heq : (fun α => ‖b.repr (hx_K.toLp (K x)) α‖ ^ (2 : ℝ≥0∞).toReal) =
            fun α => ‖k α x‖ ^ 2 := by
          ext α
          rw [ENNReal.toReal_ofNat, Real.rpow_two, b.repr_apply_apply]
          have hinner_k : ⟪b α, hx_K.toLp (K x)⟫_ℂ = k α x := by
            rw [hb, MeasureTheory.L2.inner_def]
            refine integral_congr_ae ?_
            filter_upwards [hermiteFunLp_coeFn one_ne_zero α, hx_K.coeFn_toLp] with y hyα hyK
            rw [hyα, hyK, hermiteFunScaled_one, RCLike.inner_apply, Complex.conj_ofReal, mul_comm]
          rw [hinner_k]
        rwa [← heq]
      have he := hasSum_ofReal_of_nonneg (fun _ => sq_nonneg _) hsum_k.hasSum
      rw [← hx_p] at he
      have hcongr_k : (fun α => ENNReal.ofReal (‖k α x‖ ^ 2)) = fun α => ‖k α x‖ₑ ^ 2 := by
        ext α; rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
      rw [hcongr_k] at he
      rw [he.tsum_eq]
      rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ => sq_nonneg _)
        hKx_int.aestronglyMeasurable, ENNReal.ofReal_toReal]
      · refine lintegral_congr fun y => ?_
        rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
      · have heq : (∫⁻ y : Fin n → ℝ, ENNReal.ofReal (‖K x y‖ ^ 2)) =
            ∫⁻ y : Fin n → ℝ, ‖‖K x y‖ ^ 2‖ₑ := lintegral_congr fun y => by
          rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (sq_nonneg _)]
        rw [heq]
        exact hKx_int.hasFiniteIntegral.ne
    rw [lintegral_congr_ae hae_x_enn]
    have hK_tot := hK_norm_sq.2
    rw [← hK_tot]
    have hK_fin : Integrable (fun x : Fin n → ℝ => ∫ y : Fin n → ℝ, ‖K x y‖ ^ 2) volume :=
      K_sq_xy.integral_prod_left
    rw [integral_eq_lintegral_of_nonneg_ae
      (.of_forall fun x => integral_nonneg fun _ => sq_nonneg _) hK_fin.aestronglyMeasurable,
      ENNReal.ofReal_toReal]
    · refine lintegral_congr_ae ?_
      filter_upwards [hae_x_K] with x hx_K
      have hKx_int : Integrable (fun y : Fin n → ℝ => ‖K x y‖ ^ 2) volume :=
        (memLp_two_iff_integrable_sq_norm hx_K.aestronglyMeasurable).mp hx_K
      rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ => sq_nonneg _)
        hKx_int.aestronglyMeasurable, ENNReal.ofReal_toReal]
      · refine lintegral_congr fun y => ?_
        rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
      · have heq : (∫⁻ y : Fin n → ℝ, ENNReal.ofReal (‖K x y‖ ^ 2)) =
            ∫⁻ y : Fin n → ℝ, ‖‖K x y‖ ^ 2‖ₑ := lintegral_congr fun y => by
          rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (sq_nonneg _)]
        rw [heq]
        exact hKx_int.hasFiniteIntegral.ne
    · have heq : (∫⁻ x : Fin n → ℝ, ENNReal.ofReal (∫ y : Fin n → ℝ, ‖K x y‖ ^ 2)) =
          ∫⁻ x : Fin n → ℝ, ‖∫ y : Fin n → ℝ, ‖K x y‖ ^ 2‖ₑ := lintegral_congr fun x => by
        rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (integral_nonneg fun _ => sq_nonneg _)]
      rw [heq]
      exact hK_fin.hasFiniteIntegral.ne
  have hsum_T : IsHilbertSchmidt n T := by
    rw [isHilbertSchmidt_iff]
    have hne : ∑' α : Fin n → ℕ, ‖T (hermiteFunLp n 1 α)‖ₑ ^ 2 ≠ ⊤ := by
      rw [htonelli_enn]; exact ENNReal.ofReal_ne_top
    have hsum_r := ENNReal.summable_toReal hne
    refine hsum_r.congr fun α => ?_
    rw [ENNReal.toReal_pow, toReal_eNorm]
  refine ⟨hsum_T, ?_⟩
  have heq := hilbertSchmidtNormSq_eq_ennreal T hsum_T
  rw [htonelli_enn] at heq
  have h1 := congrArg ENNReal.toReal heq
  have hnn_lhs : 0 ≤ hilbertSchmidtNormSq n T := tsum_nonneg fun _ => sq_nonneg _
  have hnn_rhs : 0 ≤ (2 * Real.pi) ^ n * ∫ z : Fin n → ℂ, ‖g z‖ ^ 2 :=
    mul_nonneg (by positivity) (integral_nonneg fun _ => sq_nonneg _)
  simpa [ENNReal.toReal_ofReal hnn_lhs, ENNReal.toReal_ofReal hnn_rhs] using h1

private def conjNeg1D : ℂ ≃ₗᵢ[ℝ] ℂ where
  toFun z := -starRingEnd ℂ z
  invFun z := -starRingEnd ℂ z
  left_inv z := by simp
  right_inv z := by simp
  map_add' z w := by simp; ring
  map_smul' r z := by simp [Complex.real_smul]
  norm_map' z := by simp

private lemma measurePreserving_conjNeg (n : ℕ) :
    MeasurePreserving (fun z : Fin n → ℂ => fun j => -starRingEnd ℂ (z j)) volume volume :=
  MeasureTheory.volume_preserving_pi (fun _ : Fin n => conjNeg1D.measurePreserving)

/-- **Weyl Plancherel theorem**: for $g \in L^1(\mathbb{C}^n) \cap L^2(\mathbb{C}^n)$ and
$\lambda \neq 0$, $\pi_\lambda(g)$ is Hilbert–Schmidt with
$\|\pi_\lambda(g)\|_{\mathrm{HS}}^2 = (2\pi)^n |\lambda|^{-n} \int_{\mathbb{C}^n} |g(z)|^2\,dz$. -/
theorem weylTransform_plancherel {n : ℕ} {lam : ℝ} (hlam : lam ≠ 0) {g : (Fin n → ℂ) → ℂ}
    (hg_int : Integrable g (volume : Measure (Fin n → ℂ)))
    (hg_l2 : MemLp g 2 (volume : Measure (Fin n → ℂ))) :
    IsHilbertSchmidt n (weylTransform n lam g) ∧
      hilbertSchmidtNormSq n (weylTransform n lam g) =
        (2 * Real.pi) ^ n * |lam|⁻¹ ^ n * ∫ z : Fin n → ℂ, ‖g z‖ ^ 2 := by
  have hpos_case : ∀ {μ : ℝ}, 0 < μ → ∀ {h : (Fin n → ℂ) → ℂ},
      Integrable h volume → MemLp h 2 volume →
      IsHilbertSchmidt n (weylTransform n μ h) ∧
        hilbertSchmidtNormSq n (weylTransform n μ h) =
          (2 * Real.pi) ^ n * μ⁻¹ ^ n * ∫ z : Fin n → ℂ, ‖h z‖ ^ 2 := by
    intro μ hμ h hh_int hh_l2
    let U := dilationEquiv n hμ
    let s : ℝ := (Real.sqrt μ)⁻¹
    have hs : 0 < s := inv_pos.mpr (Real.sqrt_pos.mpr hμ)
    let h_sc : (Fin n → ℂ) → ℂ := fun w => ((μ⁻¹ : ℝ) ^ n : ℂ) * h (s • w)
    have hqmp : QuasiMeasurePreserving (fun w : Fin n → ℂ => s • w) volume volume := by
      refine ⟨(measurable_const_smul s).aemeasurable, ?_⟩
      rw [Measure.map_addHaar_smul volume hs.ne']
      exact Measure.AbsolutelyContinuous.smul_left .rfl _
    have hh_sc_int : Integrable h_sc volume :=
      ((integrable_comp_smul_iff volume h hs.ne').mpr hh_int).const_mul _
    have hh_sc_l2 : MemLp h_sc 2 volume := by
      have hm : AEStronglyMeasurable h_sc volume :=
        (hh_l2.aestronglyMeasurable.comp_quasiMeasurePreserving hqmp).const_mul _
      have hsq : Integrable (fun w : Fin n → ℂ => ‖h_sc w‖ ^ 2) volume := by
        have h1 : Integrable (fun z : Fin n → ℂ => ‖h z‖ ^ 2) volume :=
          (memLp_two_iff_integrable_sq_norm hh_l2.aestronglyMeasurable).mp hh_l2
        have h2 := ((integrable_comp_smul_iff volume (fun z => ‖h z‖ ^ 2) hs.ne').mpr h1).const_mul
          (μ⁻¹ ^ (2 * n))
        refine h2.congr (.of_forall fun w => ?_)
        dsimp only [h_sc]
        rw [norm_mul, mul_pow, norm_pow, Complex.norm_real,
          Real.norm_of_nonneg (inv_nonneg.mpr hμ.le), ← pow_mul, mul_comm n 2]
      exact (memLp_two_iff_integrable_sq_norm hm).mpr hsq
    have hconj : (U.symm.toContinuousLinearEquiv.toContinuousLinearMap).comp
          ((weylTransform n μ h).comp U.toContinuousLinearEquiv.toContinuousLinearMap) =
        weylTransform n 1 h_sc := by
      ext1 φ
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
      change U.symm (weylTransform n μ h (U φ)) = weylTransform n 1 h_sc φ
      rw [weylTransform_apply hh_int, weylTransform_apply hh_sc_int]
      have hint_z : Integrable (fun z : Fin n → ℂ =>
          h z • schrodingerRep n μ ⟨z, 0⟩ (U φ)) volume := by
        refine (hh_int.norm.mul_const ‖U φ‖).mono' ?_ (.of_forall fun z => ?_)
        · exact hh_int.aestronglyMeasurable.smul
            (continuous_schrodingerRep_z μ (U φ)).aestronglyMeasurable
        · rw [norm_smul]
          exact mul_le_mul_of_nonneg_left (schrodingerRep_norm_le μ ⟨z, 0⟩ (U φ)) (norm_nonneg _)
      have hcomm_clm :=
        U.symm.toContinuousLinearEquiv.toContinuousLinearMap.integral_comp_comm hint_z
      change (∫ z : Fin n → ℂ, U.symm (h z • schrodingerRep n μ ⟨z, 0⟩ (U φ))) =
        U.symm (∫ z : Fin n → ℂ, h z • schrodingerRep n μ ⟨z, 0⟩ (U φ)) at hcomm_clm
      rw [← hcomm_clm]
      have hrew : (∫ z : Fin n → ℂ, U.symm (h z • schrodingerRep n μ ⟨z, 0⟩ (U φ))) =
          ∫ z : Fin n → ℂ, h z • schrodingerRep n 1 ⟨(Real.sqrt μ) • z, 0⟩ φ := by
        refine integral_congr_ae (.of_forall fun z => ?_)
        dsimp only
        rw [map_smul]
        congr 1
        have hdil := dilationEquiv_schrodingerRep hμ z φ
        have hsz : (Real.sqrt μ) • z = fun j => (Real.sqrt μ : ℂ) * z j := by
          ext j; simp [Complex.real_smul]
        rwa [hsz]
      rw [hrew]
      have hcomp := Measure.integral_comp_smul_of_nonneg (μ := (volume : Measure (Fin n → ℂ)))
        (fun w : Fin n → ℂ => h_sc w • schrodingerRep n 1 ⟨w, 0⟩ φ) (Real.sqrt μ)
        (hR := Real.sqrt_nonneg μ)
      have hfin : Module.finrank ℝ (Fin n → ℂ) = 2 * n := by
        rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_fin,
          Complex.finrank_real_complex, smul_eq_mul]
        ring
      have hspow : (Real.sqrt μ) ^ (2 * n) = μ ^ n := by rw [pow_mul, Real.sq_sqrt hμ.le]
      rw [hfin, hspow] at hcomp
      have heq_f : (fun z : Fin n → ℂ => h z • schrodingerRep n 1 ⟨(Real.sqrt μ) • z, 0⟩ φ) =
          fun z : Fin n → ℂ => (μ ^ n : ℝ) • (h_sc ((Real.sqrt μ) • z) •
            schrodingerRep n 1 ⟨(Real.sqrt μ) • z, 0⟩ φ) := by
        funext z
        dsimp only [h_sc]
        have hs_mul : s * Real.sqrt μ = 1 := inv_mul_cancel₀ (Real.sqrt_pos.mpr hμ).ne'
        rw [smul_smul, hs_mul, one_smul, ← smul_assoc]
        congr 1
        rw [Complex.real_smul, ← mul_assoc, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
          ← mul_pow, mul_inv_cancel₀ hμ.ne', one_pow, Complex.ofReal_one, one_mul]
      rw [heq_f, integral_smul, hcomp, smul_smul, mul_inv_cancel₀ (pow_ne_zero n hμ.ne'), one_smul]
    have hunit := weylTransform_plancherel_unit hh_sc_int hh_sc_l2
    have hU := hilbertSchmidtNormSq_conj U.symm (T := weylTransform n 1 h_sc)
    have hconj_back :
        ((U.symm.symm.toContinuousLinearEquiv.toContinuousLinearMap).comp
          (((U.symm.toContinuousLinearEquiv.toContinuousLinearMap).comp
            ((weylTransform n μ h).comp U.toContinuousLinearEquiv.toContinuousLinearMap)).comp
              U.symm.toContinuousLinearEquiv.toContinuousLinearMap)) = weylTransform n μ h := by
      ext1 φ
      simp
    have hS : IsHilbertSchmidt n (weylTransform n μ h) ∧
        hilbertSchmidtNormSq n (weylTransform n μ h) =
          hilbertSchmidtNormSq n ((U.symm.toContinuousLinearEquiv.toContinuousLinearMap).comp
            ((weylTransform n μ h).comp U.toContinuousLinearEquiv.toContinuousLinearMap)) := by
      have hres := hU hunit.1
      change IsHilbertSchmidt n _ ∧ hilbertSchmidtNormSq n _ = _ at hres
      rw [← hconj, hconj_back] at hres
      exact hres
    refine ⟨hS.1, ?_⟩
    rw [hS.2, hconj, hunit.2]
    have hint_sc : ∫ w : Fin n → ℂ, ‖h_sc w‖ ^ 2 = μ⁻¹ ^ n * ∫ z : Fin n → ℂ, ‖h z‖ ^ 2 := by
      have hnorm : (fun w : Fin n → ℂ => ‖h_sc w‖ ^ 2) =
          fun w => (μ⁻¹ ^ (2 * n)) * ‖h (s • w)‖ ^ 2 := by
        ext w
        dsimp only [h_sc]
        rw [norm_mul, mul_pow, norm_pow, Complex.norm_real,
          Real.norm_of_nonneg (inv_nonneg.mpr hμ.le), ← pow_mul, mul_comm n 2]
      rw [hnorm, integral_const_mul]
      have hcomp := Measure.integral_comp_smul_of_nonneg (μ := (volume : Measure (Fin n → ℂ)))
        (fun z : Fin n → ℂ => ‖h z‖ ^ 2) s (hR := hs.le)
      have hfin : Module.finrank ℝ (Fin n → ℂ) = 2 * n := by
        rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_fin,
          Complex.finrank_real_complex, smul_eq_mul]
        ring
      have hspow : (s ^ Module.finrank ℝ (Fin n → ℂ))⁻¹ = μ ^ n := by
        rw [hfin, pow_mul]
        dsimp only [s]
        rw [inv_pow, Real.sq_sqrt hμ.le, inv_pow, inv_inv]
      rw [hcomp, smul_eq_mul, hspow, ← mul_assoc]
      congr 1
      rw [mul_comm 2 n, pow_mul, sq, mul_assoc, ← mul_pow, inv_mul_cancel₀ hμ.ne', one_pow, mul_one]
    rw [hint_sc]
    ring
  rcases lt_or_gt_of_ne hlam with hneg | hpos
  · let eConj : (Fin n → ℂ) ≃ᵐ (Fin n → ℂ) :=
      { toFun := fun z j => -starRingEnd ℂ (z j)
        invFun := fun z j => -starRingEnd ℂ (z j)
        left_inv := fun z => by ext j; simp
        right_inv := fun z => by ext j; simp
        measurable_toFun := measurable_pi_iff.mpr fun j =>
          (continuous_neg.comp continuous_conj).measurable.comp (measurable_pi_apply j)
        measurable_invFun := measurable_pi_iff.mpr fun j =>
          (continuous_neg.comp continuous_conj).measurable.comp (measurable_pi_apply j) }
    have hmp : MeasurePreserving eConj volume volume :=
      ⟨eConj.measurable, (measurePreserving_conjNeg n).map_eq⟩
    let g_neg : (Fin n → ℂ) → ℂ := fun z => g (eConj z)
    have hg_neg_int : Integrable g_neg volume :=
      (hmp.integrable_comp_emb eConj.measurableEmbedding).mpr hg_int
    have hg_neg_l2 : MemLp g_neg 2 volume := hg_l2.comp_measurePreserving hmp
    have hW : weylTransform n lam g = weylTransform n (-lam) g_neg := by
      ext1 φ
      rw [weylTransform_apply hg_int, weylTransform_apply hg_neg_int]
      conv_rhs => rw [← hmp.integral_comp']
      refine integral_congr_ae (.of_forall fun z => ?_)
      have hinv : eConj (eConj z) = z := eConj.left_inv z
      dsimp only [g_neg]
      rw [hinv]
      congr 1
      refine Lp.ext ?_
      filter_upwards [schrodingerRep_coeFn (-lam) ⟨eConj z, 0⟩ φ,
        schrodingerRep_coeFn lam ⟨z, 0⟩ φ] with x hx1 hx2
      rw [hx1, hx2, schrodingerApply_eq, schrodingerApply_eq]
      simp only [eConj, Equiv.coe_fn_mk, MeasurableEquiv.coe_mk,
        Complex.neg_re, Complex.conj_re, Complex.neg_im, Complex.conj_im, neg_neg,
        Complex.ofReal_neg]
      congr 2
      have hs1 : ∑ j : Fin n, -((z j).re : ℂ) * (x j : ℂ) =
          -(∑ j : Fin n, ((z j).re : ℂ) * (x j : ℂ)) := by
        simp [Finset.sum_neg_distrib, neg_mul]
      have hs2 : ∑ j : Fin n, -((z j).re : ℂ) * ((z j).im : ℂ) =
          -(∑ j : Fin n, ((z j).re : ℂ) * ((z j).im : ℂ)) := by
        simp [Finset.sum_neg_distrib, neg_mul]
      push_cast
      rw [hs1, hs2]
      ring
    have hres := hpos_case (neg_pos.mpr hneg) hg_neg_int hg_neg_l2
    rw [← hW] at hres
    refine ⟨hres.1, ?_⟩
    rw [hres.2, abs_of_neg hneg]
    congr 1
    exact hmp.integral_comp' (g := fun z : Fin n → ℂ => ‖g z‖ ^ 2)
  · have hres := hpos_case hpos hg_int hg_l2
    rwa [abs_of_pos hpos]

end Papers.thangavelu_hardys_theorem_heisenberg_group_2001

end
