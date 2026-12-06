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
public import Papers.thangavelu_hardys_theorem_heisenberg_group_2001.Defs
public import Papers.thangavelu_hardys_theorem_heisenberg_group_2001.HermiteFunctions

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic.Linter.Style
import Papers.thangavelu_hardys_theorem_heisenberg_group_2001.ClassicalHardy

/-!
# Schrödinger Representation Identities, Coherent States, and $L^2$-Dilation

This module develops structural properties of the Schrödinger representations $\pi_\lambda$,
the Weyl transform $\pi_\lambda(g)$, and the $L^2(\mathbb{R}^n)$ dilation unitary $D_\lambda$:

* `schrodingerRep_inner`, `schrodingerRep_isometry`, `schrodingerRep_z_s`,
  `inner_weylTransform`: unitarity and adjoint/matrix-element identities for $\pi_\lambda$ and
  $\pi_\lambda(g)$.
* `inner_hermite_coherent`, `inner_coherent_hermite`, `inner_vacuum_coherent`,
  `coherent_total`: Hermite coefficients of the coherent states $\pi_1(w, 0)\Phi_0$ and their
  totality in $L^2(\mathbb{R}^n)$.
* `dilationEquiv`, `dilationEquiv_hermite`, `dilationEquiv_schrodingerRep`,
  `isHilbertSchmidt_conj`: the unitary dilation
  $D_\lambda\varphi(x) = \lambda^{n/4}\varphi(\lambda^{1/2}x)$ reducing $\lambda > 0$ to
  $\lambda = 1$, and unitary invariance of the Hilbert–Schmidt class.
-/

public section

noncomputable section

open MeasureTheory Complex Real Set Filter Topology
open scoped ENNReal FourierTransform InnerProductSpace ComplexInnerProductSpace

namespace Papers.thangavelu_hardys_theorem_heisenberg_group_2001

/-! ### 1. Unitary Properties of $\pi_\lambda$ and Weyl Transform Matrix Elements -/

private lemma schrodingerApply_eq {n : ℕ} (lam : ℝ) (p : HeisenbergGroup n)
    (φ : (Fin n → ℝ) → ℂ) (x : Fin n → ℝ) :
    schrodingerApply lam p φ x =
      Complex.exp (Complex.I * (lam : ℂ) *
        ((p.s + (∑ j : Fin n, (p.z j).re * x j) +
          (∑ j : Fin n, (p.z j).re * (p.z j).im) / 2 : ℝ) : ℂ)) *
        φ (x + fun j => (p.z j).im) := rfl

private lemma heisenbergNormSq_eq {n : ℕ} (z : Fin n → ℂ) :
    heisenbergNormSq z = ∑ j : Fin n, ‖z j‖ ^ 2 := rfl

lemma schrodingerRep_inner {n : ℕ} (lam : ℝ) (p : HeisenbergGroup n) (φ ψ : L2Rn n) :
    ⟪schrodingerRep n lam p φ, ψ⟫_ℂ = ⟪φ, schrodingerRep n lam p⁻¹ ψ⟫_ℂ := by
  rw [MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def]
  let v : Fin n → ℝ := fun j => (p.z j).im
  have hL : (fun x : Fin n → ℝ => ⟪(schrodingerRep n lam p φ) x, ψ x⟫_ℂ) =ᵐ[volume]
      fun x => (starRingEnd ℂ (schrodingerApply lam p (fun y => φ y) x)) * ψ x := by
    filter_upwards [schrodingerRep_coeFn lam p φ] with x hx
    rw [hx, RCLike.inner_apply, mul_comm]
  have hR_raw : (fun x : Fin n → ℝ => ⟪φ x, (schrodingerRep n lam p⁻¹ ψ) x⟫_ℂ) =ᵐ[volume]
      fun x => starRingEnd ℂ (φ x) * schrodingerApply lam p⁻¹ (fun y => ψ y) x := by
    filter_upwards [schrodingerRep_coeFn lam p⁻¹ ψ] with x hx
    rw [hx, RCLike.inner_apply, mul_comm]
  have hR_comp :
      (fun x : Fin n → ℝ => starRingEnd ℂ (φ (x + v)) *
          schrodingerApply lam p⁻¹ (fun y => ψ y) (x + v)) =ᵐ[volume]
        fun x => (starRingEnd ℂ (schrodingerApply lam p (fun y => φ y) x)) * ψ x := by
    refine .of_forall fun x => ?_
    dsimp only
    rw [schrodingerApply_eq, schrodingerApply_eq]
    dsimp only [v]
    have hs : p⁻¹.s = -p.s := rfl
    have hre (j : Fin n) : (p⁻¹.z j).re = -(p.z j).re := rfl
    have hjim (j : Fin n) : (p⁻¹.z j).im = -(p.z j).im := rfl
    simp_rw [hs, hre, hjim]
    have hv_sub : x + (fun j => (p.z j).im) + (fun j => -(p.z j).im) = x := by
      ext j; simp
    have hexp_r : -(p.s + (∑ j : Fin n, (p.z j).re * x j) +
          (∑ j : Fin n, (p.z j).re * (p.z j).im) / 2) =
        -p.s + (∑ j : Fin n, -(p.z j).re * (x j + (p.z j).im)) +
          (∑ j : Fin n, -(p.z j).re * -(p.z j).im) / 2 := by
      have hs1 : ∑ j : Fin n, -(p.z j).re * (x j + (p.z j).im) =
          -(∑ j : Fin n, (p.z j).re * x j) - ∑ j : Fin n, (p.z j).re * (p.z j).im := by
        simp_rw [neg_mul, mul_add, Finset.sum_neg_distrib, Finset.sum_add_distrib]; ring
      have hs2 : ∑ j : Fin n, -(p.z j).re * -(p.z j).im =
          ∑ j : Fin n, (p.z j).re * (p.z j).im := by
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [hs1, hs2]
      ring
    rw [hv_sub, map_mul, ← Complex.exp_conj]
    have hconj : starRingEnd ℂ (Complex.I * (lam : ℂ) *
          ((p.s + (∑ j : Fin n, (p.z j).re * x j) +
            (∑ j : Fin n, (p.z j).re * (p.z j).im) / 2 : ℝ) : ℂ)) =
        Complex.I * (lam : ℂ) *
          ((-p.s + (∑ j : Fin n, -(p.z j).re * (x j + (p.z j).im)) +
            (∑ j : Fin n, -(p.z j).re * -(p.z j).im) / 2 : ℝ) : ℂ) := by
      simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
      rw [neg_mul, neg_mul, ← mul_neg, ← Complex.ofReal_neg, hexp_r]
    rw [hconj]
    simp only [Pi.add_apply]
    ring
  rw [integral_congr_ae hL, integral_congr_ae hR_raw]
  rw [← integral_add_right_eq_self (fun y : Fin n → ℝ =>
    starRingEnd ℂ (φ y) * schrodingerApply lam p⁻¹ (fun z => ψ z) y) v]
  exact (integral_congr_ae hR_comp).symm

lemma schrodingerRep_isometry {n : ℕ} (lam : ℝ) (p : HeisenbergGroup n) (φ ψ : L2Rn n) :
    ⟪schrodingerRep n lam p φ, schrodingerRep n lam p ψ⟫_ℂ = ⟪φ, ψ⟫_ℂ := by
  rw [schrodingerRep_inner, ← ContinuousLinearMap.comp_apply, ← schrodingerRep_mul,
    inv_mul_cancel, schrodingerRep_one, ContinuousLinearMap.id_apply]

lemma schrodingerRep_z_s {n : ℕ} (lam : ℝ) (z : Fin n → ℂ) (s : ℝ) :
    schrodingerRep n lam ⟨z, s⟩ =
      Complex.exp (Complex.I * ((lam * s : ℝ) : ℂ)) • schrodingerRep n lam ⟨z, 0⟩ := by
  ext1 φ
  refine Lp.ext ?_
  rw [smul_apply]
  have h1 := schrodingerRep_coeFn lam ⟨z, s⟩ φ
  have h2 := schrodingerRep_coeFn lam ⟨z, 0⟩ φ
  have h3 := Lp.coeFn_smul (Complex.exp (Complex.I * ((lam * s : ℝ) : ℂ)))
    (schrodingerRep n lam ⟨z, 0⟩ φ)
  filter_upwards [h1, h2, h3] with x hx1 hx2 hx3
  rw [hx1, hx3, Pi.smul_apply, smul_eq_mul, hx2, schrodingerApply_eq, schrodingerApply_eq]
  rw [← mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  ring

lemma inner_weylTransform {n : ℕ} {lam : ℝ} {g : (Fin n → ℂ) → ℂ}
    (hg : Integrable g (volume : Measure (Fin n → ℂ))) (φ ψ : L2Rn n) :
    ⟪φ, weylTransform n lam g ψ⟫_ℂ =
      ∫ z : Fin n → ℂ, g z * ⟪φ, schrodingerRep n lam ⟨z, 0⟩ ψ⟫_ℂ := by
  rw [weylTransform_apply hg ψ]
  have hint : Integrable (fun z : Fin n → ℂ => g z • schrodingerRep n lam ⟨z, 0⟩ ψ) volume := by
    refine (hg.norm.mul_const ‖ψ‖).mono' ?_ (.of_forall fun z => ?_)
    · exact hg.aestronglyMeasurable.smul
        (continuous_schrodingerRep_z lam ψ).aestronglyMeasurable
    · rw [norm_smul]
      exact mul_le_mul_of_nonneg_left (schrodingerRep_norm_le lam ⟨z, 0⟩ ψ) (norm_nonneg _)
  change (innerSL ℂ φ) (∫ z : Fin n → ℂ, g z • schrodingerRep n lam ⟨z, 0⟩ ψ) = _
  rw [← (innerSL ℂ φ).integral_comp_comm hint]
  refine integral_congr_ae (.of_forall fun z => ?_)
  simp [innerSL_apply_apply]

/-! ### 2. Coherent State Matrix Elements and Totality -/

private lemma coherent1D_integral (w : ℂ) : ∀ k : ℕ,
    ∫ x : ℝ, Complex.exp (Complex.I * ((w.re * x + w.re * w.im / 2 : ℝ) : ℂ)) *
        (hermiteFun1D 0 (x + w.im) : ℂ) * (hermiteFun1D k x : ℂ) =
      Complex.exp (-((‖w‖ ^ 2 / 4 : ℝ) : ℂ)) *
        (Complex.I * w / (Real.sqrt 2 : ℂ)) ^ k / (Real.sqrt (k.factorial : ℝ) : ℂ) := by
  intro k
  induction k with
  | zero =>
    let u : ℝ := w.re
    let v : ℝ := w.im
    have h0 (t : ℝ) : hermiteFun1D 0 t =
        (Real.sqrt (Real.sqrt Real.pi))⁻¹ * Real.exp (-(t ^ 2 / 2)) := by
      rw [hermiteFun1D_def]
      simp [Polynomial.hermite_zero]
    have hfun : (fun x : ℝ => Complex.exp (Complex.I * ((u * x + u * v / 2 : ℝ) : ℂ)) *
          (hermiteFun1D 0 (x + v) : ℂ) * (hermiteFun1D 0 x : ℂ)) =
        fun x : ℝ => ((Real.sqrt Real.pi : ℂ)⁻¹) *
          Complex.exp ((-1 : ℂ) * (x : ℂ) ^ 2 + (Complex.I * (u : ℂ) - (v : ℂ)) * (x : ℂ) +
            (-((v : ℂ) ^ 2 / 2) + Complex.I * ((u : ℂ) * (v : ℂ) / 2))) := by
      ext x
      rw [h0 (x + v), h0 x]
      push_cast
      have hsq : (Real.sqrt (Real.sqrt Real.pi) : ℂ) ^ 2 = (Real.sqrt Real.pi : ℂ) := by
        exact_mod_cast Real.sq_sqrt (Real.sqrt_nonneg _)
      have hs_ne : (Real.sqrt (Real.sqrt Real.pi) : ℂ) ≠ 0 := by
        exact_mod_cast Real.sqrt_ne_zero'.mpr (Real.sqrt_pos.mpr Real.pi_pos)
      calc Complex.exp (Complex.I * ((u : ℂ) * (x : ℂ) + (u : ℂ) * (v : ℂ) / 2)) *
            ((Real.sqrt (Real.sqrt Real.pi) : ℂ)⁻¹ *
              Complex.exp (-(((x : ℂ) + (v : ℂ)) ^ 2 / 2))) *
            ((Real.sqrt (Real.sqrt Real.pi) : ℂ)⁻¹ *
              Complex.exp (-((x : ℂ) ^ 2 / 2)))
          = ((Real.sqrt (Real.sqrt Real.pi) : ℂ) ^ 2)⁻¹ *
              (Complex.exp (Complex.I * ((u : ℂ) * (x : ℂ) + (u : ℂ) * (v : ℂ) / 2)) *
                Complex.exp (-(((x : ℂ) + (v : ℂ)) ^ 2 / 2)) *
                Complex.exp (-((x : ℂ) ^ 2 / 2))) := by
              field_simp [hs_ne]
        _ = (Real.sqrt Real.pi : ℂ)⁻¹ *
              Complex.exp ((-1 : ℂ) * (x : ℂ) ^ 2 + (Complex.I * (u : ℂ) - (v : ℂ)) * (x : ℂ) +
                (-((v : ℂ) ^ 2 / 2) + Complex.I * ((u : ℂ) * (v : ℂ) / 2))) := by
              rw [hsq, ← Complex.exp_add, ← Complex.exp_add]
              congr 2
              ring
    rw [hfun, integral_const_mul, integral_cexp_quadratic (b := (-1 : ℂ)) (by norm_num)
      (Complex.I * (u : ℂ) - (v : ℂ))
      (-((v : ℂ) ^ 2 / 2) + Complex.I * ((u : ℂ) * (v : ℂ) / 2))]
    have hpi : ((Real.pi : ℂ) / -(-1 : ℂ)) ^ (1 / 2 : ℂ) = (Real.sqrt Real.pi : ℂ) := by
      rw [neg_neg, div_one, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
        ← Complex.ofReal_cpow Real.pi_pos.le, ← Real.sqrt_eq_rpow]
    have hpi_ne : (Real.sqrt Real.pi : ℂ) ≠ 0 := by
      exact_mod_cast Real.sqrt_ne_zero'.mpr Real.pi_pos
    have hexp : -((v : ℂ) ^ 2 / 2) + Complex.I * ((u : ℂ) * (v : ℂ) / 2) -
        (Complex.I * (u : ℂ) - (v : ℂ)) ^ 2 / (4 * (-1 : ℂ)) = -((‖w‖ ^ 2 / 4 : ℝ) : ℂ) := by
      have hnw : ‖w‖ ^ 2 = u ^ 2 + v ^ 2 := by
        dsimp only [u, v]
        rw [Complex.sq_norm, Complex.normSq_apply, sq, sq]
      rw [hnw]
      push_cast
      have hI : Complex.I ^ 2 = -1 := Complex.I_sq
      linear_combination ((u : ℂ) ^ 2 / 4) * hI
    rw [hpi, hexp]
    simp only [Nat.factorial_zero, Nat.cast_one, Real.sqrt_one, Complex.ofReal_one, pow_zero,
      mul_one, div_one]
    rw [← mul_assoc, inv_mul_cancel₀ hpi_ne, one_mul]
  | succ k ih =>
    let u : ℝ := w.re
    let v : ℝ := w.im
    let ψ : ℝ → ℂ := fun x =>
      Complex.exp (Complex.I * ((u * x + u * v / 2 : ℝ) : ℂ)) * (hermiteFun1D 0 (x + v) : ℂ)
    have hψ_cont : Continuous ψ := by
      dsimp only [ψ]
      exact Continuous.mul (by fun_prop)
        (continuous_ofReal.comp
          ((continuous_hermiteFun1D 0).comp (continuous_id.add continuous_const)))
    have hψ_eq (x : ℝ) : ψ x = (Real.sqrt (Real.sqrt Real.pi) : ℂ)⁻¹ *
        Complex.exp (-((x + v) ^ 2 / 2 : ℂ) + Complex.I * ((u * x + u * v / 2 : ℝ) : ℂ)) := by
      dsimp only [ψ]
      rw [hermiteFun1D_def]
      simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_ofNat,
        Nat.factorial_zero, Nat.cast_one, one_mul, Polynomial.hermite_zero, map_one, mul_one,
        Complex.ofReal_inv, Complex.ofReal_exp, Complex.ofReal_neg, Complex.ofReal_pow]
      rw [mul_left_comm, ← Complex.exp_add]
      congr 2; ring
    have hψ_mem : MemLp ψ 2 volume := by
      refine (memLp_two_iff_integrable_sq_norm hψ_cont.aestronglyMeasurable).mpr ?_
      have h0 : Integrable (fun x : ℝ => (Real.sqrt (Real.sqrt Real.pi))⁻¹ ^ 2 *
          Real.exp (-(x + v) ^ 2)) volume := by
        have hmp := (measurePreserving_add_right volume v).integrable_comp_of_integrable
          (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1))
        exact (hmp.congr (.of_forall fun _ => by
          dsimp only [Function.comp_def]; ring_nf)).const_mul _
      refine h0.congr (.of_forall fun x => ?_)
      dsimp only
      rw [hψ_eq x, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        mul_pow, Complex.norm_exp, ← Real.exp_nat_mul]
      congr 2
      have hre : (-(((x : ℂ) + (v : ℂ)) ^ 2 / 2) +
          Complex.I * ((u * x + u * v / 2 : ℝ) : ℂ)).re = -((x + v) ^ 2 / 2) := by
        have heq : -(((x : ℂ) + (v : ℂ)) ^ 2 / 2) = ((-((x + v) ^ 2 / 2) : ℝ) : ℂ) := by
          push_cast; ring
        rw [Complex.add_re, heq, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
          Complex.ofReal_re, Complex.ofReal_im]
        ring
      rw [hre]; push_cast; ring
    have hxψ_mem : MemLp (fun x : ℝ => (x : ℂ) * ψ x) 2 volume := by
      have hcont : Continuous (fun x : ℝ => (x : ℂ) * ψ x) :=
        continuous_ofReal.mul hψ_cont
      refine (memLp_two_iff_integrable_sq_norm hcont.aestronglyMeasurable).mpr ?_
      let c0 : ℝ := (Real.sqrt (Real.sqrt Real.pi))⁻¹ ^ 2
      have h0 : Integrable (fun x : ℝ => c0 * (2 * ((x + v) ^ 2 * Real.exp (-(x + v) ^ 2)) +
          2 * v ^ 2 * Real.exp (-(x + v) ^ 2))) volume := by
        have hpow : Integrable (fun y : ℝ => y ^ (2 : ℝ) * Real.exp (-1 * y ^ 2)) volume :=
          integrable_rpow_mul_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1) (by norm_num)
        have hmp1 := (measurePreserving_add_right volume v).integrable_comp_of_integrable hpow
        have h1 : Integrable (fun x : ℝ => (x + v) ^ 2 * Real.exp (-(x + v) ^ 2)) volume :=
          hmp1.congr (.of_forall fun _ => by simp)
        have hmp2 := (measurePreserving_add_right volume v).integrable_comp_of_integrable
          (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1))
        have h2 : Integrable (fun x : ℝ => Real.exp (-(x + v) ^ 2)) volume :=
          hmp2.congr (.of_forall fun _ => by simp)
        exact ((h1.const_mul 2).add (h2.const_mul (2 * v ^ 2))).const_mul c0
      refine h0.mono' (hcont.aestronglyMeasurable.norm.pow 2) (.of_forall fun x => ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _), norm_mul, Complex.norm_real, Real.norm_eq_abs,
        mul_pow, sq_abs, hψ_eq x, norm_mul, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Complex.norm_exp, ← Real.exp_nat_mul]
      have hre : (-(((x : ℂ) + (v : ℂ)) ^ 2 / 2) +
          Complex.I * ((u * x + u * v / 2 : ℝ) : ℂ)).re = -((x + v) ^ 2 / 2) := by
        have heq : -(((x : ℂ) + (v : ℂ)) ^ 2 / 2) = ((-((x + v) ^ 2 / 2) : ℝ) : ℂ) := by
          push_cast; ring
        rw [Complex.add_re, heq, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
          Complex.ofReal_re, Complex.ofReal_im]
        ring
      rw [hre]
      have hsq_le : x ^ 2 ≤ 2 * (x + v) ^ 2 + 2 * v ^ 2 := by nlinarith [sq_nonneg (x + 2 * v)]
      have hexp_eq : Real.exp (((2 : ℕ) : ℝ) * -((x + v) ^ 2 / 2)) = Real.exp (-(x + v) ^ 2) := by
        push_cast; ring
      rw [hexp_eq]
      calc x ^ 2 * (c0 * Real.exp (-(x + v) ^ 2))
          ≤ (2 * (x + v) ^ 2 + 2 * v ^ 2) * (c0 * Real.exp (-(x + v) ^ 2)) := by gcongr
        _ = c0 * (2 * ((x + v) ^ 2 * Real.exp (-(x + v) ^ 2)) +
              2 * v ^ 2 * Real.exp (-(x + v) ^ 2)) := by ring
    have hψ_deriv (x : ℝ) :
        HasDerivAt ψ ((Complex.I * (u : ℂ) - ((x : ℂ) + (v : ℂ))) * ψ x) x := by
      have heq_fn : ψ = fun t : ℝ => (Real.sqrt (Real.sqrt Real.pi) : ℂ)⁻¹ *
          Complex.exp (-((t + v) ^ 2 / 2 : ℂ) + Complex.I * ((u * t + u * v / 2 : ℝ) : ℂ)) :=
        funext hψ_eq
      rw [heq_fn]
      have hlin : HasDerivAt (fun t : ℝ => -((t + v) ^ 2 / 2 : ℂ) +
            Complex.I * ((u * t + u * v / 2 : ℝ) : ℂ))
          (Complex.I * (u : ℂ) - ((x : ℂ) + (v : ℂ))) x := by
        have h1 : HasDerivAt (fun t : ℝ => (((t + v : ℝ) : ℂ))) 1 x := by
          simpa using ((hasDerivAt_id x).add_const v).ofReal_comp
        have h2 : HasDerivAt (fun t : ℝ => -(((t + v : ℝ) : ℂ) ^ 2 / 2))
            (-((x : ℂ) + (v : ℂ))) x :=
          ((h1.pow 2).div_const 2).neg.congr_deriv (by push_cast; ring)
        have h3 : HasDerivAt (fun t : ℝ => Complex.I * ((u * t + u * v / 2 : ℝ) : ℂ))
            (Complex.I * (u : ℂ)) x := by
          have hl : HasDerivAt (fun t : ℝ => ((u * t + u * v / 2 : ℝ) : ℂ)) (u : ℂ) x := by
            simpa using (((hasDerivAt_id x).const_mul u).add_const (u * v / 2)).ofReal_comp
          exact hl.const_mul Complex.I
        have heq2 : (fun t : ℝ => -(((t + v : ℝ) : ℂ) ^ 2 / 2) +
              Complex.I * ((u * t + u * v / 2 : ℝ) : ℂ)) =
            fun t : ℝ => -((t + v) ^ 2 / 2 : ℂ) + Complex.I * ((u * t + u * v / 2 : ℝ) : ℂ) := by
          ext t; push_cast; rfl
        rw [← heq2]
        refine (h2.fun_add h3).congr_deriv ?_
        ring
      have hce := (hlin.cexp.const_mul (Real.sqrt (Real.sqrt Real.pi) : ℂ)⁻¹)
      refine hce.congr_deriv ?_
      rw [← heq_fn, hψ_eq x]; ring
    have hh_diff : Differentiable ℝ (hermiteFun1D k) := by
      have heq : hermiteFun1D k = fun x : ℝ =>
          (Real.sqrt ((k.factorial : ℝ) * Real.sqrt Real.pi))⁻¹ *
            ((Polynomial.hermite k).map (Int.castRingHom ℝ)).eval (Real.sqrt 2 * x) *
            Real.exp (-(x ^ 2 / 2)) := by
        ext x; rw [hermiteFun1D_def, Polynomial.aeval_def, Polynomial.eval_map]; rfl
      rw [heq]
      have hpoly_diff : ∀ p : Polynomial ℝ, Differentiable ℝ (fun y : ℝ => p.eval y) := by
        intro p
        induction p using Polynomial.induction_on with
        | C a => simp [differentiable_const]
        | add p q hp hq =>
          intro y
          simpa [Polynomial.eval_add] using (hp y).fun_add (hq y)
        | monomial n a _ =>
          have hm : (fun y : ℝ => (Polynomial.C a * Polynomial.X ^ (n + 1)).eval y) =
              fun y => a * y ^ (n + 1) := by
            ext y; simp [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
              Polynomial.eval_X]
          rw [hm]
          exact (differentiable_pow (n + 1)).const_mul a
      have hp : Differentiable ℝ (fun x : ℝ =>
          ((Polynomial.hermite k).map (Int.castRingHom ℝ)).eval (Real.sqrt 2 * x)) :=
        (hpoly_diff _).comp (differentiable_id.const_mul _)
      exact (differentiable_const _ |>.mul hp).mul (by fun_prop)
    have hψ'_mem : MemLp (fun x : ℝ => (Complex.I * (u : ℂ) - ((x : ℂ) + (v : ℂ))) * ψ x)
        2 volume := by
      have heq : (fun x : ℝ => (Complex.I * (u : ℂ) - ((x : ℂ) + (v : ℂ))) * ψ x) =
          fun x => (Complex.I * (u : ℂ) - (v : ℂ)) • ψ x - (x : ℂ) * ψ x := by
        ext x; rw [smul_eq_mul]; ring
      rw [heq]
      exact (hψ_mem.const_smul (Complex.I * (u : ℂ) - (v : ℂ))).sub hxψ_mem
    have h_uv_int : Integrable (fun x : ℝ => (hermiteFun1D k x : ℂ) * ψ x) volume :=
      (hermiteFun1D_memLp k).integrable_mul hψ_mem
    have h_xuv_int : Integrable (fun x : ℝ => (hermiteFun1D k x : ℂ) * ((x : ℂ) * ψ x))
        volume :=
      (hermiteFun1D_memLp k).integrable_mul hxψ_mem
    have h_uv'_int : Integrable (fun x : ℝ =>
        (hermiteFun1D k x : ℂ) * ((Complex.I * (u : ℂ) - ((x : ℂ) + (v : ℂ))) * ψ x)) volume :=
      (hermiteFun1D_memLp k).integrable_mul hψ'_mem
    have h_u'v_int : Integrable (fun x : ℝ => ((deriv (hermiteFun1D k) x : ℝ) : ℂ) * ψ x)
        volume := by
      have heq : (fun x : ℝ => ((deriv (hermiteFun1D k) x : ℝ) : ℂ) * ψ x) =
          fun x => (hermiteFun1D k x : ℂ) * ((x : ℂ) * ψ x) -
            (Real.sqrt (2 * (k + 1 : ℝ)) : ℂ) * ((hermiteFun1D (k + 1) x : ℂ) * ψ x) := by
        ext x
        have hr := congrArg (fun r : ℝ => (r : ℂ)) (hermiteFun1D_raising k x)
        push_cast at hr
        linear_combination (-ψ x) * hr
      rw [heq]
      exact h_xuv_int.sub
        (Integrable.const_mul ((hermiteFun1D_memLp (k + 1)).integrable_mul hψ_mem) _)
    have hibp := integral_mul_deriv_eq_deriv_mul_of_integrable
      (fun x _ => (hh_diff x).hasDerivAt.ofReal_comp) (fun x _ => hψ_deriv x)
      h_uv'_int h_u'v_int h_uv_int
    have hraise_int :
        (Real.sqrt (2 * (k + 1 : ℝ)) : ℂ) *
            ∫ x : ℝ, ψ x * (hermiteFun1D (k + 1) x : ℂ) =
          ∫ x : ℝ, ((x : ℂ) * (hermiteFun1D k x : ℂ) -
              ((deriv (hermiteFun1D k) x : ℝ) : ℂ)) * ψ x := by
      rw [← integral_const_mul]
      refine integral_congr_ae (.of_forall fun x => ?_)
      dsimp only
      have hr := congrArg (fun r : ℝ => (r : ℂ)) (hermiteFun1D_raising k x)
      push_cast at hr
      rw [mul_comm (ψ x), ← mul_assoc, hr]
    have hsub_int : ∫ x : ℝ, ((x : ℂ) * (hermiteFun1D k x : ℂ) -
          ((deriv (hermiteFun1D k) x : ℝ) : ℂ)) * ψ x =
        ∫ x : ℝ, (hermiteFun1D k x : ℂ) * ((x : ℂ) * ψ x) +
          (hermiteFun1D k x : ℂ) * ((Complex.I * (u : ℂ) - ((x : ℂ) + (v : ℂ))) * ψ x) := by
      have heq : (fun x : ℝ => ((x : ℂ) * (hermiteFun1D k x : ℂ) -
            ((deriv (hermiteFun1D k) x : ℝ) : ℂ)) * ψ x) =
          fun x => (hermiteFun1D k x : ℂ) * ((x : ℂ) * ψ x) -
            ((deriv (hermiteFun1D k) x : ℝ) : ℂ) * ψ x := by ext x; ring
      have hibp' : -∫ x : ℝ, ((deriv (hermiteFun1D k) x : ℝ) : ℂ) * ψ x =
          ∫ x : ℝ, (hermiteFun1D k x : ℂ) * ((Complex.I * (u : ℂ) - ((x : ℂ) + (v : ℂ))) * ψ x) :=
        by rw [hibp]
      rw [heq, integral_sub h_xuv_int h_u'v_int, sub_eq_add_neg, hibp',
        ← integral_add h_xuv_int h_uv'_int]
    have hsimp : ∫ x : ℝ, (hermiteFun1D k x : ℂ) * ((x : ℂ) * ψ x) +
          (hermiteFun1D k x : ℂ) * ((Complex.I * (u : ℂ) - ((x : ℂ) + (v : ℂ))) * ψ x) =
        (Complex.I * w) * ∫ x : ℝ, ψ x * (hermiteFun1D k x : ℂ) := by
      have heq : (fun x : ℝ => (hermiteFun1D k x : ℂ) * ((x : ℂ) * ψ x) +
            (hermiteFun1D k x : ℂ) * ((Complex.I * (u : ℂ) - ((x : ℂ) + (v : ℂ))) * ψ x)) =
          fun x => (Complex.I * w) * (ψ x * (hermiteFun1D k x : ℂ)) := by
        ext x
        have hw : w = (u : ℂ) + (v : ℂ) * Complex.I := (Complex.re_add_im w).symm
        rw [hw]
        have hI : Complex.I ^ 2 = -1 := Complex.I_sq
        linear_combination (-(hermiteFun1D k x : ℂ) * ψ x * v) * hI
      rw [heq, integral_const_mul]
    have hstep : (Real.sqrt (2 * (k + 1 : ℝ)) : ℂ) *
        ∫ x : ℝ, ψ x * (hermiteFun1D (k + 1) x : ℂ) =
        (Complex.I * w) * ∫ x : ℝ, ψ x * (hermiteFun1D k x : ℂ) :=
      hraise_int.trans (hsub_int.trans hsimp)
    have hsqrt_ne : (Real.sqrt (2 * (k + 1 : ℝ)) : ℂ) ≠ 0 := by
      exact_mod_cast Real.sqrt_ne_zero'.mpr (by positivity)
    have h_lhs : ∫ x : ℝ, Complex.exp (Complex.I * ((w.re * x + w.re * w.im / 2 : ℝ) : ℂ)) *
          (hermiteFun1D 0 (x + w.im) : ℂ) * (hermiteFun1D (k + 1) x : ℂ) =
        ∫ x : ℝ, ψ x * (hermiteFun1D (k + 1) x : ℂ) := rfl
    rw [h_lhs]
    rw [mul_comm] at hstep
    have hdiv := eq_div_of_mul_eq hsqrt_ne hstep
    rw [hdiv, show ∫ x : ℝ, ψ x * (hermiteFun1D k x : ℂ) =
      ∫ x : ℝ, Complex.exp (Complex.I * ((w.re * x + w.re * w.im / 2 : ℝ) : ℂ)) *
        (hermiteFun1D 0 (x + w.im) : ℂ) * (hermiteFun1D k x : ℂ) from rfl, ih]
    have hs2 : Real.sqrt (2 * (k + 1 : ℝ)) = Real.sqrt 2 * Real.sqrt (k + 1 : ℝ) :=
      Real.sqrt_mul (by norm_num) _
    have hfac : Real.sqrt ((k + 1).factorial : ℝ) =
        Real.sqrt (k + 1 : ℝ) * Real.sqrt (k.factorial : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg _), Nat.cast_add,
        Nat.cast_one]
    have hs2_ne : (Real.sqrt 2 : ℂ) ≠ 0 := by exact_mod_cast Real.sqrt_ne_zero'.mpr (by norm_num)
    have hsk1_ne : (Real.sqrt (k + 1 : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast Real.sqrt_ne_zero'.mpr (by positivity)
    have hskf_ne : (Real.sqrt (k.factorial : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr (Nat.factorial_pos k))
    rw [hs2, hfac]
    push_cast
    rw [pow_succ, div_pow, div_pow]
    field_simp [hs2_ne, hsk1_ne, hskf_ne]
    ring

lemma inner_hermite_coherent {n : ℕ} (w : Fin n → ℂ) (α : Fin n → ℕ) :
    ⟪hermiteFunLp n 1 α, schrodingerRep n 1 ⟨w, 0⟩ (hermiteFunLp n 1 0)⟫_ℂ =
      Complex.exp (-((heisenbergNormSq w / 4 : ℝ) : ℂ)) *
        ∏ j : Fin n, (Complex.I * w j / (Real.sqrt 2 : ℂ)) ^ (α j) /
          (Real.sqrt ((α j).factorial : ℝ) : ℂ) := by
  rw [MeasureTheory.L2.inner_def]
  have hcongr : (fun x : Fin n → ℝ =>
      ⟪(hermiteFunLp n 1 α) x, (schrodingerRep n 1 ⟨w, 0⟩ (hermiteFunLp n 1 0)) x⟫_ℂ) =ᵐ[volume]
      fun x : Fin n → ℝ => ∏ j : Fin n,
        (Complex.exp (Complex.I * (((w j).re * x j + (w j).re * (w j).im / 2 : ℝ) : ℂ)) *
          (hermiteFun1D 0 (x j + (w j).im) : ℂ) * (hermiteFun1D (α j) (x j) : ℂ)) := by
    have hshift : MeasurePreserving (fun x : Fin n → ℝ => x + fun j => (w j).im) volume volume :=
      measurePreserving_add_right volume _
    have h0v : (fun x : Fin n → ℝ =>
        (hermiteFunLp n 1 0 : (Fin n → ℝ) → ℂ) (x + fun j => (w j).im)) =ᵐ[volume]
        fun x : Fin n → ℝ => (hermiteFunScaled n 1 0 (x + fun j => (w j).im) : ℂ) :=
      hshift.quasiMeasurePreserving.ae_eq_comp (hermiteFunLp_coeFn one_ne_zero 0)
    filter_upwards [hermiteFunLp_coeFn one_ne_zero α,
      schrodingerRep_coeFn 1 ⟨w, 0⟩ (hermiteFunLp n 1 0), h0v] with x hxα hxs hx0
    rw [hxα, hxs, RCLike.inner_apply, schrodingerApply_eq]
    have h0x : (hermiteFunLp n 1 0) (x + fun j => (w j).im) =
        (hermiteFunScaled n 1 0 (x + fun j => (w j).im) : ℂ) := hx0
    rw [h0x, hermiteFunScaled_one, hermiteFunScaled_one, hermiteFun_def, hermiteFun_def,
      Complex.conj_ofReal]
    simp only [Pi.zero_apply, Pi.add_apply]
    push_cast
    have hexp_real : (0 : ℝ) + ∑ j : Fin n, (w j).re * x j +
          (∑ j : Fin n, (w j).re * (w j).im) / 2 =
        ∑ j : Fin n, ((w j).re * x j + (w j).re * (w j).im / 2) := by
      rw [zero_add, Finset.sum_div, ← Finset.sum_add_distrib]
    have hexp : Complex.exp (Complex.I * (1 : ℂ) *
          ((0 + ∑ j : Fin n, (w j).re * x j +
            (∑ j : Fin n, (w j).re * (w j).im) / 2 : ℝ) : ℂ)) =
        ∏ j : Fin n,
          Complex.exp (Complex.I * (((w j).re * x j + (w j).re * (w j).im / 2 : ℝ) : ℂ)) := by
      rw [← Complex.exp_sum]
      congr 1
      have hexp_c := congrArg (fun r : ℝ => Complex.I * (r : ℂ)) hexp_real
      push_cast at hexp_c ⊢
      rw [mul_one, hexp_c, Finset.mul_sum]
    have hexp' : Complex.exp (Complex.I * 1 *
          (0 + ∑ x_1 : Fin n, ((w x_1).re : ℂ) * (x x_1 : ℂ) +
            (∑ x : Fin n, ((w x).re : ℂ) * ((w x).im : ℂ)) / 2)) =
        ∏ j : Fin n, Complex.exp (Complex.I * (((w j).re : ℂ) * (x j : ℂ) +
          ((w j).re : ℂ) * ((w j).im : ℂ) / 2)) := by
      simpa using hexp
    rw [hexp', ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  rw [integral_congr_ae hcongr,
    integral_fintype_prod_volume_eq_prod (fun j t =>
      Complex.exp (Complex.I * (((w j).re * t + (w j).re * (w j).im / 2 : ℝ) : ℂ)) *
        (hermiteFun1D 0 (t + (w j).im) : ℂ) * (hermiteFun1D (α j) t : ℂ))]
  simp_rw [coherent1D_integral]
  have hexp_w : ∑ j : Fin n, -((‖w j‖ ^ 2 / 4 : ℝ) : ℂ) =
      -((heisenbergNormSq w / 4 : ℝ) : ℂ) := by
    rw [heisenbergNormSq_eq]
    push_cast
    rw [Finset.sum_neg_distrib, ← Finset.sum_div]
  rw [Finset.prod_div_distrib, Finset.prod_mul_distrib, ← Complex.exp_sum, hexp_w,
    div_eq_mul_inv, mul_assoc, ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
  simp_rw [← div_eq_mul_inv]

lemma inner_coherent_hermite {n : ℕ} (w : Fin n → ℂ) (α : Fin n → ℕ) :
    ⟪schrodingerRep n 1 ⟨w, 0⟩ (hermiteFunLp n 1 0), hermiteFunLp n 1 α⟫_ℂ =
      Complex.exp (-((heisenbergNormSq w / 4 : ℝ) : ℂ)) *
        ∏ j : Fin n, (-Complex.I * starRingEnd ℂ (w j) / (Real.sqrt 2 : ℂ)) ^ (α j) /
          (Real.sqrt ((α j).factorial : ℝ) : ℂ) := by
  rw [← inner_conj_symm, inner_hermite_coherent, map_mul, ← Complex.exp_conj, map_prod]
  simp only [map_neg, map_div₀, Complex.conj_ofReal, map_pow, map_mul, Complex.conj_I, neg_mul]

lemma inner_vacuum_coherent {n : ℕ} (w : Fin n → ℂ) (s : ℝ) :
    ⟪hermiteFunLp n 1 0, schrodingerRep n 1 ⟨w, s⟩ (hermiteFunLp n 1 0)⟫_ℂ =
      Complex.exp (Complex.I * (s : ℂ)) * Complex.exp (-((heisenbergNormSq w / 4 : ℝ) : ℂ)) := by
  rw [schrodingerRep_z_s, smul_apply, inner_smul_right, inner_hermite_coherent w 0]
  simp

lemma coherent_total {n : ℕ} (χ : L2Rn n)
    (hχ : ∀ u : Fin n → ℝ,
      ⟪schrodingerRep n 1 ⟨fun j => (u j : ℂ), 0⟩ (hermiteFunLp n 1 0), χ⟫_ℂ = 0) :
    χ = 0 := by
  let c0 : ℂ := ((Real.sqrt (Real.sqrt Real.pi))⁻¹ : ℂ) ^ n
  have hc0_ne : c0 ≠ 0 := by
    refine pow_ne_zero _ ?_
    exact_mod_cast inv_ne_zero (Real.sqrt_ne_zero'.mpr (Real.sqrt_pos.mpr Real.pi_pos))
  let h : (Fin n → ℝ) → ℂ := fun x =>
    Complex.exp (-((∑ j : Fin n, (x j) ^ 2 / 2 : ℝ) : ℂ)) * (χ : (Fin n → ℝ) → ℂ) x
  have hh_meas : AEStronglyMeasurable h volume :=
    (by fun_prop : Continuous fun x : Fin n → ℝ =>
      Complex.exp (-((∑ j : Fin n, (x j) ^ 2 / 2 : ℝ) : ℂ))).aestronglyMeasurable.mul
      (Lp.aestronglyMeasurable χ)
  have hg_l2 : MemLp (fun x : Fin n → ℝ =>
      Complex.exp (-((∑ j : Fin n, (x j) ^ 2 / 2 : ℝ) : ℂ))) 2 volume := by
    refine (memLp_two_iff_integrable_sq_norm (by fun_prop : Continuous fun x : Fin n → ℝ =>
      Complex.exp (-((∑ j : Fin n, (x j) ^ 2 / 2 : ℝ) : ℂ))).aestronglyMeasurable).mpr ?_
    have hprod : Integrable (fun x : Fin n → ℝ => ∏ j : Fin n, Real.exp (-(x j) ^ 2)) volume :=
      Integrable.fintype_prod (f := fun (_ : Fin n) (t : ℝ) => Real.exp (-t ^ 2)) fun _ => by
        simpa using integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1)
    refine hprod.congr (.of_forall fun x => ?_)
    dsimp only
    rw [Complex.norm_exp, ← Real.exp_nat_mul, ← Real.exp_sum]
    congr 1
    have hre : (-((∑ j : Fin n, (x j) ^ 2 / 2 : ℝ) : ℂ)).re = -∑ j : Fin n, (x j) ^ 2 / 2 := by
      norm_cast
    rw [hre, ← Finset.sum_neg_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by push_cast; ring
  have hh_int : Integrable h volume := hg_l2.integrable_mul (Lp.memLp χ)
  have hh_l2 : MemLp h 2 volume := by
    refine (memLp_two_iff_integrable_sq_norm hh_meas).mpr ?_
    have h2 : Integrable (fun x : Fin n → ℝ => ‖χ x‖ ^ 2) volume :=
      (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable χ)).mp (Lp.memLp χ)
    refine h2.mono' (hh_meas.norm.pow 2) (.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    dsimp only [h]
    rw [norm_mul, mul_pow, Complex.norm_exp]
    have hexp_le : Real.exp (-((∑ j : Fin n, (x j) ^ 2 / 2 : ℝ) : ℂ)).re ≤ 1 := by
      have hre : (-((∑ j : Fin n, (x j) ^ 2 / 2 : ℝ) : ℂ)).re = -∑ j : Fin n, (x j) ^ 2 / 2 := by
        norm_cast
      rw [hre, Real.exp_le_one_iff]
      exact neg_nonpos.mpr (Finset.sum_nonneg fun _ _ => by positivity)
    calc Real.exp (-((∑ j : Fin n, (x j) ^ 2 / 2 : ℝ) : ℂ)).re ^ 2 * ‖χ x‖ ^ 2
        ≤ 1 ^ 2 * ‖χ x‖ ^ 2 := by gcongr
      _ = ‖χ x‖ ^ 2 := by ring
  let eLp : (Fin n → ℝ) ≃ᵐ EuclideanSpace ℝ (Fin n) := MeasurableEquiv.toLp 2 (Fin n → ℝ)
  have hmpLp : MeasurePreserving eLp volume volume :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin n)).symm
  let hE : EuclideanSpace ℝ (Fin n) → ℂ := fun y => h (eLp.symm y)
  have hhE_int : Integrable hE volume :=
    (hmpLp.symm.integrable_comp_emb eLp.symm.measurableEmbedding).mpr hh_int
  have hhE_l2 : MemLp hE 2 volume := hh_l2.comp_measurePreserving hmpLp.symm
  have hhE_fourier (ξE : EuclideanSpace ℝ (Fin n)) : 𝓕 hE ξE = 0 := by
    let u : Fin n → ℝ := fun j => 2 * Real.pi * ξE j
    have hu := hχ u
    rw [MeasureTheory.L2.inner_def] at hu
    have hcongr : (fun x : Fin n → ℝ =>
        ⟪(schrodingerRep n 1 ⟨fun j => (u j : ℂ), 0⟩ (hermiteFunLp n 1 0)) x, χ x⟫_ℂ) =ᵐ[volume]
        fun x : Fin n → ℝ =>
          c0 * (Complex.exp (-Complex.I * ((∑ j : Fin n, u j * x j : ℝ) : ℂ)) * h x) := by
      filter_upwards [schrodingerRep_coeFn 1 ⟨fun j => (u j : ℂ), 0⟩ (hermiteFunLp n 1 0),
        hermiteFunLp_coeFn one_ne_zero 0] with x hxs hx0
      rw [hxs, RCLike.inner_apply, schrodingerApply_eq]
      have hx_add : x + (fun _ : Fin n => (0 : ℝ)) = x := by ext j; simp
      have hre' (j : Fin n) : ((u j : ℂ)).re = u j := rfl
      have him' (j : Fin n) : ((u j : ℂ)).im = 0 := rfl
      simp_rw [hre', him', hx_add]
      rw [hx0, hermiteFunScaled_one, hermiteFun_def]
      have h0j (j : Fin n) : hermiteFun1D 0 (x j) =
          (Real.sqrt (Real.sqrt Real.pi))⁻¹ * Real.exp (-((x j) ^ 2 / 2)) := by
        rw [hermiteFun1D_def]; simp [Polynomial.hermite_zero]
      simp_rw [Pi.zero_apply, h0j, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin, ← Real.exp_sum, Finset.sum_neg_distrib]
      rw [map_mul, ← Complex.exp_conj]
      have hconj : starRingEnd ℂ (Complex.I * ((1 : ℝ) : ℂ) *
            ((0 + ∑ j : Fin n, u j * x j + (∑ j : Fin n, u j * 0) / 2 : ℝ) : ℂ)) =
          -Complex.I * ((∑ j : Fin n, u j * x j : ℝ) : ℂ) := by
        simp only [mul_zero, Finset.sum_const_zero, zero_div, add_zero, zero_add,
          Complex.ofReal_one, mul_one, map_mul, Complex.conj_I, Complex.conj_ofReal]
      rw [hconj, Complex.conj_ofReal]
      dsimp only [c0, h]
      push_cast
      ring
    have heq : ∫ x : Fin n → ℝ,
        c0 * (Complex.exp (-Complex.I * ((∑ j : Fin n, u j * x j : ℝ) : ℂ)) * h x) =
        c0 * 𝓕 hE ξE := by
      rw [integral_const_mul, ← hmpLp.symm.integral_comp', Real.fourier_eq']
      congr 1
      refine integral_congr_ae (.of_forall fun y => ?_)
      dsimp only [hE]
      rw [smul_eq_mul]
      congr 2
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
      have hsum_swap : ∑ j : Fin n, (eLp.symm y) j * u j =
          2 * Real.pi * ∑ j : Fin n, ξE.ofLp j * y.ofLp j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        dsimp only [u]; change y.ofLp j * (2 * Real.pi * ξE.ofLp j) = _
        ring
      have hsum_comm : ∑ j : Fin n, u j * (eLp.symm y) j =
          ∑ j : Fin n, (eLp.symm y) j * u j :=
        Finset.sum_congr rfl fun j _ => mul_comm _ _
      rw [hsum_comm, hsum_swap]
      push_cast; ring
    rw [integral_congr_ae hcongr, heq] at hu
    exact (mul_eq_zero.mp hu).resolve_left hc0_ne
  have hhE_zero := ae_eq_zero_of_integrable_of_memLp_of_fourier_eq_zero hhE_int hhE_l2 hhE_fourier
  have hh_zero : h =ᵐ[volume] 0 := by
    have hcomp := hmpLp.quasiMeasurePreserving.ae_eq_comp hhE_zero
    filter_upwards [hcomp] with x hx
    simpa [hE] using hx
  refine Lp.ext ?_
  filter_upwards [hh_zero, Lp.coeFn_zero ℂ 2 (volume : Measure (Fin n → ℝ))] with x hx hx0
  have hexp_ne : Complex.exp (-((∑ j : Fin n, (x j) ^ 2 / 2 : ℝ) : ℂ)) ≠ 0 :=
    Complex.exp_ne_zero _
  rw [hx0]
  exact (mul_eq_zero.mp hx).resolve_left hexp_ne

/-! ### 3. Unitary $L^2$-Dilation and Hilbert–Schmidt Invariance -/

private lemma qmp_smul {n : ℕ} {s : ℝ} (hs : s ≠ 0) :
    QuasiMeasurePreserving (fun x : Fin n → ℝ => s • x) volume volume := by
  refine ⟨(measurable_const_smul s).aemeasurable, ?_⟩
  rw [Measure.map_addHaar_smul volume hs]
  exact Measure.AbsolutelyContinuous.smul_left .rfl _

private lemma l2_norm_sq_eq_integral_norm_sq {n : ℕ} (φ : L2Rn n) :
    ‖φ‖ ^ 2 = ∫ x : Fin n → ℝ, ‖φ x‖ ^ 2 := by
  have h1 : ((‖φ‖ ^ 2 : ℝ) : ℂ) = ⟪φ, φ⟫_ℂ := by
    rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
  have h2 : ⟪φ, φ⟫_ℂ = ∫ x : Fin n → ℝ, ((‖φ x‖ ^ 2 : ℝ) : ℂ) := by
    rw [MeasureTheory.L2.inner_def]
    refine integral_congr_ae (.of_forall fun x => ?_)
    dsimp only
    rw [RCLike.inner_apply, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have h3 : ∫ x : Fin n → ℝ, ((‖φ x‖ ^ 2 : ℝ) : ℂ) = ((∫ x : Fin n → ℝ, ‖φ x‖ ^ 2 : ℝ) : ℂ) :=
    integral_ofReal
  exact_mod_cast h1.trans (h2.trans h3)

private lemma dilation_memLp {n : ℕ} {s : ℝ} (hs : 0 < s) (φ : L2Rn n) :
    MemLp (fun x : Fin n → ℝ => ((Real.sqrt s) ^ n : ℂ) * φ (s • x)) 2 volume := by
  have hmp : QuasiMeasurePreserving (fun x : Fin n → ℝ => s • x) volume volume := qmp_smul hs.ne'
  have hmeas : AEStronglyMeasurable (fun x : Fin n → ℝ => φ (s • x)) volume :=
    (Lp.aestronglyMeasurable φ).comp_quasiMeasurePreserving hmp
  refine (memLp_two_iff_integrable_sq_norm (hmeas.const_mul _)).mpr ?_
  have h2 : Integrable (fun x : Fin n → ℝ => ‖φ x‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable φ)).mp (Lp.memLp φ)
  have hsm : Integrable (fun x : Fin n → ℝ => ‖φ (s • x)‖ ^ 2) volume := by
    have hcomp : Integrable (fun x : Fin n → ℝ => ‖φ x‖ ^ 2)
        (Measure.map (fun x : Fin n → ℝ => s • x) volume) := by
      rw [Measure.map_addHaar_smul volume hs.ne']
      exact h2.smul_measure ENNReal.ofReal_ne_top
    have hm_meas : AEStronglyMeasurable (fun x : Fin n → ℝ => ‖φ x‖ ^ 2)
        (Measure.map (fun x : Fin n → ℝ => s • x) volume) := by
      rw [Measure.map_addHaar_smul volume hs.ne']
      exact ((Lp.aestronglyMeasurable φ).norm.pow 2).mono_ac
        (Measure.AbsolutelyContinuous.smul_left .rfl _)
    exact (integrable_map_measure hm_meas (measurable_const_smul s).aemeasurable).mp hcomp
  refine (hsm.const_mul ((Real.sqrt s) ^ (2 * n))).congr (.of_forall fun x => ?_)
  dsimp only
  rw [norm_mul, mul_pow, norm_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity),
    ← pow_mul, mul_comm n 2]

private def dilationLinearIsometry (n : ℕ) {s : ℝ} (hs : 0 < s) : L2Rn n →ₗᵢ[ℂ] L2Rn n where
  toFun φ := (dilation_memLp hs φ).toLp _
  map_add' φ ψ := by
    refine Lp.ext ?_
    have hmp := qmp_smul (n := n) hs.ne'
    have hadd_s := hmp.ae_eq_comp (Lp.coeFn_add φ ψ)
    filter_upwards [(dilation_memLp hs (φ + ψ)).coeFn_toLp, (dilation_memLp hs φ).coeFn_toLp,
      (dilation_memLp hs ψ).coeFn_toLp,
      Lp.coeFn_add ((dilation_memLp hs φ).toLp _) ((dilation_memLp hs ψ).toLp _), hadd_s]
      with x hx1 hx2 hx3 hx4 hx5
    rw [hx1, hx4, Pi.add_apply, hx2, hx3]
    have h5 : (φ + ψ) (s • x) = φ (s • x) + ψ (s • x) := hx5
    rw [h5, mul_add]
  map_smul' c φ := by
    refine Lp.ext ?_
    rw [RingHom.id_apply]
    have hmp := qmp_smul (n := n) hs.ne'
    have hsmul_s := hmp.ae_eq_comp (Lp.coeFn_smul c φ)
    filter_upwards [(dilation_memLp hs (c • φ)).coeFn_toLp, (dilation_memLp hs φ).coeFn_toLp,
      Lp.coeFn_smul c ((dilation_memLp hs φ).toLp _), hsmul_s] with x hx1 hx2 hx3 hx4
    rw [hx1, hx3, Pi.smul_apply, smul_eq_mul, hx2]
    have h4 : (c • φ) (s • x) = c • φ (s • x) := hx4
    rw [h4, smul_eq_mul]
    ring
  norm_map' φ := by
    have hsq : ‖(dilation_memLp hs φ).toLp _‖ ^ 2 = ‖φ‖ ^ 2 := by
      rw [l2_norm_sq_eq_integral_norm_sq, l2_norm_sq_eq_integral_norm_sq]
      have hcongr : (fun x : Fin n → ℝ => ‖((dilation_memLp hs φ).toLp _) x‖ ^ 2) =ᵐ[volume]
          fun x => (s ^ n) * ‖φ (s • x)‖ ^ 2 := by
        filter_upwards [(dilation_memLp hs φ).coeFn_toLp] with x hx
        rw [hx, norm_mul, mul_pow, norm_pow, Complex.norm_real,
          Real.norm_of_nonneg (by positivity), ← pow_mul, mul_comm n 2, pow_mul, Real.sq_sqrt hs.le]
      rw [integral_congr_ae hcongr, integral_const_mul]
      have hcomp := Measure.integral_comp_smul_of_nonneg (μ := (volume : Measure (Fin n → ℝ)))
        (fun x : Fin n → ℝ => ‖φ x‖ ^ 2) s (hR := hs.le)
      rw [hcomp, Module.finrank_pi, Fintype.card_fin, smul_eq_mul, ← mul_assoc,
        mul_inv_cancel₀ (pow_ne_zero n hs.ne'), one_mul]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Unitary dilation equivalence on $L^2(\mathbb{R}^n)$ sending $\varphi(x)$ to
$|\lambda|^{n/4} \varphi(\sqrt{\lambda} x)$ for $\lambda > 0$. -/
@[nolint defsWithUnderscore]
def dilationEquiv (n : ℕ) {lam : ℝ} (hlam : 0 < lam) : L2Rn n ≃ₗᵢ[ℂ] L2Rn n :=
  let s : ℝ := Real.sqrt lam
  have hs : 0 < s := Real.sqrt_pos.mpr hlam
  let f := dilationLinearIsometry n hs
  let g := dilationLinearIsometry n (inv_pos.mpr hs)
  { toLinearEquiv :=
      { toFun := f
        invFun := g
        left_inv := fun φ => by
          refine Lp.ext ?_
          have hmp := qmp_smul (n := n) (inv_ne_zero hs.ne')
          have hfg := hmp.ae_eq_comp (dilation_memLp hs φ).coeFn_toLp
          filter_upwards [(dilation_memLp (inv_pos.mpr hs) (f φ)).coeFn_toLp, hfg]
            with x hx1 hx2
          have h2 : (f φ) (s⁻¹ • x) = ((Real.sqrt s) ^ n : ℂ) * φ (s • (s⁻¹ • x)) := hx2
          change ((dilation_memLp (inv_pos.mpr hs) (f φ)).toLp _) x = _
          rw [hx1, h2, smul_inv_smul₀ hs.ne']
          have hsq : ((Real.sqrt s⁻¹) ^ n : ℂ) * ((Real.sqrt s) ^ n : ℂ) = 1 := by
            rw [← mul_pow, ← Complex.ofReal_mul, ← Real.sqrt_mul (inv_nonneg.mpr hs.le),
              inv_mul_cancel₀ hs.ne', Real.sqrt_one, Complex.ofReal_one, one_pow]
          rw [← mul_assoc, hsq, one_mul]
        right_inv := fun φ => by
          refine Lp.ext ?_
          have hmp := qmp_smul (n := n) hs.ne'
          have hgf := hmp.ae_eq_comp (dilation_memLp (inv_pos.mpr hs) φ).coeFn_toLp
          filter_upwards [(dilation_memLp hs (g φ)).coeFn_toLp, hgf] with x hx1 hx2
          have h2 : (g φ) (s • x) = ((Real.sqrt s⁻¹) ^ n : ℂ) * φ (s⁻¹ • (s • x)) := hx2
          change ((dilation_memLp hs (g φ)).toLp _) x = _
          rw [hx1, h2, inv_smul_smul₀ hs.ne']
          have hsq : ((Real.sqrt s) ^ n : ℂ) * ((Real.sqrt s⁻¹) ^ n : ℂ) = 1 := by
            rw [← mul_pow, ← Complex.ofReal_mul, ← Real.sqrt_mul hs.le, mul_inv_cancel₀ hs.ne',
              Real.sqrt_one, Complex.ofReal_one, one_pow]
          rw [← mul_assoc, hsq, one_mul]
        map_add' := f.map_add
        map_smul' := f.map_smul }
    norm_map' := f.norm_map }

lemma dilationEquiv_hermite {n : ℕ} {lam : ℝ} (hlam : 0 < lam) (α : Fin n → ℕ) :
    dilationEquiv n hlam (hermiteFunLp n 1 α) = hermiteFunLp n lam α := by
  refine Lp.ext ?_
  have hs : 0 < Real.sqrt lam := Real.sqrt_pos.mpr hlam
  have hmp := qmp_smul (n := n) hs.ne'
  have h1 := hmp.ae_eq_comp (hermiteFunLp_coeFn one_ne_zero α)
  filter_upwards [(dilation_memLp hs (hermiteFunLp n 1 α)).coeFn_toLp,
    hermiteFunLp_coeFn hlam.ne' α, h1] with x hxD hxL hx1
  have hxD' : (dilationEquiv n hlam (hermiteFunLp n 1 α)) x =
      ((Real.sqrt (Real.sqrt lam)) ^ n : ℂ) * (hermiteFunLp n 1 α) (Real.sqrt lam • x) := hxD
  have h1' : (hermiteFunLp n 1 α) (Real.sqrt lam • x) =
      (hermiteFunScaled n 1 α (Real.sqrt lam • x) : ℂ) := hx1
  rw [hxD', hxL, h1', hermiteFunScaled_one, hermiteFunScaled_def, abs_of_pos hlam]
  push_cast
  rfl

lemma dilationEquiv_schrodingerRep {n : ℕ} {lam : ℝ} (hlam : 0 < lam)
    (z : Fin n → ℂ) (φ : L2Rn n) :
    (dilationEquiv n hlam).symm (schrodingerRep n lam ⟨z, 0⟩ (dilationEquiv n hlam φ)) =
      schrodingerRep n 1 ⟨fun j => (Real.sqrt lam : ℂ) * z j, 0⟩ φ := by
  refine Lp.ext ?_
  let s : ℝ := Real.sqrt lam
  have hs : 0 < s := Real.sqrt_pos.mpr hlam
  have hmp_inv := qmp_smul (n := n) (inv_ne_zero hs.ne')
  let v : Fin n → ℝ := fun j => (z j).im
  have hmp_v : QuasiMeasurePreserving (fun x : Fin n → ℝ => x + v) volume volume :=
    (measurePreserving_add_right volume v).quasiMeasurePreserving
  have h1 := hmp_inv.ae_eq_comp (schrodingerRep_coeFn lam ⟨z, 0⟩ (dilationEquiv n hlam φ))
  have h2 := hmp_inv.ae_eq_comp (hmp_v.ae_eq_comp (dilation_memLp hs φ).coeFn_toLp)
  filter_upwards [(dilation_memLp (inv_pos.mpr hs)
      (schrodingerRep n lam ⟨z, 0⟩ (dilationEquiv n hlam φ))).coeFn_toLp,
    schrodingerRep_coeFn 1 ⟨fun j => (s : ℂ) * z j, 0⟩ φ, h1, h2] with x hxL hxR hx1 hx2
  have hxL' : ((dilationEquiv n hlam).symm
        (schrodingerRep n lam ⟨z, 0⟩ (dilationEquiv n hlam φ))) x =
      ((Real.sqrt s⁻¹) ^ n : ℂ) *
        (schrodingerRep n lam ⟨z, 0⟩ (dilationEquiv n hlam φ)) (s⁻¹ • x) := hxL
  have hx1' : (schrodingerRep n lam ⟨z, 0⟩ (dilationEquiv n hlam φ)) (s⁻¹ • x) =
      schrodingerApply lam ⟨z, 0⟩ (fun y => (dilationEquiv n hlam φ) y) (s⁻¹ • x) := hx1
  have hx2' : (dilationEquiv n hlam φ) (s⁻¹ • x + v) =
      ((Real.sqrt s) ^ n : ℂ) * φ (s • (s⁻¹ • x + v)) := hx2
  rw [hxL', hx1', hxR, schrodingerApply_eq, schrodingerApply_eq]
  change ((Real.sqrt s⁻¹) ^ n : ℂ) *
      (Complex.exp (Complex.I * (lam : ℂ) *
          ((0 + ∑ j : Fin n, (z j).re * (s⁻¹ * x j) +
            (∑ j : Fin n, (z j).re * (z j).im) / 2 : ℝ) : ℂ)) *
        (dilationEquiv n hlam φ) (s⁻¹ • x + v)) =
    Complex.exp (Complex.I * (1 : ℂ) *
        ((0 + ∑ j : Fin n, ((s : ℂ) * z j).re * x j +
          (∑ j : Fin n, ((s : ℂ) * z j).re * ((s : ℂ) * z j).im) / 2 : ℝ) : ℂ)) *
      φ (x + fun j => ((s : ℂ) * z j).im)
  rw [hx2']
  have hsq_c : ((Real.sqrt s⁻¹) ^ n : ℂ) * ((Real.sqrt s) ^ n : ℂ) = 1 := by
    rw [← mul_pow, ← Complex.ofReal_mul, ← Real.sqrt_mul (inv_nonneg.mpr hs.le),
      inv_mul_cancel₀ hs.ne', Real.sqrt_one, Complex.ofReal_one, one_pow]
  have harg : s • (s⁻¹ • x + v) = x + fun j => ((s : ℂ) * z j).im := by
    ext j
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero, v]
    rw [mul_add, ← mul_assoc, mul_inv_cancel₀ hs.ne', one_mul]
  have hexp : Complex.I * (lam : ℂ) *
        ((0 + ∑ j : Fin n, (z j).re * (s⁻¹ * x j) +
          (∑ j : Fin n, (z j).re * (z j).im) / 2 : ℝ) : ℂ) =
      Complex.I * (1 : ℂ) *
        ((0 + ∑ j : Fin n, ((s : ℂ) * z j).re * x j +
          (∑ j : Fin n, ((s : ℂ) * z j).re * ((s : ℂ) * z j).im) / 2 : ℝ) : ℂ) := by
    have hlam_sq : lam = s ^ 2 := (Real.sq_sqrt hlam.le).symm
    rw [mul_assoc, mul_assoc]
    congr 1
    push_cast
    rw [zero_add, zero_add, hlam_sq]
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero, add_zero]
    simp only [mul_add, Finset.mul_sum]
    push_cast
    congr 1
    · refine Finset.sum_congr rfl fun j _ => ?_
      have hs_ne : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
      field_simp [hs_ne]
    · rw [mul_div_assoc', Finset.mul_sum, one_mul]
      congr 1
      refine Finset.sum_congr rfl fun j _ => by ring
  rw [harg, hexp]
  calc ((Real.sqrt s⁻¹) ^ n : ℂ) *
        (Complex.exp (Complex.I * (1 : ℂ) *
            ((0 + ∑ j : Fin n, ((s : ℂ) * z j).re * x j +
              (∑ j : Fin n, ((s : ℂ) * z j).re * ((s : ℂ) * z j).im) / 2 : ℝ) : ℂ)) *
          (((Real.sqrt s) ^ n : ℂ) * φ (x + fun j => ((s : ℂ) * z j).im)))
      = (((Real.sqrt s⁻¹) ^ n : ℂ) * ((Real.sqrt s) ^ n : ℂ)) *
          (Complex.exp (Complex.I * (1 : ℂ) *
            ((0 + ∑ j : Fin n, ((s : ℂ) * z j).re * x j +
              (∑ j : Fin n, ((s : ℂ) * z j).re * ((s : ℂ) * z j).im) / 2 : ℝ) : ℂ)) *
            φ (x + fun j => ((s : ℂ) * z j).im)) := by ring
    _ = Complex.exp (Complex.I * (1 : ℂ) *
          ((0 + ∑ j : Fin n, ((s : ℂ) * z j).re * x j +
            (∑ j : Fin n, ((s : ℂ) * z j).re * ((s : ℂ) * z j).im) / 2 : ℝ) : ℂ)) *
          φ (x + fun j => ((s : ℂ) * z j).im) := by rw [hsq_c, one_mul]

private lemma l2_parseval_ennreal {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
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

lemma isHilbertSchmidt_conj {n : ℕ} (U : L2Rn n ≃ₗᵢ[ℂ] L2Rn n)
    {T : L2Rn n →L[ℂ] L2Rn n} (hT : IsHilbertSchmidt n T) :
    IsHilbertSchmidt n
      ((U.symm.toContinuousLinearEquiv.toContinuousLinearMap).comp
        (T.comp U.toContinuousLinearEquiv.toContinuousLinearMap)) := by
  let b := hermiteBasis n 1 one_ne_zero
  have hb (α : Fin n → ℕ) : b α = hermiteFunLp n 1 α := by simp [b, coe_hermiteBasis]
  let T' := (U.symm.toContinuousLinearEquiv.toContinuousLinearMap).comp
    (T.comp U.toContinuousLinearEquiv.toContinuousLinearMap)
  have hAdj : ∑' β : Fin n → ℕ, ‖T.adjoint (b β)‖ₑ ^ 2 =
      ∑' α : Fin n → ℕ, ‖T (b α)‖ₑ ^ 2 := by
    have h1 (β : Fin n → ℕ) : ‖T.adjoint (b β)‖ₑ ^ 2 =
        ∑' α : Fin n → ℕ, ‖⟪T (b α), b β⟫_ℂ‖ₑ ^ 2 := by
      rw [l2_parseval_ennreal b (T.adjoint (b β))]
      refine tsum_congr fun α => ?_
      rw [ContinuousLinearMap.adjoint_inner_left, ← inner_conj_symm, ← ofReal_norm,
        ← ofReal_norm, Complex.norm_conj]
    have h2 (α : Fin n → ℕ) : ‖T (b α)‖ₑ ^ 2 =
        ∑' β : Fin n → ℕ, ‖⟪T (b α), b β⟫_ℂ‖ₑ ^ 2 :=
      l2_parseval_ennreal b (T (b α))
    simp_rw [h1, h2]
    exact tsum_comm
  have hT'_eq : ∑' α : Fin n → ℕ, ‖T' (b α)‖ₑ ^ 2 =
      ∑' α : Fin n → ℕ, ‖T (b α)‖ₑ ^ 2 := by
    have hL (α : Fin n → ℕ) : ‖T' (b α)‖ₑ ^ 2 =
        ∑' β : Fin n → ℕ, ‖⟪U.symm (T.adjoint (b β)), b α⟫_ℂ‖ₑ ^ 2 := by
      have hnrm : ‖T' (b α)‖ₑ ^ 2 = ‖T (U (b α))‖ₑ ^ 2 := by
        have h : ‖T' (b α)‖ = ‖T (U (b α))‖ := U.symm.norm_map _
        rw [← ofReal_norm, ← ofReal_norm, h]
      rw [hnrm, l2_parseval_ennreal b (T (U (b α)))]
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
      rw [hnrm, l2_parseval_ennreal b (U.symm (T.adjoint (b β)))]
    simp_rw [hL]
    rw [tsum_comm]
    simp_rw [← hR, hAdj]
  have hT_fin : ∑' α : Fin n → ℕ, ‖T (b α)‖ₑ ^ 2 < ⊤ := by
    have hsum : Summable (fun α : Fin n → ℕ => ‖T (b α)‖ ^ 2) := by
      have hT' : Summable (fun α : Fin n → ℕ => ‖T (hermiteFunLp n 1 α)‖ ^ 2) := hT
      exact hT'.congr fun α => by rw [hb]
    have heq : (∑' α : Fin n → ℕ, ‖T (b α)‖ₑ ^ 2) =
        ENNReal.ofReal (∑' α : Fin n → ℕ, ‖T (b α)‖ ^ 2) := by
      rw [ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) hsum]
      refine tsum_congr fun α => ?_
      rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    rw [heq]
    exact ENNReal.ofReal_lt_top
  have hT'_fin : ∑' α : Fin n → ℕ, ‖T' (b α)‖ₑ ^ 2 < ⊤ := by rwa [hT'_eq]
  have hnn : Summable (fun α : Fin n → ℕ => ‖T' (b α)‖ ^ 2) := by
    have heq : (fun α : Fin n → ℕ => ‖T' (b α)‖ ^ 2) =
        fun α => (‖T' (b α)‖ₑ ^ 2).toReal := by
      ext α
      rw [ENNReal.toReal_pow, toReal_eNorm]
    have hsum_nn := ENNReal.summable_toReal hT'_fin.ne
    simpa [heq] using hsum_nn
  exact hnn.congr fun α => by rw [← hb]

end Papers.thangavelu_hardys_theorem_heisenberg_group_2001

end
