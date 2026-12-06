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

public import Papers.thangavelu_hardys_theorem_heisenberg_group_2001.Defs

import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Papers.thangavelu_hardys_theorem_heisenberg_group_2001.ClassicalHardy
import Papers.thangavelu_hardys_theorem_heisenberg_group_2001.HermiteFunctions
import Papers.thangavelu_hardys_theorem_heisenberg_group_2001.SchrodingerRep

/-!
# Hardy's Theorem for the Weyl Transform $\pi_\lambda(g)$ (Theorem 2.1)

This module proves **Theorem 2.1** (`main.tex:249-252`): for $\lambda > 0$ and $n \ge 1$, if a
measurable function $g : \mathbb{C}^n \to \mathbb{C}$ satisfies $|g(z)| \le C e^{-a \lambda |z|^2}$
and $\pi_\lambda(g) e^{b H(\lambda)}$ is Hilbert–Schmidt for some $b > 0$ with
$a \tanh(b \lambda / 2) > 1/4$, then $g = 0$ almost everywhere.

The proof decomposes $g$ into polyradial Fourier modes $g_m$ on the $n$-torus conjugated by the
diagonal Hermite phase operators $U_t \Phi_\alpha = \prod_j e^{2\pi i \alpha_j t_j} \Phi_\alpha$,
bounds the diagonal coherent-state pairing
$\langle \pi_1(w, 0)\Phi_0, \pi_1(g_m)\pi_1(w, 0)\Phi_0 \rangle$, applies the multidimensional
classical Hardy theorem `hardy_fin_gt` on $\mathbb{R}^{2n}$ to obtain the $\lambda = 1$ case
(`theorem_2_1_unit`), and reduces general $\lambda > 0$ to $\lambda = 1$ via the unitary
$L^2$-dilation `dilationEquiv` from `SchrodingerRep`.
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

/-! ### 1. Torus Rotation Conjugation and Polyradial Averaging -/

section Torus

private abbrev μT (n : ℕ) : Measure (UnitAddTorus (Fin n)) :=
  Measure.pi (fun _ => AddCircle.haarAddCircle)

private def rotT {n : ℕ} (t : UnitAddTorus (Fin n)) (z : Fin n → ℂ) : Fin n → ℂ :=
  fun j => fourier (T := (1 : ℝ)) 1 (t j) * z j

private lemma norm_fourier_one (x : UnitAddCircle) :
    ‖fourier (T := (1 : ℝ)) 1 x‖ = 1 := by
  rw [fourier_one]
  exact Circle.norm_coe _

private lemma rotT_neg {n : ℕ} (t : UnitAddTorus (Fin n)) (z : Fin n → ℂ) :
    rotT (-t) (rotT t z) = z := by
  ext j
  dsimp only [rotT, Pi.neg_apply]
  rw [← mul_assoc]
  have h1 : fourier (T := (1 : ℝ)) 1 (-t j) * fourier (T := (1 : ℝ)) 1 (t j) = 1 := by
    rw [fourier_one, fourier_one, AddCircle.toCircle_neg, ← Circle.coe_mul, inv_mul_cancel,
      Circle.coe_one]
  rw [h1, one_mul]

private lemma heisenbergNormSq_rotT {n : ℕ} (t : UnitAddTorus (Fin n)) (z : Fin n → ℂ) :
    heisenbergNormSq (rotT t z) = heisenbergNormSq z := by
  rw [heisenbergNormSq_eq, heisenbergNormSq_eq]
  refine Finset.sum_congr rfl fun j _ => ?_
  dsimp only [rotT]
  rw [norm_mul, norm_fourier_one, one_mul]

private lemma heisenbergSymplectic_rotT {n : ℕ} (t : UnitAddTorus (Fin n)) (z w : Fin n → ℂ) :
    heisenbergSymplectic (rotT t z) (rotT t w) = heisenbergSymplectic z w := by
  rw [heisenbergSymplectic_eq, heisenbergSymplectic_eq]
  refine Finset.sum_congr rfl fun j _ => ?_
  dsimp only [rotT]
  have hunit : fourier (T := (1 : ℝ)) 1 (t j) *
      starRingEnd ℂ (fourier (T := (1 : ℝ)) 1 (t j)) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_fourier_one, one_pow, Complex.ofReal_one]
  have heq : (fourier (T := (1 : ℝ)) 1 (t j) * z j) *
        starRingEnd ℂ (fourier (T := (1 : ℝ)) 1 (t j) * w j) =
      z j * starRingEnd ℂ (w j) := by
    rw [map_mul]
    calc fourier (T := (1 : ℝ)) 1 (t j) * z j *
          (starRingEnd ℂ (fourier (T := (1 : ℝ)) 1 (t j)) * starRingEnd ℂ (w j))
        = (fourier (T := (1 : ℝ)) 1 (t j) *
            starRingEnd ℂ (fourier (T := (1 : ℝ)) 1 (t j))) *
            (z j * starRingEnd ℂ (w j)) := by ring
      _ = z j * starRingEnd ℂ (w j) := by rw [hunit, one_mul]
  rw [heq]

private def rotCLie (u : ℂ) (hu : ‖u‖ = 1) : ℂ ≃ₗᵢ[ℝ] ℂ where
  toFun z := u * z
  invFun z := starRingEnd ℂ u * z
  left_inv z := by
    dsimp only; rw [← mul_assoc, Complex.conj_mul', hu, Complex.ofReal_one, one_pow, one_mul]
  right_inv z := by
    dsimp only; rw [← mul_assoc, Complex.mul_conj', hu, Complex.ofReal_one, one_pow, one_mul]
  map_add' z w := mul_add u z w
  map_smul' r z := by simp only [Algebra.smul_def, RingHom.id_apply]; ring
  norm_map' z := by change ‖u * z‖ = ‖z‖; rw [norm_mul, hu, one_mul]

private lemma measurePreserving_rotT {n : ℕ} (t : UnitAddTorus (Fin n)) :
    MeasurePreserving (rotT t) (volume : Measure (Fin n → ℂ)) volume := by
  refine MeasureTheory.volume_preserving_pi
    (f := fun j (z : ℂ) => fourier (T := (1 : ℝ)) 1 (t j) * z) fun j => ?_
  exact (rotCLie (fourier (T := (1 : ℝ)) 1 (t j)) (norm_fourier_one (t j))).measurePreserving

private def rotM (n : ℕ) (t : UnitAddTorus (Fin n)) :
    lp (fun _ : Fin n → ℕ => ℂ) 2 ≃ₗᵢ[ℂ] lp (fun _ : Fin n → ℕ => ℂ) 2 :=
  let c : (Fin n → ℕ) → ℂ := fun α => ∏ j : Fin n, fourier (T := (1 : ℝ)) (α j : ℤ) (t j)
  have hc (α : Fin n → ℕ) : ‖c α‖ = 1 := by
    dsimp only [c]; rw [norm_prod]
    exact Finset.prod_eq_one fun j _ => by rw [fourier_apply]; exact Circle.norm_coe _
  { toFun := fun f => ⟨fun α => c α * f α,
      Memℓp.mono' f.2 fun α => by rw [norm_mul, hc α, one_mul]⟩
    invFun := fun f => ⟨fun α => starRingEnd ℂ (c α) * f α,
      Memℓp.mono' f.2 fun α => by rw [norm_mul, Complex.norm_conj, hc α, one_mul]⟩
    left_inv := fun f => by
      ext α; change starRingEnd ℂ (c α) * (c α * f α) = f α
      rw [← mul_assoc, Complex.conj_mul', hc α]; simp
    right_inv := fun f => by
      ext α; change c α * (starRingEnd ℂ (c α) * f α) = f α
      rw [← mul_assoc, Complex.mul_conj', hc α]; simp
    map_add' := fun f g => by ext α; exact mul_add (c α) (f α) (g α)
    map_smul' := fun r f => by ext α; exact mul_left_comm (c α) r (f α)
    norm_map' := fun f => by
      let g : lp (fun _ : Fin n → ℕ => ℂ) 2 :=
        ⟨fun α => c α * f α, Memℓp.mono' f.2 fun α => by rw [norm_mul, hc α, one_mul]⟩
      change ‖g‖ = ‖f‖
      have hpos : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
      rw [← Real.rpow_left_injOn hpos.ne' (norm_nonneg g) (norm_nonneg f)]
      refine tendsto_nhds_unique_of_forall
        (lp.hasSum_norm hpos g) (lp.hasSum_norm hpos f) fun s => ?_
      dsimp only
      refine Finset.sum_congr rfl fun α _ => ?_
      change ‖c α * f α‖ ^ (2 : ℝ≥0∞).toReal = ‖f α‖ ^ (2 : ℝ≥0∞).toReal
      rw [norm_mul, hc α, one_mul] }

private def rotUEquiv (n : ℕ) (t : UnitAddTorus (Fin n)) : L2Rn n ≃ₗᵢ[ℂ] L2Rn n :=
  let b := hermiteBasis n 1 one_ne_zero
  (b.repr.trans (rotM n t)).trans b.repr.symm

private def rotU (n : ℕ) (t : UnitAddTorus (Fin n)) : L2Rn n →L[ℂ] L2Rn n :=
  (rotUEquiv n t).toContinuousLinearEquiv.toContinuousLinearMap

private lemma rotU_repr {n : ℕ} (t : UnitAddTorus (Fin n)) (φ : L2Rn n) (α : Fin n → ℕ) :
    (hermiteBasis n 1 one_ne_zero).repr (rotU n t φ) α =
      (∏ j : Fin n, fourier (T := (1 : ℝ)) (α j : ℤ) (t j)) *
        (hermiteBasis n 1 one_ne_zero).repr φ α := by
  let b := hermiteBasis n 1 one_ne_zero
  change b.repr (b.repr.symm (rotM n t (b.repr φ))) α = _
  rw [LinearIsometryEquiv.apply_symm_apply]; rfl

private lemma rotU_basis {n : ℕ} (t : UnitAddTorus (Fin n)) (α : Fin n → ℕ) :
    rotU n t (hermiteFunLp n 1 α) =
      (∏ j : Fin n, fourier (T := (1 : ℝ)) (α j : ℤ) (t j)) • hermiteFunLp n 1 α := by
  let b := hermiteBasis n 1 one_ne_zero
  have hb : b α = hermiteFunLp n 1 α := by simp [b, coe_hermiteBasis]
  rw [← hb]; apply b.repr.injective; ext β
  rw [rotU_repr, b.repr_self, map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, b.repr_self]
  by_cases hβα : α = β
  · subst hβα; simp
  · simp [lp.single_apply, hβα]

private lemma rotU_inner {n : ℕ} (t : UnitAddTorus (Fin n)) (φ ψ : L2Rn n) :
    ⟪rotU n t φ, ψ⟫_ℂ = ⟪φ, rotU n (-t) ψ⟫_ℂ := by
  let b := hermiteBasis n 1 one_ne_zero
  have hsumL := b.hasSum_inner_mul_inner (rotU n t φ) ψ
  have hsumR := b.hasSum_inner_mul_inner φ (rotU n (-t) ψ)
  have hterm (α : Fin n → ℕ) :
      ⟪rotU n t φ, b α⟫_ℂ * ⟪b α, ψ⟫_ℂ = ⟪φ, b α⟫_ℂ * ⟪b α, rotU n (-t) ψ⟫_ℂ := by
    have hL : ⟪rotU n t φ, b α⟫_ℂ =
        starRingEnd ℂ (∏ j : Fin n, fourier (T := (1 : ℝ)) (α j : ℤ) (t j)) *
          ⟪φ, b α⟫_ℂ := by
      rw [← inner_conj_symm, ← b.repr_apply_apply, rotU_repr, map_mul, b.repr_apply_apply,
        inner_conj_symm]
    have hR : ⟪b α, rotU n (-t) ψ⟫_ℂ =
        (∏ j : Fin n, fourier (T := (1 : ℝ)) (α j : ℤ) ((-t) j)) * ⟪b α, ψ⟫_ℂ := by
      rw [← b.repr_apply_apply, rotU_repr, b.repr_apply_apply]
    have hconj : starRingEnd ℂ (∏ j : Fin n, fourier (T := (1 : ℝ)) (α j : ℤ) (t j)) =
        ∏ j : Fin n, fourier (T := (1 : ℝ)) (α j : ℤ) ((-t) j) := by
      rw [map_prod]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [Pi.neg_apply, fourier_apply, fourier_apply, smul_neg, ← neg_smul, ← fourier_apply,
        ← fourier_apply, fourier_neg]
    rw [hL, hR, hconj]; ring
  rw [← hsumL.tsum_eq, ← hsumR.tsum_eq]
  exact tsum_congr hterm

private lemma rotU_coherent {n : ℕ} (t : UnitAddTorus (Fin n)) (w : Fin n → ℂ) :
    rotU n t (schrodingerRep n 1 ⟨w, 0⟩ (hermiteFunLp n 1 0)) =
      schrodingerRep n 1 ⟨rotT t w, 0⟩ (hermiteFunLp n 1 0) := by
  let b := hermiteBasis n 1 one_ne_zero
  apply b.repr.injective; ext α
  rw [b.repr_apply_apply, b.repr_apply_apply, coe_hermiteBasis]
  have hrot_inner : ⟪hermiteFunLp n 1 α,
        rotU n t (schrodingerRep n 1 ⟨w, 0⟩ (hermiteFunLp n 1 0))⟫_ℂ =
      ⟪rotU n (-t) (hermiteFunLp n 1 α),
        schrodingerRep n 1 ⟨w, 0⟩ (hermiteFunLp n 1 0)⟫_ℂ := by
    have h := (rotU_inner (-t) (hermiteFunLp n 1 α)
      (schrodingerRep n 1 ⟨w, 0⟩ (hermiteFunLp n 1 0))).symm
    rwa [neg_neg] at h
  rw [hrot_inner, rotU_basis, inner_smul_left, inner_hermite_coherent, inner_hermite_coherent,
    heisenbergNormSq_rotT]
  have hc : starRingEnd ℂ (∏ j : Fin n, fourier (T := (1 : ℝ)) (α j : ℤ) ((-t) j)) =
      ∏ j : Fin n, fourier (T := (1 : ℝ)) (α j : ℤ) (t j) := by
    rw [map_prod]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [Pi.neg_apply, fourier_apply, fourier_apply, smul_neg, ← neg_smul, ← fourier_apply,
      ← fourier_apply, fourier_neg, starRingEnd_self_apply]
  rw [hc, mul_left_comm, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun j _ => ?_
  dsimp only [rotT]
  have hpow : fourier (T := (1 : ℝ)) (α j : ℤ) (t j) =
      (fourier (T := (1 : ℝ)) 1 (t j)) ^ (α j) := by
    rw [fourier_apply, fourier_one, natCast_zsmul, AddCircle.toCircle_nsmul, Circle.coe_pow]
  calc fourier (T := (1 : ℝ)) (α j : ℤ) (t j) *
        ((Complex.I * w j / (Real.sqrt 2 : ℂ)) ^ (α j) /
          (Real.sqrt ((α j).factorial : ℝ) : ℂ))
      = (fourier (T := (1 : ℝ)) 1 (t j) ^ (α j) *
          (Complex.I * w j / (Real.sqrt 2 : ℂ)) ^ (α j)) /
          (Real.sqrt ((α j).factorial : ℝ) : ℂ) := by rw [hpow]; ring
    _ = (Complex.I * (fourier (T := (1 : ℝ)) 1 (t j) * w j) / (Real.sqrt 2 : ℂ)) ^ (α j) /
          (Real.sqrt ((α j).factorial : ℝ) : ℂ) := by rw [← mul_pow]; congr 2; ring

private lemma schrodingerRep_rotT_conj {n : ℕ} (t : UnitAddTorus (Fin n)) (z : Fin n → ℂ) :
    schrodingerRep n 1 ⟨rotT (-t) z, 0⟩ =
      (rotU n (-t)).comp ((schrodingerRep n 1 ⟨z, 0⟩).comp (rotU n t)) := by
  have hcoh (w₁ w₂ : Fin n → ℂ) :
      ⟪schrodingerRep n 1 ⟨w₁, 0⟩ (hermiteFunLp n 1 0),
          schrodingerRep n 1 ⟨rotT (-t) z, 0⟩
            (schrodingerRep n 1 ⟨w₂, 0⟩ (hermiteFunLp n 1 0))⟫_ℂ =
        ⟪schrodingerRep n 1 ⟨w₁, 0⟩ (hermiteFunLp n 1 0),
          ((rotU n (-t)).comp ((schrodingerRep n 1 ⟨z, 0⟩).comp (rotU n t)))
            (schrodingerRep n 1 ⟨w₂, 0⟩ (hermiteFunLp n 1 0))⟫_ℂ := by
    have hL : ⟪schrodingerRep n 1 ⟨w₁, 0⟩ (hermiteFunLp n 1 0),
          schrodingerRep n 1 ⟨rotT (-t) z, 0⟩
            (schrodingerRep n 1 ⟨w₂, 0⟩ (hermiteFunLp n 1 0))⟫_ℂ =
        ⟪hermiteFunLp n 1 0,
          schrodingerRep n 1 ((⟨w₁, 0⟩ : HeisenbergGroup n)⁻¹ * ⟨rotT (-t) z, 0⟩ * ⟨w₂, 0⟩)
            (hermiteFunLp n 1 0)⟫_ℂ := by
      rw [schrodingerRep_inner, schrodingerRep_mul, schrodingerRep_mul]; rfl
    have hR : ⟪schrodingerRep n 1 ⟨w₁, 0⟩ (hermiteFunLp n 1 0),
          ((rotU n (-t)).comp ((schrodingerRep n 1 ⟨z, 0⟩).comp (rotU n t)))
            (schrodingerRep n 1 ⟨w₂, 0⟩ (hermiteFunLp n 1 0))⟫_ℂ =
        ⟪hermiteFunLp n 1 0,
          schrodingerRep n 1 ((⟨rotT t w₁, 0⟩ : HeisenbergGroup n)⁻¹ * ⟨z, 0⟩ * ⟨rotT t w₂, 0⟩)
            (hermiteFunLp n 1 0)⟫_ℂ := by
      dsimp only [ContinuousLinearMap.comp_apply]
      rw [← rotU_inner, rotU_coherent, rotU_coherent, schrodingerRep_inner,
        schrodingerRep_mul, schrodingerRep_mul]; rfl
    rw [hL, hR]
    have hmulL : (⟨w₁, 0⟩ : HeisenbergGroup n)⁻¹ * ⟨rotT (-t) z, 0⟩ * ⟨w₂, 0⟩ =
        ⟨rotT (-t) z - w₁ + w₂,
          (1 / 2 : ℝ) * heisenbergSymplectic (-w₁) (rotT (-t) z) +
            (1 / 2 : ℝ) * heisenbergSymplectic (-w₁ + rotT (-t) z) w₂⟩ := by
      ext j
      · simp [sub_eq_add_neg]; ring
      · simp
    have hmulR : (⟨rotT t w₁, 0⟩ : HeisenbergGroup n)⁻¹ * ⟨z, 0⟩ * ⟨rotT t w₂, 0⟩ =
        ⟨z - rotT t w₁ + rotT t w₂,
          (1 / 2 : ℝ) * heisenbergSymplectic (-rotT t w₁) z +
            (1 / 2 : ℝ) * heisenbergSymplectic (-rotT t w₁ + z) (rotT t w₂)⟩ := by
      ext j
      · simp [sub_eq_add_neg]; ring
      · simp
    rw [hmulL, hmulR, inner_vacuum_coherent, inner_vacuum_coherent]
    have hnorm : heisenbergNormSq (rotT (-t) z - w₁ + w₂) =
        heisenbergNormSq (z - rotT t w₁ + rotT t w₂) := by
      have heq : z - rotT t w₁ + rotT t w₂ = rotT t (rotT (-t) z - w₁ + w₂) := by
        ext j
        have hrot : rotT t (rotT (-t) z) j = z j := by
          have := rotT_neg (-t) z; rw [neg_neg] at this; exact congrFun this j
        dsimp only [Pi.sub_apply, Pi.add_apply, rotT] at hrot ⊢
        rw [mul_add, mul_sub, hrot]
      rw [heq, heisenbergNormSq_rotT]
    have hsymp : (1 / 2 : ℝ) * heisenbergSymplectic (-w₁) (rotT (-t) z) +
          (1 / 2 : ℝ) * heisenbergSymplectic (-w₁ + rotT (-t) z) w₂ =
        (1 / 2 : ℝ) * heisenbergSymplectic (-rotT t w₁) z +
          (1 / 2 : ℝ) * heisenbergSymplectic (-rotT t w₁ + z) (rotT t w₂) := by
      have h1 : heisenbergSymplectic (-w₁) (rotT (-t) z) =
          heisenbergSymplectic (-rotT t w₁) z := by
        have hr1 : rotT t (-w₁) = -rotT t w₁ := by
          ext j; exact mul_neg _ _
        have hr2 : rotT t (rotT (-t) z) = z := by
          have := rotT_neg (-t) z; rwa [neg_neg] at this
        rw [← heisenbergSymplectic_rotT t (-w₁) (rotT (-t) z), hr1, hr2]
      have h2 : heisenbergSymplectic (-w₁ + rotT (-t) z) w₂ =
          heisenbergSymplectic (-rotT t w₁ + z) (rotT t w₂) := by
        have hr1 : rotT t (-w₁ + rotT (-t) z) = -rotT t w₁ + z := by
          ext j
          have hrot : rotT t (rotT (-t) z) j = z j := by
            have := rotT_neg (-t) z; rw [neg_neg] at this; exact congrFun this j
          dsimp only [Pi.add_apply, Pi.neg_apply, rotT] at hrot ⊢
          rw [mul_add, hrot]
          ring
        rw [← heisenbergSymplectic_rotT t (-w₁ + rotT (-t) z) w₂, hr1]
      rw [h1, h2]
    rw [hnorm, hsymp]
  have hop (w₂ : Fin n → ℂ) :
      schrodingerRep n 1 ⟨rotT (-t) z, 0⟩ (schrodingerRep n 1 ⟨w₂, 0⟩ (hermiteFunLp n 1 0)) =
        ((rotU n (-t)).comp ((schrodingerRep n 1 ⟨z, 0⟩).comp (rotU n t)))
          (schrodingerRep n 1 ⟨w₂, 0⟩ (hermiteFunLp n 1 0)) := by
    have hdiff := coherent_total
      (schrodingerRep n 1 ⟨rotT (-t) z, 0⟩ (schrodingerRep n 1 ⟨w₂, 0⟩ (hermiteFunLp n 1 0)) -
        ((rotU n (-t)).comp ((schrodingerRep n 1 ⟨z, 0⟩).comp (rotU n t)))
          (schrodingerRep n 1 ⟨w₂, 0⟩ (hermiteFunLp n 1 0)))
      (fun u => by rw [inner_sub_right, hcoh (fun j => (u j : ℂ)) w₂, sub_self])
    exact sub_eq_zero.mp hdiff
  ext1 χ
  let A : L2Rn n →L[ℂ] L2Rn n := schrodingerRep n 1 ⟨rotT (-t) z, 0⟩
  let B : L2Rn n →L[ℂ] L2Rn n :=
    (rotU n (-t)).comp ((schrodingerRep n 1 ⟨z, 0⟩).comp (rotU n t))
  have h_inner_eq (w₁ : Fin n → ℂ) :
      ⟪schrodingerRep n 1 ⟨w₁, 0⟩ (hermiteFunLp n 1 0), A χ - B χ⟫_ℂ = 0 := by
    rw [inner_sub_right, ← ContinuousLinearMap.adjoint_inner_left A,
      ← ContinuousLinearMap.adjoint_inner_left B]
    have heq_adj (w₂ : Fin n → ℂ) :
        ⟪A.adjoint (schrodingerRep n 1 ⟨w₁, 0⟩ (hermiteFunLp n 1 0)) -
          B.adjoint (schrodingerRep n 1 ⟨w₁, 0⟩ (hermiteFunLp n 1 0)),
          schrodingerRep n 1 ⟨w₂, 0⟩ (hermiteFunLp n 1 0)⟫_ℂ = 0 := by
      rw [inner_sub_left, ContinuousLinearMap.adjoint_inner_left,
        ContinuousLinearMap.adjoint_inner_left, hop w₂, sub_self]
    have hzero : A.adjoint (schrodingerRep n 1 ⟨w₁, 0⟩ (hermiteFunLp n 1 0)) -
        B.adjoint (schrodingerRep n 1 ⟨w₁, 0⟩ (hermiteFunLp n 1 0)) = 0 := by
      apply coherent_total
      intro u
      rw [← inner_conj_symm, heq_adj (fun j => (u j : ℂ)), map_zero]
    have hAB : A.adjoint (schrodingerRep n 1 ⟨w₁, 0⟩ (hermiteFunLp n 1 0)) =
        B.adjoint (schrodingerRep n 1 ⟨w₁, 0⟩ (hermiteFunLp n 1 0)) := sub_eq_zero.mp hzero
    rw [hAB, sub_self]
  exact sub_eq_zero.mp (coherent_total (A χ - B χ) fun u => h_inner_eq (fun j => (u j : ℂ)))

private lemma inner_hermite_schrodingerRep_rotT {n : ℕ} (t : UnitAddTorus (Fin n))
    (z : Fin n → ℂ) (α β : Fin n → ℕ) :
    ⟪hermiteFunLp n 1 α, schrodingerRep n 1 ⟨rotT (-t) z, 0⟩ (hermiteFunLp n 1 β)⟫_ℂ =
      UnitAddTorus.mFourier (fun j => (β j : ℤ) - (α j : ℤ)) t *
        ⟪hermiteFunLp n 1 α, schrodingerRep n 1 ⟨z, 0⟩ (hermiteFunLp n 1 β)⟫_ℂ := by
  rw [schrodingerRep_rotT_conj, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ← rotU_inner, rotU_basis, rotU_basis, map_smul, inner_smul_left, inner_smul_right]
  have h1 : starRingEnd ℂ (∏ j : Fin n, fourier (T := (1 : ℝ)) (α j : ℤ) (t j)) =
      ∏ j : Fin n, fourier (T := (1 : ℝ)) (-(α j : ℤ)) (t j) := by
    rw [map_prod]
    exact Finset.prod_congr rfl fun j _ => (fourier_neg).symm
  rw [h1, ← mul_assoc, mul_comm (∏ j : Fin n, fourier (T := (1 : ℝ)) (-(α j : ℤ)) (t j))]
  congr 1
  rw [← Finset.prod_mul_distrib]
  dsimp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [← fourier_add, sub_eq_add_neg]

private def polyradialSlice {n : ℕ} (g : (Fin n → ℂ) → ℂ) (m : Fin n → ℤ)
    (z : Fin n → ℂ) : ℂ :=
  ∫ t : UnitAddTorus (Fin n), UnitAddTorus.mFourier (-m) t * g (rotT t z) ∂(μT n)

private lemma polyradialSlice_bound {n : ℕ} {g : (Fin n → ℂ) → ℂ} {a C : ℝ}
    (hg : ∀ z : Fin n → ℂ, ‖g z‖ ≤ C * Real.exp (-a * heisenbergNormSq z))
    (m : Fin n → ℤ) (z : Fin n → ℂ) :
    ‖polyradialSlice g m z‖ ≤ C * Real.exp (-a * heisenbergNormSq z) := by
  have hm_norm (t : UnitAddTorus (Fin n)) : ‖UnitAddTorus.mFourier (-m) t‖ = 1 := by
    dsimp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk]
    rw [norm_prod]
    exact Finset.prod_eq_one fun j _ => by rw [fourier_apply]; exact Circle.norm_coe _
  calc ‖∫ t : UnitAddTorus (Fin n), UnitAddTorus.mFourier (-m) t * g (rotT t z) ∂(μT n)‖
      ≤ ∫ t : UnitAddTorus (Fin n), ‖UnitAddTorus.mFourier (-m) t * g (rotT t z)‖ ∂(μT n) :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ _ : UnitAddTorus (Fin n), C * Real.exp (-a * heisenbergNormSq z) ∂(μT n) := by
        refine integral_mono_of_nonneg (.of_forall fun _ => norm_nonneg _)
          (integrable_const _) (.of_forall fun t => ?_)
        dsimp only
        rw [norm_mul, hm_norm t, one_mul, ← heisenbergNormSq_rotT t z]
        exact hg (rotT t z)
    _ = C * Real.exp (-a * heisenbergNormSq z) := by simp

private def rotTEquiv (n : ℕ) (t : UnitAddTorus (Fin n)) : (Fin n → ℂ) ≃ᵐ (Fin n → ℂ) where
  toFun := rotT t
  invFun := rotT (-t)
  left_inv z := rotT_neg t z
  right_inv z := by
    have := rotT_neg (-t) z
    rwa [neg_neg] at this
  measurable_toFun := (measurePreserving_rotT t).measurable
  measurable_invFun := (measurePreserving_rotT (-t)).measurable

private def skewRotEquiv (n : ℕ) :
    (Fin n → ℂ) × UnitAddTorus (Fin n) ≃ᵐ (Fin n → ℂ) × UnitAddTorus (Fin n) where
  toFun p := (rotT p.2 p.1, p.2)
  invFun p := (rotT (-p.2) p.1, p.2)
  left_inv p := by ext <;> simp [rotT_neg]
  right_inv p := by
    refine Prod.ext ?_ rfl
    dsimp only
    have := rotT_neg (-p.2) p.1
    rwa [neg_neg] at this
  measurable_toFun := by
    refine Measurable.prodMk ?_ measurable_snd
    refine measurable_pi_iff.mpr fun j =>
      Measurable.mul ?_ ((@continuous_apply (Fin n) (fun _ => ℂ) _ j).measurable.comp
        measurable_fst)
    exact (fourier (T := (1 : ℝ)) 1).continuous.measurable.comp
      ((@continuous_apply (Fin n) (fun _ => UnitAddCircle) _ j).measurable.comp measurable_snd)
  measurable_invFun := by
    refine Measurable.prodMk ?_ measurable_snd
    refine measurable_pi_iff.mpr fun j =>
      Measurable.mul ?_ ((@continuous_apply (Fin n) (fun _ => ℂ) _ j).measurable.comp
        measurable_fst)
    exact (fourier (T := (1 : ℝ)) 1).continuous.measurable.comp
      (measurable_neg.comp
        ((@continuous_apply (Fin n) (fun _ => UnitAddCircle) _ j).measurable.comp
          measurable_snd))

private lemma measurePreserving_skewRotEquiv (n : ℕ) :
    MeasurePreserving (skewRotEquiv n) (volume.prod (μT n)) (volume.prod (μT n)) := by
  refine ⟨(skewRotEquiv n).measurable, ?_⟩
  ext s hs
  rw [Measure.map_apply (skewRotEquiv n).measurable hs]
  let oneFn : ((Fin n → ℂ) × UnitAddTorus (Fin n)) → ℝ≥0∞ := 1
  have hswap : (∫⁻ z : Fin n → ℂ, (∫⁻ t : UnitAddTorus (Fin n),
        ((skewRotEquiv n ⁻¹' s).indicator oneFn (z, t)) ∂(μT n))) =
      ∫⁻ t : UnitAddTorus (Fin n), (∫⁻ z : Fin n → ℂ,
        ((skewRotEquiv n ⁻¹' s).indicator oneFn (z, t))) ∂(μT n) :=
    lintegral_lintegral_swap (f := fun z t => (skewRotEquiv n ⁻¹' s).indicator oneFn (z, t))
      (Measurable.indicator measurable_const ((skewRotEquiv n).measurable hs)).aemeasurable
  have heq : (∫⁻ t : UnitAddTorus (Fin n), (∫⁻ z : Fin n → ℂ,
        ((skewRotEquiv n ⁻¹' s).indicator oneFn (z, t))) ∂(μT n)) =
      ∫⁻ t : UnitAddTorus (Fin n), (∫⁻ w : Fin n → ℂ,
        (s.indicator oneFn (w, t))) ∂(μT n) := by
    refine lintegral_congr fun t => ?_
    have heq_f : (fun z : Fin n → ℂ => (skewRotEquiv n ⁻¹' s).indicator oneFn (z, t)) =
        fun z => (fun w => s.indicator oneFn (w, t)) (rotT t z) := by
      ext z; rfl
    have hg_m : Measurable (fun w : Fin n → ℂ => s.indicator oneFn (w, t)) :=
      (Measurable.indicator measurable_const hs).comp measurable_prodMk_right
    rw [heq_f, ← lintegral_map hg_m (measurePreserving_rotT t).measurable,
      (measurePreserving_rotT t).map_eq]
  rw [Measure.prod_apply ((skewRotEquiv n).measurable hs)]
  have hprod1 : (∫⁻ z : Fin n → ℂ, (μT n) (Prod.mk z ⁻¹' (skewRotEquiv n ⁻¹' s))) =
      ∫⁻ z : Fin n → ℂ, (∫⁻ t : UnitAddTorus (Fin n),
        (skewRotEquiv n ⁻¹' s).indicator oneFn (z, t) ∂(μT n)) :=
    lintegral_congr fun z => by
      rw [← lintegral_indicator_one (((skewRotEquiv n).measurable hs).preimage
        measurable_prodMk_left)]
      rfl
  have hprod2 : (volume.prod (μT n)) s =
      ∫⁻ t : UnitAddTorus (Fin n), (∫⁻ w : Fin n → ℂ,
        s.indicator oneFn (w, t)) ∂(μT n) := by
    rw [Measure.prod_apply hs]
    have h1 : (∫⁻ z : Fin n → ℂ, (μT n) (Prod.mk z ⁻¹' s)) =
        ∫⁻ z : Fin n → ℂ, (∫⁻ t : UnitAddTorus (Fin n),
          s.indicator oneFn (z, t) ∂(μT n)) :=
      lintegral_congr fun z => by
        rw [← lintegral_indicator_one (hs.preimage measurable_prodMk_left)]
        rfl
    rw [h1]
    exact lintegral_lintegral_swap (f := fun z t => s.indicator oneFn (z, t))
      (Measurable.indicator measurable_const hs).aemeasurable
  rw [hprod1, hswap, heq, hprod2]

private lemma aestronglyMeasurable_rotT_prod {n : ℕ} {g : (Fin n → ℂ) → ℂ}
    (hg_meas : AEStronglyMeasurable g volume) :
    AEStronglyMeasurable (fun p : (Fin n → ℂ) × UnitAddTorus (Fin n) => g (rotT p.2 p.1))
      (volume.prod (μT n)) := by
  have hfst : MeasurePreserving Prod.fst (volume.prod (μT n)) volume :=
    ⟨measurable_fst, by
      rw [Measure.map_fst_prod (μ := (volume : Measure (Fin n → ℂ))) (ν := μT n),
        measure_univ, one_smul]⟩
  have hqmp : MeasurePreserving (Prod.fst ∘ skewRotEquiv n) (volume.prod (μT n)) volume :=
    hfst.comp (measurePreserving_skewRotEquiv n)
  exact hg_meas.comp_quasiMeasurePreserving hqmp.quasiMeasurePreserving

private lemma integrable_gaussian_c {n : ℕ} {a : ℝ} (ha : 0 < a) :
    Integrable (fun z : Fin n → ℂ => Real.exp (-a * heisenbergNormSq z)) volume := by
  have heq : (fun z : Fin n → ℂ => Real.exp (-a * heisenbergNormSq z)) =
      fun z => ∏ j : Fin n, Real.exp (-a * (z j).re ^ 2) * Real.exp (-a * (z j).im ^ 2) := by
    ext z
    rw [heisenbergNormSq_eq, Finset.mul_sum]
    simp_rw [← Real.exp_add]
    rw [← Real.exp_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Complex.sq_norm, Complex.normSq_apply, sq, sq]
    ring
  rw [heq]
  refine Integrable.fintype_prod (f := fun (_ : Fin n) (w : ℂ) =>
    Real.exp (-a * w.re ^ 2) * Real.exp (-a * w.im ^ 2)) fun _ => ?_
  have hmp := Complex.volume_preserving_equiv_real_prod
  have h1 : Integrable (fun p : ℝ × ℝ => Real.exp (-a * p.1 ^ 2) * Real.exp (-a * p.2 ^ 2))
      volume :=
    (integrable_exp_neg_mul_sq ha).mul_prod (integrable_exp_neg_mul_sq ha)
  exact (hmp.integrable_comp_of_integrable h1).congr (.of_forall fun _ => rfl)

private lemma integrable_of_gaussian_c {n : ℕ} {g : (Fin n → ℂ) → ℂ}
    (hg_meas : AEStronglyMeasurable g volume) {a C : ℝ} (ha : 0 < a)
    (hg : ∀ z : Fin n → ℂ, ‖g z‖ ≤ C * Real.exp (-a * heisenbergNormSq z)) :
    Integrable g volume :=
  ((integrable_gaussian_c ha).const_mul C).mono' hg_meas (.of_forall hg)

private lemma polyradialSlice_aestronglyMeasurable {n : ℕ} {g : (Fin n → ℂ) → ℂ}
    (hg_meas : AEStronglyMeasurable g volume) {a C : ℝ} (ha : 0 < a)
    (hg : ∀ z : Fin n → ℂ, ‖g z‖ ≤ C * Real.exp (-a * heisenbergNormSq z))
    (m : Fin n → ℤ) :
    AEStronglyMeasurable (polyradialSlice g m) volume := by
  have hjoint : AEStronglyMeasurable
      (fun p : (Fin n → ℂ) × UnitAddTorus (Fin n) =>
        UnitAddTorus.mFourier (-m) p.2 * g (rotT p.2 p.1)) (volume.prod (μT n)) :=
    ((UnitAddTorus.mFourier (-m)).continuous.aestronglyMeasurable.comp_quasiMeasurePreserving
      Measure.quasiMeasurePreserving_snd).mul (aestronglyMeasurable_rotT_prod hg_meas)
  have hint_joint : Integrable
      (fun p : (Fin n → ℂ) × UnitAddTorus (Fin n) =>
        UnitAddTorus.mFourier (-m) p.2 * g (rotT p.2 p.1)) (volume.prod (μT n)) := by
    have hbound : Integrable (fun p : (Fin n → ℂ) × UnitAddTorus (Fin n) =>
        C * Real.exp (-a * heisenbergNormSq p.1)) (volume.prod (μT n)) :=
      ((integrable_gaussian_c ha).const_mul C).mul_prod (integrable_const (1 : ℝ)) |>.congr
        (.of_forall fun _ => by simp)
    refine hbound.mono' hjoint (.of_forall fun p => ?_)
    rw [norm_mul]
    have hm_norm : ‖UnitAddTorus.mFourier (-m) p.2‖ = 1 := by
      dsimp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk]
      rw [norm_prod]
      exact Finset.prod_eq_one fun j _ => by rw [fourier_apply]; exact Circle.norm_coe _
    rw [hm_norm, one_mul, ← heisenbergNormSq_rotT p.2 p.1]
    exact hg (rotT p.2 p.1)
  exact hint_joint.integral_prod_left.aestronglyMeasurable

private lemma ae_zero_of_polyradialSlices_zero {n : ℕ} {g : (Fin n → ℂ) → ℂ}
    (hg_meas : AEStronglyMeasurable g volume) {a C : ℝ} (ha : 0 < a)
    (hg : ∀ z : Fin n → ℂ, ‖g z‖ ≤ C * Real.exp (-a * heisenbergNormSq z))
    (hzero : ∀ m : Fin n → ℤ, polyradialSlice g m =ᵐ[volume] 0) :
    g =ᵐ[volume] 0 := by
  have hC : 0 ≤ C := by
    have h0 := hg 0
    simpa [heisenbergNormSq_zero] using (norm_nonneg _).trans h0
  have hjoint := aestronglyMeasurable_rotT_prod hg_meas
  let F_m := hjoint.mk (fun p : (Fin n → ℂ) × UnitAddTorus (Fin n) => g (rotT p.2 p.1))
  have hF_sm : StronglyMeasurable F_m := hjoint.stronglyMeasurable_mk
  have hF_ae : (fun p : (Fin n → ℂ) × UnitAddTorus (Fin n) => g (rotT p.2 p.1))
      =ᵐ[volume.prod (μT n)] F_m := hjoint.ae_eq_mk
  have hae_fg : ∀ᵐ z : Fin n → ℂ ∂volume, ∀ᵐ t : UnitAddTorus (Fin n) ∂(μT n),
      g (rotT t z) = F_m (z, t) := Measure.ae_ae_of_ae_prod hF_ae
  have hcount : ∀ᵐ z ∂(volume : Measure (Fin n → ℂ)), ∀ m : Fin n → ℤ, polyradialSlice g m z = 0 :=
    ae_all_iff.mpr hzero
  have hae_z : ∀ᵐ (z : Fin n → ℂ) ∂volume, ∀ᵐ (t : UnitAddTorus (Fin n)) ∂(μT n),
      F_m (z, t) = 0 := by
    filter_upwards [hae_fg, hcount] with z hz_eq hz_coeff
    let fz : UnitAddTorus (Fin n) → ℂ := fun t => F_m (z, t)
    have hfz_meas : Measurable fz := hF_sm.measurable.comp (measurable_const.prodMk measurable_id)
    have hfz_mem : MemLp fz 2 (μT n) := by
      refine (memLp_two_iff_integrable_sq_norm hfz_meas.aestronglyMeasurable).mpr ?_
      refine (integrable_const (C ^ 2)).mono' (hfz_meas.aestronglyMeasurable.norm.pow 2) ?_
      filter_upwards [hz_eq] with t ht
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have hbd : ‖fz t‖ ≤ C := by
        have ht' : fz t = g (rotT t z) := ht.symm
        rw [ht']
        exact (hg (rotT t z)).trans (mul_le_of_le_one_right hC
          (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha.le)
            (heisenbergNormSq_nonneg _))))
      exact pow_le_pow_left₀ (norm_nonneg _) hbd 2
    let fzLp : Lp ℂ 2 (μT n) := hfz_mem.toLp fz
    have h_orth (m : Fin n → ℤ) :
        ⟪ContinuousMap.toLp 2 (μT n) ℂ (UnitAddTorus.mFourier m), fzLp⟫_ℂ = 0 := by
      rw [MeasureTheory.L2.inner_def]
      have hcongr : (fun t : UnitAddTorus (Fin n) =>
          ⟪(ContinuousMap.toLp 2 (μT n) ℂ (UnitAddTorus.mFourier m)) t, fzLp t⟫_ℂ) =ᵐ[μT n]
          fun t => UnitAddTorus.mFourier (-m) t * g (rotT t z) := by
        filter_upwards [ContinuousMap.coeFn_toLp (p := (2 : ℝ≥0∞)) (𝕜 := ℂ) (μT n)
          (UnitAddTorus.mFourier m), hfz_mem.coeFn_toLp, hz_eq] with t ht1 ht2 ht3
        rw [ht1, ht2, RCLike.inner_apply, mul_comm, ← UnitAddTorus.mFourier_neg]
        dsimp only [fz]
        rw [ht3]
      rw [integral_congr_ae hcongr]
      exact hz_coeff m
    let S : Submodule ℂ (Lp ℂ 2 (μT n)) :=
      Submodule.span ℂ (Set.range (fun m : Fin n → ℤ =>
        ContinuousMap.toLp 2 (μT n) ℂ (UnitAddTorus.mFourier m)))
    have hS_top : S.topologicalClosure = ⊤ := by
      have hd : DenseRange
          (ContinuousMap.toLp (2 : ℝ≥0∞) (μT n) ℂ :
            C(UnitAddTorus (Fin n), ℂ) →L[ℂ] Lp ℂ 2 (μT n)) :=
        ContinuousMap.toLp_denseRange ℂ (μT n) ℂ (p := (2 : ℝ≥0∞)) (by simp)
      simpa only [Submodule.map_span, ContinuousLinearMap.coe_coe, ← Set.range_comp,
          Function.comp_def] using
        hd.topologicalClosure_map_submodule
          (UnitAddTorus.span_mFourier_closure_eq_top (d := Fin n))
    let K : Submodule ℂ (Lp ℂ 2 (μT n)) :=
      { carrier := {x | ⟪x, fzLp⟫_ℂ = 0}
        zero_mem' := inner_zero_left _
        add_mem' := fun hx hy => by
          change ⟪_ + _, fzLp⟫_ℂ = 0
          rw [inner_add_left, hx, hy, add_zero]
        smul_mem' := fun c x hx => by
          change ⟪c • x, fzLp⟫_ℂ = 0
          rw [inner_smul_left, hx, mul_zero] }
    have hK_closed : IsClosed (K : Set (Lp ℂ 2 (μT n))) :=
      isClosed_eq (continuous_id.inner continuous_const) continuous_const
    have hS_le : S ≤ K := Submodule.span_le.mpr (by
      rintro _ ⟨m, rfl⟩
      exact h_orth m)
    have htop_le : (⊤ : Submodule ℂ (Lp ℂ 2 (μT n))) ≤ K :=
      hS_top ▸ S.topologicalClosure_minimal hS_le hK_closed
    have hself : ⟪fzLp, fzLp⟫_ℂ = 0 := htop_le trivial
    have hfzLp_zero : fzLp = 0 := inner_self_eq_zero.mp hself
    filter_upwards [hfz_mem.coeFn_toLp, Lp.coeFn_zero ℂ 2 (μT n)] with t ht ht0
    have h0 : fz t = fzLp t := ht.symm
    change fz t = 0
    rw [h0, hfzLp_zero, ht0]
    rfl
  have hae_Fm_prod : ∀ᵐ (p : (Fin n → ℂ) × UnitAddTorus (Fin n)) ∂(volume.prod (μT n)),
      F_m p = 0 := by
    have hmeas_zero : MeasurableSet {p : (Fin n → ℂ) × UnitAddTorus (Fin n) | F_m p = 0} :=
      (measurableSet_singleton 0).preimage hF_sm.measurable
    exact (Measure.ae_prod_iff_ae_ae hmeas_zero).mpr hae_z
  have hae_prod_rot : ∀ᵐ (p : (Fin n → ℂ) × UnitAddTorus (Fin n)) ∂(volume.prod (μT n)),
      g (rotT p.2 p.1) = 0 := by
    filter_upwards [hF_ae, hae_Fm_prod] with p hp1 hp2
    exact hp1.trans hp2
  have hae_prod : ∀ᵐ (p : (Fin n → ℂ) × UnitAddTorus (Fin n)) ∂(volume.prod (μT n)),
      g p.1 = 0 := by
    have hcomp := (measurePreserving_skewRotEquiv n).symm.quasiMeasurePreserving.ae_eq_comp
      (show (fun p : (Fin n → ℂ) × UnitAddTorus (Fin n) => g (rotT p.2 p.1))
        =ᵐ[volume.prod (μT n)] 0 from hae_prod_rot)
    filter_upwards [hcomp] with p hp
    have hrot : rotT p.2 (rotT (-p.2) p.1) = p.1 := by
      have := rotT_neg (-p.2) p.1; rwa [neg_neg] at this
    simpa [skewRotEquiv, hrot] using hp
  have hae_curried : ∀ᵐ t ∂(μT n), ∀ᵐ z ∂(volume : Measure (Fin n → ℂ)), g z = 0 := by
    have hmp_swap : MeasurePreserving Prod.swap
        ((μT n).prod (volume : Measure (Fin n → ℂ)))
        ((volume : Measure (Fin n → ℂ)).prod (μT n)) :=
      ⟨measurable_swap, Measure.prod_swap⟩
    have hswap : ∀ᵐ p : UnitAddTorus (Fin n) × (Fin n → ℂ)
        ∂((μT n).prod (volume : Measure (Fin n → ℂ))), g p.2 = 0 :=
      hmp_swap.quasiMeasurePreserving.ae_eq_comp hae_prod
    exact Measure.ae_ae_of_ae_prod hswap
  obtain ⟨_, ht⟩ := hae_curried.exists
  exact ht

private lemma polyradialSlice_matrix {n : ℕ} {g : (Fin n → ℂ) → ℂ}
    (hg_meas : AEStronglyMeasurable g volume) {a C : ℝ} (ha : 0 < a)
    (hg : ∀ z : Fin n → ℂ, ‖g z‖ ≤ C * Real.exp (-a * heisenbergNormSq z))
    (m : Fin n → ℤ) (α β : Fin n → ℕ) :
    ⟪hermiteFunLp n 1 α, weylTransform n 1 (polyradialSlice g m) (hermiteFunLp n 1 β)⟫_ℂ =
      if ∀ j : Fin n, (β j : ℤ) - (α j : ℤ) = m j then
        ⟪hermiteFunLp n 1 α, weylTransform n 1 g (hermiteFunLp n 1 β)⟫_ℂ
      else 0 := by
  have hC : 0 ≤ C := by
    have h0 := hg 0
    simpa [heisenbergNormSq_zero] using (norm_nonneg _).trans h0
  have hg_int : Integrable g volume := integrable_of_gaussian_c hg_meas ha hg
  have hgm_meas := polyradialSlice_aestronglyMeasurable hg_meas ha hg m
  have hgm_int : Integrable (polyradialSlice g m) volume :=
    integrable_of_gaussian_c hgm_meas ha (polyradialSlice_bound hg m)
  rw [inner_weylTransform hgm_int, inner_weylTransform hg_int]
  let F : (Fin n → ℂ) × UnitAddTorus (Fin n) → ℂ := fun p =>
    UnitAddTorus.mFourier (-m) p.2 * g (rotT p.2 p.1) *
      ⟪hermiteFunLp n 1 α, schrodingerRep n 1 ⟨p.1, 0⟩ (hermiteFunLp n 1 β)⟫_ℂ
  have hF_meas : AEStronglyMeasurable F (volume.prod (μT n)) := by
    have h1 : AEStronglyMeasurable (fun p : (Fin n → ℂ) × UnitAddTorus (Fin n) =>
        UnitAddTorus.mFourier (-m) p.2 * g (rotT p.2 p.1)) (volume.prod (μT n)) :=
      ((UnitAddTorus.mFourier (-m)).continuous.aestronglyMeasurable.comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_snd).mul (aestronglyMeasurable_rotT_prod hg_meas)
    have h2 : Continuous (fun z : Fin n → ℂ =>
        ⟪hermiteFunLp n 1 α, schrodingerRep n 1 ⟨z, 0⟩ (hermiteFunLp n 1 β)⟫_ℂ) :=
      continuous_const.inner (continuous_schrodingerRep_z 1 _)
    exact h1.mul (h2.aestronglyMeasurable.comp_quasiMeasurePreserving
      Measure.quasiMeasurePreserving_fst)
  have hF_int : Integrable F (volume.prod (μT n)) := by
    have hbound : Integrable (fun p : (Fin n → ℂ) × UnitAddTorus (Fin n) =>
        C * Real.exp (-a * heisenbergNormSq p.1)) (volume.prod (μT n)) :=
      ((integrable_gaussian_c ha).const_mul C).mul_prod (integrable_const (1 : ℝ)) |>.congr
        (.of_forall fun _ => by simp)
    refine hbound.mono' hF_meas (.of_forall fun p => ?_)
    dsimp only [F]
    rw [norm_mul, norm_mul]
    have hm_norm : ‖UnitAddTorus.mFourier (-m) p.2‖ = 1 := by
      dsimp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk]
      rw [norm_prod]
      exact Finset.prod_eq_one fun j _ => by rw [fourier_apply]; exact Circle.norm_coe _
    have h_inner_bd :
        ‖⟪hermiteFunLp n 1 α, schrodingerRep n 1 ⟨p.1, 0⟩ (hermiteFunLp n 1 β)⟫_ℂ‖ ≤ 1 := by
      calc ‖⟪hermiteFunLp n 1 α, schrodingerRep n 1 ⟨p.1, 0⟩ (hermiteFunLp n 1 β)⟫_ℂ‖
          ≤ ‖hermiteFunLp n 1 α‖ * ‖schrodingerRep n 1 ⟨p.1, 0⟩ (hermiteFunLp n 1 β)‖ :=
            norm_inner_le_norm _ _
        _ ≤ 1 * (1 * 1) := by
            have ha1 : ‖hermiteFunLp n 1 α‖ = 1 :=
              (orthonormal_hermiteFunLp (n := n) one_ne_zero).1 α
            have hb1 : ‖hermiteFunLp n 1 β‖ = 1 :=
              (orthonormal_hermiteFunLp (n := n) one_ne_zero).1 β
            have hs1 := schrodingerRep_norm_le (n := n) 1 ⟨p.1, 0⟩ (hermiteFunLp n 1 β)
            rw [ha1]; rw [hb1] at hs1; linarith
        _ = 1 := by ring
    rw [hm_norm, one_mul, ← heisenbergNormSq_rotT p.2 p.1]
    calc ‖g (rotT p.2 p.1)‖ *
          ‖⟪hermiteFunLp n 1 α, schrodingerRep n 1 ⟨p.1, 0⟩ (hermiteFunLp n 1 β)⟫_ℂ‖
        ≤ (C * Real.exp (-a * heisenbergNormSq (rotT p.2 p.1))) * 1 :=
          mul_le_mul (hg _) h_inner_bd (norm_nonneg _)
            (mul_nonneg hC (Real.exp_pos _).le)
      _ = C * Real.exp (-a * heisenbergNormSq (rotT p.2 p.1)) := mul_one _
  have hL : ∫ z : Fin n → ℂ, polyradialSlice g m z *
        ⟪hermiteFunLp n 1 α, schrodingerRep n 1 ⟨z, 0⟩ (hermiteFunLp n 1 β)⟫_ℂ =
      ∫ p : (Fin n → ℂ) × UnitAddTorus (Fin n), F p ∂(volume.prod (μT n)) := by
    have heq : (fun z : Fin n → ℂ => polyradialSlice g m z *
          ⟪hermiteFunLp n 1 α, schrodingerRep n 1 ⟨z, 0⟩ (hermiteFunLp n 1 β)⟫_ℂ) =
        fun z => (∫ t : UnitAddTorus (Fin n), F (z, t) ∂(μT n)) := by
      ext z
      dsimp only [polyradialSlice, F]
      rw [← integral_mul_const]
    rw [heq]
    exact (integral_prod F hF_int).symm
  rw [hL, integral_prod_symm _ hF_int]
  have hinner_t (t : UnitAddTorus (Fin n)) :
      (∫ z : Fin n → ℂ, F (z, t)) =
        (UnitAddTorus.mFourier (-m) t *
          UnitAddTorus.mFourier (fun j => (β j : ℤ) - (α j : ℤ)) t) *
          ∫ w : Fin n → ℂ, g w *
            ⟪hermiteFunLp n 1 α, schrodingerRep n 1 ⟨w, 0⟩ (hermiteFunLp n 1 β)⟫_ℂ := by
    dsimp only [F]
    have hmp_e : MeasurePreserving (rotTEquiv n (-t)) volume volume :=
      measurePreserving_rotT (-t)
    rw [← hmp_e.integral_comp'
      (g := fun z => UnitAddTorus.mFourier (-m) t * g (rotT t z) *
        ⟪hermiteFunLp n 1 α, schrodingerRep n 1 ⟨z, 0⟩ (hermiteFunLp n 1 β)⟫_ℂ)]
    have heq : (fun w : Fin n → ℂ =>
        UnitAddTorus.mFourier (-m) t * g (rotT t ((rotTEquiv n (-t)) w)) *
          ⟪hermiteFunLp n 1 α, schrodingerRep n 1 ⟨(rotTEquiv n (-t)) w, 0⟩
            (hermiteFunLp n 1 β)⟫_ℂ) =
        fun w => (UnitAddTorus.mFourier (-m) t *
          UnitAddTorus.mFourier (fun j => (β j : ℤ) - (α j : ℤ)) t) *
          (g w * ⟪hermiteFunLp n 1 α, schrodingerRep n 1 ⟨w, 0⟩ (hermiteFunLp n 1 β)⟫_ℂ) := by
      ext w
      have hrot : rotT t (rotT (-t) w) = w := by
        have := rotT_neg (-t) w; rwa [neg_neg] at this
      change UnitAddTorus.mFourier (-m) t * g (rotT t (rotT (-t) w)) *
          ⟪hermiteFunLp n 1 α, schrodingerRep n 1 ⟨rotT (-t) w, 0⟩ (hermiteFunLp n 1 β)⟫_ℂ = _
      rw [hrot, inner_hermite_schrodingerRep_rotT]
      ring
    rw [heq, integral_const_mul]
  simp_rw [hinner_t]
  rw [integral_mul_const]
  have hortho : ∫ t : UnitAddTorus (Fin n),
      UnitAddTorus.mFourier (-m) t *
        UnitAddTorus.mFourier (fun j => (β j : ℤ) - (α j : ℤ)) t ∂(μT n) =
      if ∀ j : Fin n, (β j : ℤ) - (α j : ℤ) = m j then 1 else 0 := by
    have heq : (fun t : UnitAddTorus (Fin n) =>
        UnitAddTorus.mFourier (-m) t *
          UnitAddTorus.mFourier (fun j => (β j : ℤ) - (α j : ℤ)) t) =
        fun t => ∏ j : Fin n, fourier (T := (1 : ℝ)) ((β j : ℤ) - (α j : ℤ) - m j) (t j) := by
      ext t
      dsimp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk]
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [Pi.neg_apply, ← fourier_add, neg_add_eq_sub]
    rw [heq]
    change ∫ t : (j : Fin n) → UnitAddCircle,
        ∏ j : Fin n, fourier (T := (1 : ℝ)) ((β j : ℤ) - (α j : ℤ) - m j) (t j)
        ∂(Measure.pi fun _ : Fin n => AddCircle.haarAddCircle) = _
    rw [MeasureTheory.integral_fintype_prod_eq_prod]
    have h1d (d : ℤ) : ∫ θ : UnitAddCircle, fourier (T := (1 : ℝ)) d θ
        ∂AddCircle.haarAddCircle = if d = 0 then 1 else 0 := by
      have h_on := (orthonormal_iff_ite.mp (orthonormal_fourier (T := (1 : ℝ)))) 0 d
      have h_in : ⟪fourierLp (T := (1 : ℝ)) 2 0, fourierLp (T := (1 : ℝ)) 2 d⟫_ℂ =
          ∫ θ : UnitAddCircle, fourier (T := (1 : ℝ)) d θ ∂AddCircle.haarAddCircle := by
        rw [MeasureTheory.L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [coeFn_fourierLp (T := (1 : ℝ)) 2 0,
          coeFn_fourierLp (T := (1 : ℝ)) 2 d] with θ h0 hd
        rw [h0, hd, RCLike.inner_apply, fourier_zero, map_one, mul_one]
      rw [← h_in, h_on]
      by_cases hd : d = 0 <;> simp [hd, eq_comm]
    simp_rw [h1d]
    split_ifs with h
    · exact Finset.prod_eq_one fun j _ => by simp [sub_eq_zero.mpr (h j)]
    · obtain ⟨j0, hj0⟩ := not_forall.mp h
      exact Finset.prod_eq_zero (Finset.mem_univ j0) (by simp [sub_ne_zero.mpr hj0])
  rw [hortho]
  split_ifs <;> simp

end Torus

/-! ### 2. Unit-Parameter Weyl Hardy Theorem ($\lambda = 1$) -/

private noncomputable def complexPiEquivReal (n : ℕ) :
    (Fin n → ℂ) ≃ᵐ (Fin (n + n) → ℝ) :=
  ((MeasurableEquiv.piCongrRight fun _ => Complex.measurableEquivRealProd).trans
    (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin n))).trans
    ((MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin n ⊕ Fin n => ℝ)).symm.trans
      (MeasurableEquiv.piCongrLeft (fun _ => ℝ) finSumFinEquiv))

private lemma measurePreserving_complexPiEquivReal (n : ℕ) :
    MeasurePreserving (complexPiEquivReal n) volume volume := by
  dsimp only [complexPiEquivReal]
  have h1 : MeasurePreserving
      (MeasurableEquiv.piCongrRight fun _ : Fin n => Complex.measurableEquivRealProd)
      volume volume :=
    MeasureTheory.volume_preserving_pi fun _ => Complex.volume_preserving_equiv_real_prod
  have h2 := MeasureTheory.volume_measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin n)
  have h3 := MeasureTheory.volume_measurePreserving_sumPiEquivProdPi_symm
    (fun _ : Fin n ⊕ Fin n => ℝ)
  have h4 := MeasureTheory.volume_measurePreserving_piCongrLeft
    (fun _ : Fin (n + n) => ℝ) finSumFinEquiv
  exact h4.comp (h3.comp (h2.comp h1))

private lemma heisenbergNormSq_complexPiEquivReal_symm {n : ℕ} (x : Fin (n + n) → ℝ) :
    heisenbergNormSq ((complexPiEquivReal n).symm x) = ∑ k : Fin (n + n), (x k) ^ 2 := by
  have heq : ∑ k : Fin (n + n), (x k) ^ 2 =
      ∑ j : Fin n, (x (finSumFinEquiv (Sum.inl j)) ^ 2 +
        x (finSumFinEquiv (Sum.inr j)) ^ 2) := by
    rw [← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type, Finset.sum_add_distrib]
  rw [heq, heisenbergNormSq_eq]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hz : (complexPiEquivReal n).symm x j =
      { re := x (finSumFinEquiv (Sum.inl j)), im := x (finSumFinEquiv (Sum.inr j)) } :=
    Complex.ext rfl rfl
  rw [hz, Complex.sq_norm, Complex.normSq_apply, sq, sq]

private lemma heisenbergSymplectic_complexPiEquivReal_symm {n : ℕ}
    (x y : Fin (n + n) → ℝ) :
    heisenbergSymplectic ((complexPiEquivReal n).symm x)
        ((complexPiEquivReal n).symm (fun k =>
          finSumFinEquiv.symm k |>.casesOn
            (fun j => y (finSumFinEquiv (Sum.inr j)))
            (fun j => -y (finSumFinEquiv (Sum.inl j))))) =
      ∑ k : Fin (n + n), y k * x k := by
  let ξ : Fin (n + n) → ℝ := fun k =>
    (finSumFinEquiv.symm k).casesOn
      (fun j => y (finSumFinEquiv (Sum.inr j)))
      (fun j => -y (finSumFinEquiv (Sum.inl j)))
  have hsum : ∑ k : Fin (n + n), y k * x k =
      ∑ j : Fin n, (y (finSumFinEquiv (Sum.inl j)) * x (finSumFinEquiv (Sum.inl j)) +
        y (finSumFinEquiv (Sum.inr j)) * x (finSumFinEquiv (Sum.inr j))) := by
    rw [← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type, Finset.sum_add_distrib]
  rw [hsum, heisenbergSymplectic_eq]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hz : (complexPiEquivReal n).symm x j =
      { re := x (finSumFinEquiv (Sum.inl j)), im := x (finSumFinEquiv (Sum.inr j)) } :=
    Complex.ext rfl rfl
  have hw0 : (complexPiEquivReal n).symm ξ j =
      { re := ξ (finSumFinEquiv (Sum.inl j)), im := ξ (finSumFinEquiv (Sum.inr j)) } :=
    Complex.ext rfl rfl
  have hw1 : ξ (finSumFinEquiv (Sum.inl j)) = y (finSumFinEquiv (Sum.inr j)) := by
    dsimp only [ξ]; rw [Equiv.symm_apply_apply]
  have hw2 : ξ (finSumFinEquiv (Sum.inr j)) = -y (finSumFinEquiv (Sum.inl j)) := by
    dsimp only [ξ]; rw [Equiv.symm_apply_apply]
  rw [hz, hw0, hw1, hw2, Complex.mul_im, Complex.conj_re, Complex.conj_im]
  ring

private lemma prod_tsum_fin : ∀ {n : ℕ} (g : Fin n → ℕ → ℝ),
    (∀ j k, 0 ≤ g j k) → (∀ j, Summable (g j)) →
    Summable (fun α : Fin n → ℕ => ∏ j : Fin n, g j (α j)) ∧
      (∑' α : Fin n → ℕ, ∏ j : Fin n, g j (α j)) = ∏ j : Fin n, ∑' k : ℕ, g j k
  | 0, _, _, _ => ⟨(hasSum_fintype _).summable, by simp⟩
  | m + 1, g, hnn, hsum => by
    let eqv : ℕ × (Fin m → ℕ) ≃ (Fin (m + 1) → ℕ) :=
      { toFun := fun p => Fin.cons p.1 p.2
        invFun := fun α => (α 0, Fin.tail α)
        left_inv := fun p => by ext <;> simp [Fin.tail]
        right_inv := fun α => by ext i; refine Fin.cases rfl (fun _ => rfl) i }
    let gtail : (Fin m → ℕ) → ℝ := fun α => ∏ j : Fin m, g j.succ (α j)
    have hgtail0 : ∀ α, 0 ≤ gtail α := fun α => Finset.prod_nonneg fun j _ => hnn j.succ (α j)
    have ih_m := prod_tsum_fin (fun j => g j.succ) (fun j k => hnn j.succ k)
      (fun j => hsum j.succ)
    have hprod_sum : Summable (fun p : ℕ × (Fin m → ℕ) => g 0 p.1 * gtail p.2) := by
      refine summable_of_sum_le (c := (∑' k, g 0 k) * (∑' α, gtail α))
        (fun p => mul_nonneg (hnn 0 p.1) (hgtail0 p.2)) fun s => ?_
      classical
      have hsub : s ⊆ s.image Prod.fst ×ˢ s.image Prod.snd := fun p hp =>
        Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hp, Finset.mem_image_of_mem _ hp⟩
      calc ∑ p ∈ s, g 0 p.1 * gtail p.2
          ≤ ∑ p ∈ s.image Prod.fst ×ˢ s.image Prod.snd, g 0 p.1 * gtail p.2 :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun p _ _ =>
              mul_nonneg (hnn 0 p.1) (hgtail0 p.2)
        _ = (∑ k ∈ s.image Prod.fst, g 0 k) * (∑ α ∈ s.image Prod.snd, gtail α) := by
            rw [Finset.sum_product, Finset.sum_mul]
            refine Finset.sum_congr rfl fun k _ => by dsimp only; rw [← Finset.mul_sum]
        _ ≤ (∑' k, g 0 k) * (∑' α, gtail α) :=
            mul_le_mul ((hsum 0).sum_le_tsum _ fun k _ => hnn 0 k)
              (ih_m.1.sum_le_tsum _ fun α _ => hgtail0 α)
              (Finset.sum_nonneg fun α _ => hgtail0 α) (tsum_nonneg (hnn 0))
    have heqv_prod (k : ℕ) (α : Fin m → ℕ) :
        (∏ j : Fin (m + 1), g j (eqv (k, α) j)) = g 0 k * gtail α := by
      rw [Fin.prod_univ_succ]; rfl
    have h_eqv_sum : Summable (fun α : Fin (m + 1) → ℕ => ∏ j : Fin (m + 1), g j (α j)) := by
      rw [← eqv.summable_iff]; exact hprod_sum.congr fun p => (heqv_prod p.1 p.2).symm
    refine ⟨h_eqv_sum, ?_⟩
    rw [← eqv.tsum_eq (fun α : Fin (m + 1) → ℕ => ∏ j : Fin (m + 1), g j (α j))]
    have hcongr : (∑' p : ℕ × (Fin m → ℕ), ∏ j : Fin (m + 1), g j (eqv p j)) =
        ∑' p : ℕ × (Fin m → ℕ), g 0 p.1 * gtail p.2 :=
      tsum_congr fun p => heqv_prod p.1 p.2
    rw [hcongr, ← (hsum 0).tsum_mul_tsum ih_m.1 hprod_sum, ih_m.2, Fin.prod_univ_succ]

private lemma prod_tsum_exp_div_factorial {n : ℕ} (r : ℝ) (w : Fin n → ℂ) :
    Summable (fun α : Fin n → ℕ =>
        Real.exp (-2 * r * (multiIndexLen α : ℝ)) *
          ∏ j : Fin n, (‖w j‖ ^ 2 / 2) ^ (α j) / ((α j).factorial : ℝ)) ∧
      (∑' α : Fin n → ℕ,
        Real.exp (-2 * r * (multiIndexLen α : ℝ)) *
          ∏ j : Fin n, (‖w j‖ ^ 2 / 2) ^ (α j) / ((α j).factorial : ℝ)) =
        Real.exp (Real.exp (-2 * r) / 2 * heisenbergNormSq w) := by
  let g1d : Fin n → ℕ → ℝ := fun j k =>
    (Real.exp (-2 * r) * (‖w j‖ ^ 2 / 2)) ^ k / (k.factorial : ℝ)
  have hg1d_nn (j : Fin n) (k : ℕ) : 0 ≤ g1d j k := by dsimp only [g1d]; positivity
  have hg1d_sum (j : Fin n) : Summable (g1d j) ∧
      (∑' k : ℕ, g1d j k) = Real.exp (Real.exp (-2 * r) * (‖w j‖ ^ 2 / 2)) := by
    refine ⟨Real.summable_pow_div_factorial _, ?_⟩
    nth_rw 1 [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  have heq (α : Fin n → ℕ) :
      Real.exp (-2 * r * (multiIndexLen α : ℝ)) *
          ∏ j : Fin n, (‖w j‖ ^ 2 / 2) ^ (α j) / ((α j).factorial : ℝ) =
        ∏ j : Fin n, g1d j (α j) := by
    have hexp : Real.exp (-2 * r * (multiIndexLen α : ℝ)) =
        ∏ j : Fin n, (Real.exp (-2 * r)) ^ (α j) := by
      simp_rw [← Real.exp_nat_mul]
      rw [← Real.exp_sum, multiIndexLen_def]
      congr 1
      push_cast
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => mul_comm _ _
    rw [hexp, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => by
      dsimp only [g1d]; rw [mul_pow]; ring
  have hprod := prod_tsum_fin g1d hg1d_nn fun j => (hg1d_sum j).1
  simp_rw [heq]
  refine ⟨hprod.1, hprod.2.trans ?_⟩
  simp_rw [fun j => (hg1d_sum j).2]
  rw [← Real.exp_sum, heisenbergNormSq_eq]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => by ring

private lemma theorem_2_1_unit {n : ℕ} (hn : 0 < n) {g : (Fin n → ℂ) → ℂ}
    (hg_meas : AEStronglyMeasurable g volume) {a b C : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hab : 1 / 4 < a * Real.tanh (b / 2))
    (hg : ∀ z : Fin n → ℂ, ‖g z‖ ≤ C * Real.exp (-a * heisenbergNormSq z))
    (hs : IsHilbertSchmidtExpWeighted n 1 b (weylTransform n 1 g)) :
    g =ᵐ[volume] 0 := by
  have hC : 0 ≤ C := by
    have h0 := hg 0
    simpa [heisenbergNormSq_zero] using (norm_nonneg _).trans h0
  rcases hs with ⟨T, hT_hs, hT_eq⟩
  have hT_op (β : Fin n → ℕ) :
      ‖weylTransform n 1 g (hermiteFunLp n 1 β)‖ ≤
        ‖T‖ * Real.exp (-b * ((2 * multiIndexLen β + n : ℕ) : ℝ)) := by
    have hβ := hT_eq β
    rw [abs_one] at hβ
    have hinv : weylTransform n 1 g (hermiteFunLp n 1 β) =
        (Real.exp (-b * ((2 * multiIndexLen β + n : ℕ) : ℝ)) : ℂ) •
          T (hermiteFunLp n 1 β) := by
      rw [hβ, smul_smul, ← Complex.ofReal_mul, mul_one, ← Real.exp_add, neg_mul, neg_add_cancel,
        Real.exp_zero, Complex.ofReal_one, one_smul]
    rw [hinv, norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    have h1 : ‖T (hermiteFunLp n 1 β)‖ ≤ ‖T‖ * ‖hermiteFunLp n 1 β‖ := T.le_opNorm _
    have h2 : ‖hermiteFunLp n 1 β‖ = 1 := (orthonormal_hermiteFunLp (n := n) one_ne_zero).1 β
    rw [h2, mul_one] at h1
    nlinarith [Real.exp_pos (-b * ((2 * multiIndexLen β + n : ℕ) : ℝ))]
  have hslice_zero (m : Fin n → ℤ) : polyradialSlice g m =ᵐ[volume] 0 := by
    let gm := polyradialSlice g m
    have hgm_meas := polyradialSlice_aestronglyMeasurable hg_meas ha hg m
    have hgm_bd := polyradialSlice_bound hg m
    have hgm_int : Integrable gm volume := integrable_of_gaussian_c hgm_meas ha hgm_bd
    let M_m : ℝ := ‖T‖ * Real.exp (b * ∑ j : Fin n, ((m j).natAbs : ℝ))
    have hMm : 0 ≤ M_m := by positivity
    have hdiag_upper (w : Fin n → ℂ) :
        ‖⟪schrodingerRep n 1 ⟨w, 0⟩ (hermiteFunLp n 1 0),
          weylTransform n 1 gm (schrodingerRep n 1 ⟨w, 0⟩ (hermiteFunLp n 1 0))⟫_ℂ‖ ≤
          M_m * Real.exp (-((1 - Real.exp (-2 * b)) / 2) * heisenbergNormSq w) := by
      let bH := hermiteBasis n 1 one_ne_zero
      let ψw := schrodingerRep n 1 ⟨w, 0⟩ (hermiteFunLp n 1 0)
      let A := weylTransform n 1 gm
      have hsum1 := bH.hasSum_inner_mul_inner ψw (A ψw)
      have hinner_A (α : Fin n → ℕ) :
          ⟪bH α, A ψw⟫_ℂ = ∑' β : Fin n → ℕ, ⟪bH α, A (bH β)⟫_ℂ * ⟪bH β, ψw⟫_ℂ := by
        have hrep := bH.hasSum_repr ψw
        have hA := hrep.mapL A
        have hI := hA.mapL (innerSL ℂ (bH α))
        simp only [map_smul, innerSL_apply_apply, bH.repr_apply_apply,
          smul_eq_mul, mul_comm] at hI
        exact hI.tsum_eq.symm
      have hterm_single (α : Fin n → ℕ) :
          ‖⟪ψw, bH α⟫_ℂ * ⟪bH α, A ψw⟫_ℂ‖ ≤
            (M_m / 2) * Real.exp (-heisenbergNormSq w / 2) *
              (Real.exp (-2 * b * (multiIndexLen α : ℝ)) *
                ∏ j : Fin n, (‖w j‖ ^ 2 / 2) ^ (α j) / ((α j).factorial : ℝ) +
              if hpos : ∀ j : Fin n, 0 ≤ (α j : ℤ) + m j then
                Real.exp (-2 * b * (multiIndexLen (fun j => ((α j : ℤ) + m j).toNat) : ℝ)) *
                  ∏ j : Fin n, (‖w j‖ ^ 2 / 2) ^ (((α j : ℤ) + m j).toNat) /
                    ((((α j : ℤ) + m j).toNat).factorial : ℝ)
              else 0) := by
        have hmat (β : Fin n → ℕ) :
            ⟪bH α, A (bH β)⟫_ℂ =
              if ∀ j : Fin n, (β j : ℤ) - (α j : ℤ) = m j then
                ⟪hermiteFunLp n 1 α, weylTransform n 1 g (hermiteFunLp n 1 β)⟫_ℂ
              else 0 := by
          simpa [bH, coe_hermiteBasis, A] using polyradialSlice_matrix hg_meas ha hg m α β
        by_cases hpos : ∀ j : Fin n, 0 ≤ (α j : ℤ) + m j
        · let β₀ : Fin n → ℕ := fun j => ((α j : ℤ) + m j).toNat
          have hβ₀_eq (j : Fin n) : (β₀ j : ℤ) - (α j : ℤ) = m j := by
            dsimp only [β₀]
            rw [Int.toNat_of_nonneg (hpos j)]
            ring
          have huniq (β : Fin n → ℕ) :
              (∀ j : Fin n, (β j : ℤ) - (α j : ℤ) = m j) ↔ β = β₀ := by
            constructor
            · intro h; ext j
              have h1 := h j
              have h2 := hβ₀_eq j
              omega
            · rintro rfl; exact hβ₀_eq
          have hinner_eq' : ⟪bH α, A ψw⟫_ℂ =
              ⟪hermiteFunLp n 1 α, weylTransform n 1 g (hermiteFunLp n 1 β₀)⟫_ℂ *
                ⟪bH β₀, ψw⟫_ℂ := by
            rw [hinner_A α]
            rw [tsum_eq_single β₀]
            · simp [hmat β₀, hβ₀_eq]
            · intro β hβ
              rw [hmat β]
              have hnot : ¬ ∀ j : Fin n, (β j : ℤ) - (α j : ℤ) = m j :=
                fun hc => hβ ((huniq β).mp hc)
              simp only [hnot, reduceIte, zero_mul]
          rw [hinner_eq', norm_mul, norm_mul]
          have hmat_bd :
              ‖⟪hermiteFunLp n 1 α, weylTransform n 1 g (hermiteFunLp n 1 β₀)⟫_ℂ‖ ≤
                ‖T‖ * Real.exp (-b * ((2 * multiIndexLen β₀ + n : ℕ) : ℝ)) := by
            have h1 := norm_inner_le_norm (𝕜 := ℂ) (hermiteFunLp n 1 α)
              (weylTransform n 1 g (hermiteFunLp n 1 β₀))
            have ha1 : ‖hermiteFunLp n 1 α‖ = 1 :=
              (orthonormal_hermiteFunLp (n := n) one_ne_zero).1 α
            rw [ha1, one_mul] at h1
            exact h1.trans (hT_op β₀)
          have hcoh1 : ‖⟪ψw, bH α⟫_ℂ‖ =
              Real.exp (-heisenbergNormSq w / 4) *
                ∏ j : Fin n, (‖w j‖ / Real.sqrt 2) ^ (α j) / Real.sqrt ((α j).factorial : ℝ) := by
            dsimp only [ψw, bH]
            rw [coe_hermiteBasis, inner_coherent_hermite, norm_mul, Complex.norm_exp, norm_prod]
            congr 1
            · rw [show (-((heisenbergNormSq w / 4 : ℝ) : ℂ)).re = -heisenbergNormSq w / 4 by
                norm_cast; ring]
            · refine Finset.prod_congr rfl fun j _ => ?_
              rw [norm_div, norm_pow, norm_div, norm_mul, norm_neg, Complex.norm_I, one_mul,
                Complex.norm_conj, Complex.norm_real, Complex.norm_real,
                Real.norm_of_nonneg (Real.sqrt_nonneg _),
                Real.norm_of_nonneg (Real.sqrt_nonneg _)]
          have hcoh2 : ‖⟪bH β₀, ψw⟫_ℂ‖ =
              Real.exp (-heisenbergNormSq w / 4) *
                ∏ j : Fin n, (‖w j‖ / Real.sqrt 2) ^ (β₀ j) /
                  Real.sqrt ((β₀ j).factorial : ℝ) := by
            dsimp only [ψw, bH]
            rw [coe_hermiteBasis, inner_hermite_coherent, norm_mul, Complex.norm_exp, norm_prod]
            congr 1
            · rw [show (-((heisenbergNormSq w / 4 : ℝ) : ℂ)).re = -heisenbergNormSq w / 4 by
                norm_cast; ring]
            · refine Finset.prod_congr rfl fun j _ => ?_
              rw [norm_div, norm_pow, norm_div, norm_mul, Complex.norm_I, one_mul,
                Complex.norm_real, Complex.norm_real,
                Real.norm_of_nonneg (Real.sqrt_nonneg _),
                Real.norm_of_nonneg (Real.sqrt_nonneg _)]
          have hexp_split : Real.exp (-b * ((2 * multiIndexLen β₀ + n : ℕ) : ℝ)) ≤
              Real.exp (b * ∑ j : Fin n, ((m j).natAbs : ℝ)) *
                Real.exp (-b * (multiIndexLen α : ℝ)) *
                Real.exp (-b * (multiIndexLen β₀ : ℝ)) := by
            rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
            have hle_j (j : Fin n) : (α j : ℝ) ≤ (β₀ j : ℝ) + ((m j).natAbs : ℝ) := by
              have hz : (α j : ℤ) ≤ (β₀ j : ℤ) + ((m j).natAbs : ℤ) := by
                have h2 := hβ₀_eq j
                omega
              exact_mod_cast hz
            have hsum_le : (multiIndexLen α : ℝ) ≤
                (multiIndexLen β₀ : ℝ) + ∑ j : Fin n, ((m j).natAbs : ℝ) := by
              rw [multiIndexLen_def, multiIndexLen_def]
              push_cast
              rw [← Finset.sum_add_distrib]
              exact Finset.sum_le_sum fun j _ => hle_j j
            push_cast
            nlinarith [hb]
          let uα : ℝ := Real.exp (-b * (multiIndexLen α : ℝ)) *
            ∏ j : Fin n, (‖w j‖ / Real.sqrt 2) ^ (α j) / Real.sqrt ((α j).factorial : ℝ)
          let vβ : ℝ := Real.exp (-b * (multiIndexLen β₀ : ℝ)) *
            ∏ j : Fin n, (‖w j‖ / Real.sqrt 2) ^ (β₀ j) / Real.sqrt ((β₀ j).factorial : ℝ)
          have ham : uα * vβ ≤ (uα ^ 2 + vβ ^ 2) / 2 := by nlinarith [sq_nonneg (uα - vβ)]
          have hu2 : uα ^ 2 = Real.exp (-2 * b * (multiIndexLen α : ℝ)) *
              ∏ j : Fin n, (‖w j‖ ^ 2 / 2) ^ (α j) / ((α j).factorial : ℝ) := by
            dsimp only [uα]
            rw [mul_pow, ← Real.exp_nat_mul, ← Finset.prod_pow]
            congr 1
            · congr 1; push_cast; ring
            · refine Finset.prod_congr rfl fun j _ => ?_
              rw [div_pow, ← pow_mul, mul_comm (α j) 2, pow_mul, div_pow,
                Real.sq_sqrt (by norm_num), Real.sq_sqrt (Nat.cast_nonneg _)]
          have hv2 : vβ ^ 2 = Real.exp (-2 * b * (multiIndexLen β₀ : ℝ)) *
              ∏ j : Fin n, (‖w j‖ ^ 2 / 2) ^ (β₀ j) / ((β₀ j).factorial : ℝ) := by
            dsimp only [vβ]
            rw [mul_pow, ← Real.exp_nat_mul, ← Finset.prod_pow]
            congr 1
            · congr 1; push_cast; ring
            · refine Finset.prod_congr rfl fun j _ => ?_
              rw [div_pow, ← pow_mul, mul_comm (β₀ j) 2, pow_mul, div_pow,
                Real.sq_sqrt (by norm_num), Real.sq_sqrt (Nat.cast_nonneg _)]
          have hterm1 : ‖⟪ψw, bH α⟫_ℂ‖ *
                (‖⟪hermiteFunLp n 1 α, weylTransform n 1 g (hermiteFunLp n 1 β₀)⟫_ℂ‖ *
                ‖⟪bH β₀, ψw⟫_ℂ‖) ≤
              M_m * Real.exp (-heisenbergNormSq w / 2) * (uα * vβ) := by
            have h1 := mul_le_mul hmat_bd (le_of_eq hcoh2) (norm_nonneg _)
              (mul_nonneg (norm_nonneg T) (Real.exp_pos _).le)
            have h2 := mul_le_mul (le_of_eq hcoh1) h1 (mul_nonneg (norm_nonneg _) (norm_nonneg _))
              (by positivity)
            refine h2.trans ?_
            have hexp_w : Real.exp (-heisenbergNormSq w / 4) *
                Real.exp (-heisenbergNormSq w / 4) =
                Real.exp (-heisenbergNormSq w / 2) := by
              rw [← Real.exp_add]; congr 1; ring
            calc (Real.exp (-heisenbergNormSq w / 4) *
                    ∏ j : Fin n, (‖w j‖ / Real.sqrt 2) ^ (α j) /
                      Real.sqrt ((α j).factorial : ℝ)) *
                  (‖T‖ * Real.exp (-b * ((2 * multiIndexLen β₀ + n : ℕ) : ℝ)) *
                    (Real.exp (-heisenbergNormSq w / 4) *
                      ∏ j : Fin n, (‖w j‖ / Real.sqrt 2) ^ (β₀ j) /
                        Real.sqrt ((β₀ j).factorial : ℝ)))
                ≤ (Real.exp (-heisenbergNormSq w / 4) *
                    ∏ j : Fin n, (‖w j‖ / Real.sqrt 2) ^ (α j) /
                      Real.sqrt ((α j).factorial : ℝ)) *
                  (‖T‖ * (Real.exp (b * ∑ j : Fin n, ((m j).natAbs : ℝ)) *
                    Real.exp (-b * (multiIndexLen α : ℝ)) *
                    Real.exp (-b * (multiIndexLen β₀ : ℝ))) *
                    (Real.exp (-heisenbergNormSq w / 4) *
                      ∏ j : Fin n, (‖w j‖ / Real.sqrt 2) ^ (β₀ j) /
                        Real.sqrt ((β₀ j).factorial : ℝ))) := by
                  gcongr
              _ = M_m * Real.exp (-heisenbergNormSq w / 2) * (uα * vβ) := by
                  dsimp only [M_m, uα, vβ]
                  rw [← hexp_w]; ring
          refine hterm1.trans ?_
          split_ifs
          rw [← hu2, ← hv2]
          calc M_m * Real.exp (-heisenbergNormSq w / 2) * (uα * vβ)
              ≤ M_m * Real.exp (-heisenbergNormSq w / 2) * ((uα ^ 2 + vβ ^ 2) / 2) := by
                gcongr
            _ = (M_m / 2) * Real.exp (-heisenbergNormSq w / 2) * (uα ^ 2 + vβ ^ 2) := by ring
        · have hzero_A : ⟪bH α, A ψw⟫_ℂ = 0 := by
            rw [hinner_A α]
            have h0 (β : Fin n → ℕ) : ⟪bH α, A (bH β)⟫_ℂ * ⟪bH β, ψw⟫_ℂ = 0 := by
              rw [hmat β]
              have hnot : ¬ ∀ j : Fin n, (β j : ℤ) - (α j : ℤ) = m j := by
                intro hc
                obtain ⟨j, hj⟩ := not_forall.mp hpos
                have h1 := hc j
                omega
              simp only [hnot, reduceIte, zero_mul]
            simp_rw [h0]
            exact tsum_zero
          rw [hzero_A, mul_zero, norm_zero]
          split_ifs
          rw [add_zero]; positivity
      let F1 : (Fin n → ℕ) → ℝ := fun α =>
        Real.exp (-2 * b * (multiIndexLen α : ℝ)) *
          ∏ j : Fin n, (‖w j‖ ^ 2 / 2) ^ (α j) / ((α j).factorial : ℝ)
      let shift : (Fin n → ℕ) → (Fin n → ℕ) := fun α j => ((α j : ℤ) + m j).toNat
      let F2 : (Fin n → ℕ) → ℝ := fun α =>
        if ∀ j : Fin n, 0 ≤ (α j : ℤ) + m j then F1 (shift α) else 0
      have hF1 := prod_tsum_exp_div_factorial b w
      have hF1_sum : Summable F1 := hF1.1
      have h_inj : ∀ α₁ α₂ : Fin n → ℕ, (∀ j, 0 ≤ (α₁ j : ℤ) + m j) →
          (∀ j, 0 ≤ (α₂ j : ℤ) + m j) → shift α₁ = shift α₂ → α₁ = α₂ := by
        intro α₁ α₂ h1 h2 heq
        ext j
        have hj := congrArg (Int.ofNat) (congrFun heq j)
        dsimp only [shift] at hj
        rw [Int.ofNat_eq_natCast, Int.ofNat_eq_natCast, Int.toNat_of_nonneg (h1 j),
          Int.toNat_of_nonneg (h2 j)] at hj
        omega
      have hF2_sum_le (s : Finset (Fin n → ℕ)) :
          ∑ α ∈ s, F2 α ≤ ∑' β : Fin n → ℕ, F1 β := by
        let s' := s.filter (fun α => ∀ j : Fin n, 0 ≤ (α j : ℤ) + m j)
        calc ∑ α ∈ s, F2 α
            = ∑ α ∈ s', F1 (shift α) := by rw [Finset.sum_filter]
          _ = ∑ β ∈ s'.image shift, F1 β := by
              rw [Finset.sum_image (fun α₁ h1 α₂ h2 heq =>
                h_inj α₁ α₂ (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2 heq)]
          _ ≤ ∑' β : Fin n → ℕ, F1 β := hF1_sum.sum_le_tsum _ fun _ _ => by positivity
      have hF2_sum : Summable F2 :=
        summable_of_sum_le (fun α => by dsimp only [F2]; split_ifs <;> positivity) hF2_sum_le
      have hF2_le : ∑' α : Fin n → ℕ, F2 α ≤ ∑' β : Fin n → ℕ, F1 β :=
        hF2_sum.tsum_le_of_sum_le hF2_sum_le
      let S := fun α : Fin n → ℕ =>
        (M_m / 2) * Real.exp (-heisenbergNormSq w / 2) * (F1 α + F2 α)
      have hS_sum : Summable S := (hF1_sum.add hF2_sum).mul_left _
      have hnorm_sum : Summable (fun α : Fin n → ℕ => ‖⟪ψw, bH α⟫_ℂ * ⟪bH α, A ψw⟫_ℂ‖) :=
        Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_single hS_sum
      calc ‖⟪ψw, A ψw⟫_ℂ‖
          = ‖∑' α : Fin n → ℕ, ⟪ψw, bH α⟫_ℂ * ⟪bH α, A ψw⟫_ℂ‖ := by rw [← hsum1.tsum_eq]
        _ ≤ ∑' α : Fin n → ℕ, ‖⟪ψw, bH α⟫_ℂ * ⟪bH α, A ψw⟫_ℂ‖ := norm_tsum_le_tsum_norm hnorm_sum
        _ ≤ ∑' α : Fin n → ℕ, S α := hnorm_sum.tsum_le_tsum hterm_single hS_sum
        _ = (M_m / 2) * Real.exp (-heisenbergNormSq w / 2) *
              ((∑' α : Fin n → ℕ, F1 α) + ∑' α : Fin n → ℕ, F2 α) := by
            dsimp only [S]; rw [tsum_mul_left, hF1_sum.tsum_add hF2_sum]
        _ ≤ (M_m / 2) * Real.exp (-heisenbergNormSq w / 2) *
              ((∑' α : Fin n → ℕ, F1 α) + ∑' β : Fin n → ℕ, F1 β) := by
            gcongr
        _ = M_m * Real.exp (-heisenbergNormSq w / 2) *
              Real.exp (Real.exp (-2 * b) / 2 * heisenbergNormSq w) := by
            rw [hF1.2]; ring
        _ = M_m * Real.exp (-((1 - Real.exp (-2 * b)) / 2) * heisenbergNormSq w) := by
            rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    have hdiag_fourier (w : Fin n → ℂ) :
        ⟪schrodingerRep n 1 ⟨w, 0⟩ (hermiteFunLp n 1 0),
          weylTransform n 1 gm (schrodingerRep n 1 ⟨w, 0⟩ (hermiteFunLp n 1 0))⟫_ℂ =
          ∫ z : Fin n → ℂ,
            Complex.exp (Complex.I * (heisenbergSymplectic z w : ℂ)) *
              (Complex.exp (-((heisenbergNormSq z / 4 : ℝ) : ℂ)) * gm z) := by
      rw [inner_weylTransform hgm_int]
      refine integral_congr_ae (.of_forall fun z => ?_)
      dsimp only
      rw [schrodingerRep_inner, ← ContinuousLinearMap.comp_apply, ← schrodingerRep_mul,
        ← ContinuousLinearMap.comp_apply, ← schrodingerRep_mul]
      have hmul : (⟨w, 0⟩ : HeisenbergGroup n)⁻¹ * ⟨z, 0⟩ * ⟨w, 0⟩ =
          ⟨z, heisenbergSymplectic z w⟩ := by
        ext j
        · simp [add_assoc]
        · simp only [HeisenbergGroup.mul_s, HeisenbergGroup.mul_z, HeisenbergGroup.inv_s,
            HeisenbergGroup.inv_z, neg_zero, zero_add, add_zero, heisenbergSymplectic_neg_left,
            heisenbergSymplectic_add_left, heisenbergSymplectic_self]
          have hskew := heisenbergSymplectic_skew z w
          linarith
      change gm z * ⟪hermiteFunLp n 1 0,
          schrodingerRep n 1 ((⟨w, 0⟩ : HeisenbergGroup n)⁻¹ * ⟨z, 0⟩ * ⟨w, 0⟩)
            (hermiteFunLp n 1 0)⟫_ℂ = _
      rw [hmul, inner_vacuum_coherent]
      ring
    let e := complexPiEquivReal n
    let hm : (Fin (n + n) → ℝ) → ℂ := fun x =>
      Complex.exp (-((heisenbergNormSq (e.symm x) / 4 : ℝ) : ℂ)) * gm (e.symm x)
    have hmp := measurePreserving_complexPiEquivReal n
    have hm_meas : AEStronglyMeasurable hm volume := by
      have hc : Continuous (fun x : Fin (n + n) → ℝ =>
          Complex.exp (-((heisenbergNormSq (e.symm x) / 4 : ℝ) : ℂ))) := by
        have hns : Continuous (fun x : Fin (n + n) → ℝ => heisenbergNormSq (e.symm x)) := by
          dsimp only [e]
          simp_rw [heisenbergNormSq_complexPiEquivReal_symm]
          fun_prop
        fun_prop (disch := exact hns)
      exact hc.aestronglyMeasurable.mul
        (hgm_meas.comp_quasiMeasurePreserving hmp.symm.quasiMeasurePreserving)
    let α' : ℝ := a + 1 / 4
    let β' : ℝ := (1 - Real.exp (-2 * b)) / 2
    let C' : ℝ := max C M_m
    have hα' : 0 < α' := by positivity
    have hβ' : 0 < β' := by
      have : Real.exp (-2 * b) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
      dsimp only [β']; linarith
    have hC' : 0 ≤ C' := le_max_of_le_left hC
    have hαβ' : 1 / 4 < α' * β' := by
      let t : ℝ := Real.exp (-b)
      have ht0 : 0 < t := Real.exp_pos _
      have ht1 : t < 1 := Real.exp_lt_one_iff.mpr (by linarith)
      have htanh : Real.tanh (b / 2) = (1 - t) / (1 + t) := by
        rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
        have hexp : Real.exp (-(b / 2)) = t * Real.exp (b / 2) := by
          dsimp only [t]; rw [← Real.exp_add]; congr 1; ring
        have hpos : Real.exp (b / 2) ≠ 0 := Real.exp_ne_zero _
        rw [hexp]
        field_simp [hpos]
      have h1t : 0 < 1 + t := by linarith
      rw [htanh] at hab
      have hlt : 1 + t < 4 * a * (1 - t) := by
        have h1 := mul_lt_mul_of_pos_right hab h1t
        have h2 : a * ((1 - t) / (1 + t)) * (1 + t) = a * (1 - t) := by
          field_simp [h1t.ne']
        linarith
      have hexp2 : Real.exp (-2 * b) = t ^ 2 := by
        dsimp only [t]; rw [← Real.exp_nat_mul]; congr 1; ring
      have hmul : (1 + t) * (1 + t) < 4 * a * (1 - t ^ 2) := by
        nlinarith [hlt, h1t]
      have hsub : 4 * a * (1 - t ^ 2) + (1 - t ^ 2) > 2 + 2 * t := by nlinarith
      have hfinal : 1 / 4 < (a + 1 / 4) * ((1 - t ^ 2) / 2) := by nlinarith [ht0]
      dsimp only [α', β']
      rw [hexp2]
      exact hfinal
    have hm_bd (x : Fin (n + n) → ℝ) :
        ‖hm x‖ ≤ C' * Real.exp (-α' * ∑ k : Fin (n + n), (x k) ^ 2) := by
      dsimp only [hm]
      rw [norm_mul, Complex.norm_exp]
      have hre : (-((heisenbergNormSq (e.symm x) / 4 : ℝ) : ℂ)).re =
          -(heisenbergNormSq (e.symm x) / 4) := by norm_cast
      rw [hre]
      calc Real.exp (-(heisenbergNormSq (e.symm x) / 4)) * ‖gm (e.symm x)‖
          ≤ Real.exp (-(heisenbergNormSq (e.symm x) / 4)) *
              (C * Real.exp (-a * heisenbergNormSq (e.symm x))) := by
            gcongr; exact hgm_bd (e.symm x)
        _ = C * Real.exp (-α' * ∑ k : Fin (n + n), (x k) ^ 2) := by
            rw [mul_left_comm, ← Real.exp_add, heisenbergNormSq_complexPiEquivReal_symm]
            congr 2; dsimp only [α']; ring
        _ ≤ C' * Real.exp (-α' * ∑ k : Fin (n + n), (x k) ^ 2) := by
            gcongr; exact le_max_left _ _
    have hm_F (ξ : Fin (n + n) → ℝ) :
        ‖∫ x : Fin (n + n) → ℝ,
            Complex.exp (Complex.I * ((∑ k : Fin (n + n), ξ k * x k : ℝ) : ℂ)) * hm x‖ ≤
          C' * Real.exp (-β' * ∑ k : Fin (n + n), (ξ k) ^ 2) := by
      let y : Fin (n + n) → ℝ := fun k =>
        (finSumFinEquiv.symm k).casesOn
          (fun j => ξ (finSumFinEquiv (Sum.inr j)))
          (fun j => -ξ (finSumFinEquiv (Sum.inl j)))
      let w : Fin n → ℂ := e.symm y
      have hsymp_eq (x : Fin (n + n) → ℝ) :
          heisenbergSymplectic (e.symm x) w = ∑ k : Fin (n + n), ξ k * x k := by
        dsimp only [w, y, e]
        exact heisenbergSymplectic_complexPiEquivReal_symm x ξ
      have hnorm_w : heisenbergNormSq w = ∑ k : Fin (n + n), (ξ k) ^ 2 := by
        dsimp only [w, e]
        have hrhs : ∑ k : Fin (n + n), (ξ k) ^ 2 =
            (∑ a₁ : Fin n, ξ (finSumFinEquiv (Sum.inl a₁)) ^ 2) +
              ∑ a₂ : Fin n, ξ (finSumFinEquiv (Sum.inr a₂)) ^ 2 := by
          rw [← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]
        rw [heisenbergNormSq_complexPiEquivReal_symm, ← Equiv.sum_comp finSumFinEquiv,
          Fintype.sum_sum_type, hrhs]
        simp only [y, Equiv.symm_apply_apply, neg_sq]
        rw [add_comm]
      have hF_eq : ∫ x : Fin (n + n) → ℝ,
            Complex.exp (Complex.I * ((∑ k : Fin (n + n), ξ k * x k : ℝ) : ℂ)) * hm x =
          ⟪schrodingerRep n 1 ⟨w, 0⟩ (hermiteFunLp n 1 0),
            weylTransform n 1 gm (schrodingerRep n 1 ⟨w, 0⟩ (hermiteFunLp n 1 0))⟫_ℂ := by
        rw [hdiag_fourier w, ← hmp.symm.integral_comp']
        refine integral_congr_ae (.of_forall fun x => ?_)
        dsimp only [hm]; rw [hsymp_eq x]
      rw [hF_eq]
      refine (hdiag_upper w).trans ?_
      rw [hnorm_w]
      gcongr
      exact le_max_right _ _
    have hm_zero : hm =ᵐ[volume] 0 :=
      hardy_fin_gt (by omega) hm_meas hα' hβ' hC' hαβ' hm_bd hm_F
    have hgm_zero : gm =ᵐ[volume] 0 := by
      have hcomp := hmp.quasiMeasurePreserving.ae_eq_comp hm_zero
      filter_upwards [hcomp] with z hz
      have hexp_ne : Complex.exp (-((heisenbergNormSq z / 4 : ℝ) : ℂ)) ≠ 0 :=
        Complex.exp_ne_zero _
      simpa [hm, e, hexp_ne] using hz
    exact hgm_zero
  exact ae_zero_of_polyradialSlices_zero hg_meas ha hg hslice_zero

/-! ### 3. Main Theorem for General $\lambda > 0$ (Theorem 2.1) -/

/-- **Theorem 2.1** (`main.tex:249-252`, Hardy's theorem for the Weyl transform $\pi_\lambda$):
For $\lambda > 0$ and $n \ge 1$, if $g : \mathbb{C}^n \to \mathbb{C}$ is measurable with
$|g(z)| \le C e^{-a \lambda |z|^2}$ and $\pi_\lambda(g) e^{b H(\lambda)}$ is Hilbert–Schmidt
for some $b > 0$ satisfying $a \tanh(b \lambda / 2) > 1/4$, then $g = 0$ almost everywhere. -/
theorem theorem_2_1 {n : ℕ} (hn : 0 < n) {lam : ℝ} (hlam : 0 < lam) {g : (Fin n → ℂ) → ℂ}
    (hg_meas : AEStronglyMeasurable g volume) {a b C : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hab : 1 / 4 < a * Real.tanh (b * lam / 2))
    (hg : ∀ z : Fin n → ℂ, ‖g z‖ ≤ C * Real.exp (-a * lam * heisenbergNormSq z))
    (hs : IsHilbertSchmidtExpWeighted n lam b (weylTransform n lam g)) :
    g =ᵐ[volume] 0 := by
  let s : ℝ := Real.sqrt lam
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hlam
  let g1 : (Fin n → ℂ) → ℂ := fun w => ((lam⁻¹ ^ n : ℝ) : ℂ) * g ((s⁻¹ : ℝ) • w)
  have hmp_inv : QuasiMeasurePreserving (fun w : Fin n → ℂ => (s⁻¹ : ℝ) • w) volume volume := by
    refine ⟨(measurable_const_smul _).aemeasurable, ?_⟩
    rw [Measure.map_addHaar_smul volume (inv_ne_zero hs_pos.ne')]
    exact Measure.AbsolutelyContinuous.smul_left .rfl _
  have hg1_meas : AEStronglyMeasurable g1 volume :=
    (hg_meas.comp_quasiMeasurePreserving hmp_inv).const_mul _
  have hg1_bd (w : Fin n → ℂ) :
      ‖g1 w‖ ≤ (lam⁻¹ ^ n * C) * Real.exp (-a * heisenbergNormSq w) := by
    dsimp only [g1]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hnorm : heisenbergNormSq ((s⁻¹ : ℝ) • w) = lam⁻¹ * heisenbergNormSq w := by
      rw [heisenbergNormSq_eq, heisenbergNormSq_eq, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      change ‖(s⁻¹ : ℝ) • w j‖ ^ 2 = lam⁻¹ * ‖w j‖ ^ 2
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs_pos.le), mul_pow, inv_pow,
        Real.sq_sqrt hlam.le]
    calc lam⁻¹ ^ n * ‖g ((s⁻¹ : ℝ) • w)‖
        ≤ lam⁻¹ ^ n * (C * Real.exp (-a * lam * heisenbergNormSq ((s⁻¹ : ℝ) • w))) := by
          gcongr; exact hg _
      _ = (lam⁻¹ ^ n * C) * Real.exp (-a * heisenbergNormSq w) := by
          rw [hnorm, mul_assoc (lam⁻¹ ^ n)]
          congr 1
          congr 2
          field_simp [hlam.ne']
  have hg_int : Integrable g volume :=
    integrable_of_gaussian_c hg_meas (mul_pos ha hlam) (fun z => by
      simpa [mul_assoc, neg_mul] using hg z)
  have hg1_int : Integrable g1 volume := integrable_of_gaussian_c hg1_meas ha hg1_bd
  let D := dilationEquiv n hlam
  have hweyl_conj : weylTransform n 1 g1 =
      (D.symm.toContinuousLinearEquiv.toContinuousLinearMap).comp
        ((weylTransform n lam g).comp D.toContinuousLinearEquiv.toContinuousLinearMap) := by
    ext1 φ
    change weylTransform n 1 g1 φ = D.symm (weylTransform n lam g (D φ))
    rw [weylTransform_apply hg1_int φ, weylTransform_apply hg_int (D φ)]
    have hint : Integrable (fun z : Fin n → ℂ => g z • schrodingerRep n lam ⟨z, 0⟩ (D φ))
        volume := by
      refine (hg_int.norm.mul_const ‖D φ‖).mono' ?_ (.of_forall fun z => ?_)
      · exact hg_meas.smul (continuous_schrodingerRep_z lam (D φ)).aestronglyMeasurable
      · rw [norm_smul]
        exact mul_le_mul_of_nonneg_left (schrodingerRep_norm_le lam ⟨z, 0⟩ (D φ)) (norm_nonneg _)
    let Dinv : L2Rn n →L[ℂ] L2Rn n := D.symm.toContinuousLinearEquiv.toContinuousLinearMap
    change _ = Dinv (∫ z : Fin n → ℂ, g z • schrodingerRep n lam ⟨z, 0⟩ (D φ))
    rw [← Dinv.integral_comp_comm hint]
    have hcomp := Measure.integral_comp_smul_of_nonneg (μ := (volume : Measure (Fin n → ℂ)))
      (fun w : Fin n → ℂ => g1 w • schrodingerRep n 1 ⟨w, 0⟩ φ) s (hR := hs_pos.le)
    have hdim : Module.finrank ℝ (Fin n → ℂ) = 2 * n := by
      rw [Module.finrank_pi_fintype, Complex.finrank_real_complex, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
    rw [hdim, pow_mul, Real.sq_sqrt hlam.le] at hcomp
    have hsm : ((lam ^ n)⁻¹ : ℝ) • ∫ w : Fin n → ℂ, g1 w • schrodingerRep n 1 ⟨w, 0⟩ φ =
        ∫ z : Fin n → ℂ, g1 (s • z) • schrodingerRep n 1 ⟨s • z, 0⟩ φ := hcomp.symm
    have hintegrand (z : Fin n → ℂ) :
        Dinv (g z • schrodingerRep n lam ⟨z, 0⟩ (D φ)) =
          ((lam ^ n) : ℝ) • (g1 (s • z) • schrodingerRep n 1 ⟨s • z, 0⟩ φ) := by
      rw [map_smul]
      have hsch : Dinv (schrodingerRep n lam ⟨z, 0⟩ (D φ)) =
          schrodingerRep n 1 ⟨s • z, 0⟩ φ := dilationEquiv_schrodingerRep hlam z φ
      rw [hsch]
      dsimp only [g1]
      rw [inv_smul_smul₀ hs_pos.ne', ← algebraMap_smul ℂ (lam ^ n), smul_smul,
        Complex.coe_algebraMap]
      congr 1
      push_cast
      simp [hlam.ne']
    simp_rw [hintegrand]
    rw [integral_smul, ← hsm, smul_smul, mul_inv_cancel₀ (pow_ne_zero n hlam.ne'), one_smul]
  rcases hs with ⟨T, hT_hs, hT_eq⟩
  let T1 : L2Rn n →L[ℂ] L2Rn n :=
    (D.symm.toContinuousLinearEquiv.toContinuousLinearMap).comp
      (T.comp D.toContinuousLinearEquiv.toContinuousLinearMap)
  have hT1_hs : IsHilbertSchmidt n T1 := isHilbertSchmidt_conj D hT_hs
  have hs1 : IsHilbertSchmidtExpWeighted n 1 (b * lam) (weylTransform n 1 g1) := by
    refine ⟨T1, hT1_hs, fun α => ?_⟩
    rw [abs_of_pos hlam] at hT_eq
    rw [abs_one]
    have hD_α : D (hermiteFunLp n 1 α) = hermiteFunLp n lam α := dilationEquiv_hermite hlam α
    have h_op := hT_eq α
    rw [← hD_α] at h_op
    have hD1 : D (hermiteFunLp n 1 α) = D.toContinuousLinearEquiv.toContinuousLinearMap
        (hermiteFunLp n 1 α) := rfl
    dsimp only [T1]
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hweyl_conj,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, ← hD1, h_op, map_smul]
    congr 1
    ring
  have hab1 : 1 / 4 < a * Real.tanh ((b * lam) / 2) := by
    simpa [mul_div_assoc] using hab
  have hg1_zero : g1 =ᵐ[volume] 0 :=
    theorem_2_1_unit hn hg1_meas ha (mul_pos hb hlam) hab1 hg1_bd hs1
  have hmp_s : QuasiMeasurePreserving (fun z : Fin n → ℂ => (s : ℝ) • z) volume volume := by
    refine ⟨(measurable_const_smul _).aemeasurable, ?_⟩
    rw [Measure.map_addHaar_smul volume hs_pos.ne']
    exact Measure.AbsolutelyContinuous.smul_left .rfl _
  have hcomp := hmp_s.ae_eq_comp hg1_zero
  filter_upwards [hcomp] with z hz
  have hne : ((lam⁻¹ ^ n : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (pow_ne_zero n (inv_ne_zero hlam.ne'))
  have hz' : ((lam⁻¹ ^ n : ℝ) : ℂ) * g z = 0 := by
    simpa [g1, inv_smul_smul₀ hs_pos.ne'] using hz
  exact (mul_eq_zero.mp hz').resolve_left hne

end Papers.thangavelu_hardys_theorem_heisenberg_group_2001

end
