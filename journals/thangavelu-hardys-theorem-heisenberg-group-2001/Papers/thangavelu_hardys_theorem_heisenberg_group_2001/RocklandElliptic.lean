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

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Data.Finsupp.Defs
public import Mathlib.Data.Matrix.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.thangavelu_hardys_theorem_heisenberg_group_2001.Defs
public import Papers.thangavelu_hardys_theorem_heisenberg_group_2001.HermiteFunctions
public import Papers.thangavelu_hardys_theorem_heisenberg_group_2001.OperatorAction

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic.Linter.Style
import Papers.thangavelu_hardys_theorem_heisenberg_group_2001.HeatKernel
import Papers.thangavelu_hardys_theorem_heisenberg_group_2001.HeisenbergConv
import Papers.thangavelu_hardys_theorem_heisenberg_group_2001.HeisenbergHardy
import Papers.thangavelu_hardys_theorem_heisenberg_group_2001.HeisenbergUniqueness
import Papers.thangavelu_hardys_theorem_heisenberg_group_2001.MehlerHardy
import Papers.thangavelu_hardys_theorem_heisenberg_group_2001.SchrodingerRep
import Papers.thangavelu_hardys_theorem_heisenberg_group_2001.WeylHardy

/-!
# Rockland Operators on $H^n$ and Uniformly Elliptic Operators on $\mathbb{R}^n$ (Theorems 1.3–1.4)

This module formalizes **Theorem 1.3** (`main.tex:163-167`, `main.tex:277-313`) and
**Theorem 1.4** (`main.tex:179-186`, `main.tex:323-335`):

* **Hilbert–Schmidt invariance (`isHilbertSchmidt_iff_scaled`,
  `isHilbertSchmidt_of_basis_summable`)**:
  square-summability with respect to any rescaled Hermite basis $\{\Phi_\alpha^{|\lambda|}\}$ agrees
  with `IsHilbertSchmidt`, and square-summable basis images extend to Hilbert–Schmidt operators.
* **Finite-dimensional Hermite eigenspaces and ODE semigroup bounds**: forward exponential decay
  (`semigroup_norm_le_of_coercive`) and backward uniqueness/surjectivity
  (`semigroup_injective_surjective_of_ode`) on finite-dimensional eigenspaces $V_m(\lambda)$.
* **Theorem 1.3 (`theorem_1_3`, `theorem_1_3_eq_zero`)**: uncertainty principle for heat kernels
  $q_t$ of homogeneous degree-2 Rockland operators $L$ commuting with $\mathcal{L}$ and satisfying
  $\pi_\lambda(L) \ge c H(\lambda)$.
* **Theorem 1.4 (`theorem_1_4`, `theorem_1_4_eq_zero`)**: uncertainty principle for heat semigroups
  $e^{-tP}$ of second-order uniformly elliptic operators $P$ on $\mathbb{R}^n$ commuting with $H$
  and satisfying $P \ge c H$.
-/

public section

noncomputable section

open MeasureTheory Complex Real Set Filter Topology
open scoped ENNReal InnerProductSpace ComplexInnerProductSpace

namespace Papers.thangavelu_hardys_theorem_heisenberg_group_2001

/-! ### 1. Hilbert–Schmidt Basis Invariance and Operator Construction -/

lemma isHilbertSchmidt_iff_scaled {n : ℕ} {lam : ℝ} (hlam : lam ≠ 0)
    (T : L2Rn n →L[ℂ] L2Rn n) :
    IsHilbertSchmidt n T ↔
      Summable (fun α : Fin n → ℕ => ‖T (hermiteFunLp n |lam| α)‖ ^ 2) := by
  let hpos : 0 < |lam| := abs_pos.mpr hlam
  let U : L2Rn n ≃ₗᵢ[ℂ] L2Rn n := dilationEquiv n hpos
  let S : L2Rn n →L[ℂ] L2Rn n :=
    (U.symm.toContinuousLinearEquiv.toContinuousLinearMap).comp
      (T.comp U.toContinuousLinearEquiv.toContinuousLinearMap)
  have hnorm (α : Fin n → ℕ) :
      ‖S (hermiteFunLp n 1 α)‖ ^ 2 = ‖T (hermiteFunLp n |lam| α)‖ ^ 2 := by
    have hU : U (hermiteFunLp n 1 α) = hermiteFunLp n |lam| α :=
      dilationEquiv_hermite hpos α
    have hSn : ‖S (hermiteFunLp n 1 α)‖ = ‖T (hermiteFunLp n |lam| α)‖ := by
      dsimp only [S]
      simp only [ContinuousLinearMap.comp_apply, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
        ContinuousLinearEquiv.coe_coe]
      rw [hU, U.symm.norm_map]
    rw [hSn]
  constructor
  · intro hT
    have hS : IsHilbertSchmidt n S := isHilbertSchmidt_conj U hT
    exact hS.congr fun α => hnorm α
  · intro hsum
    have hS : IsHilbertSchmidt n S := hsum.congr fun α => (hnorm α).symm
    have hT' : IsHilbertSchmidt n
        ((U.symm.symm.toContinuousLinearEquiv.toContinuousLinearMap).comp
          (S.comp U.symm.toContinuousLinearEquiv.toContinuousLinearMap)) :=
      isHilbertSchmidt_conj U.symm hS
    refine hT'.congr fun α => ?_
    have heq :
        ((U.symm.symm.toContinuousLinearEquiv.toContinuousLinearMap).comp
          (S.comp U.symm.toContinuousLinearEquiv.toContinuousLinearMap)) (hermiteFunLp n 1 α) =
          T (hermiteFunLp n 1 α) := by
      dsimp only [S]
      simp only [ContinuousLinearMap.comp_apply, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
        ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.symm_symm]
      rw [U.apply_symm_apply, U.apply_symm_apply]
    rw [heq]

private lemma l2_inner_summable_bound {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (b : HilbertBasis ι ℂ E) (φ : E) :
    Summable (fun α : ι => ‖b.repr φ α‖ ^ 2) ∧
      ∑' α : ι, ‖b.repr φ α‖ ^ 2 = ‖φ‖ ^ 2 := by
  have hp := b.hasSum_inner_mul_inner φ φ
  have hsum : HasSum (fun α => ‖b.repr φ α‖ ^ 2) (‖φ‖ ^ 2) := by
    have h_of : HasSum (fun α => ((‖b.repr φ α‖ ^ 2 : ℝ) : ℂ)) ((‖φ‖ ^ 2 : ℝ) : ℂ) := by
      have hnorm : ((‖φ‖ ^ 2 : ℝ) : ℂ) = ⟪φ, φ⟫_ℂ := by
        rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
      rw [hnorm]
      refine hp.congr_fun fun α => ?_
      rw [b.repr_apply_apply φ α, ← inner_conj_symm (b α) φ, Complex.mul_conj,
        Complex.normSq_eq_norm_sq, Complex.norm_conj]
    exact hasSum_ofReal.mp h_of
  exact ⟨hsum.summable, hsum.tsum_eq⟩

lemma isHilbertSchmidt_of_basis_summable {n : ℕ} {lam : ℝ} (hlam : lam ≠ 0)
    (v : (Fin n → ℕ) → L2Rn n)
    (hv : Summable (fun α : Fin n → ℕ => ‖v α‖ ^ 2)) :
    ∃ T : L2Rn n →L[ℂ] L2Rn n,
      IsHilbertSchmidt n T ∧ ∀ α : Fin n → ℕ, T (hermiteFunLp n |lam| α) = v α := by
  let b := hermiteBasis n |lam| (abs_ne_zero.mpr hlam)
  let M : ℝ := Real.sqrt (∑' α : Fin n → ℕ, ‖v α‖ ^ 2)
  have hM_nn : 0 ≤ M := Real.sqrt_nonneg _
  have h_abs_sum (φ : L2Rn n) :
      Summable (fun α : Fin n → ℕ => ‖b.repr φ α‖ * ‖v α‖) ∧
        ∑' α : Fin n → ℕ, ‖b.repr φ α‖ * ‖v α‖ ≤ M * ‖φ‖ := by
    obtain ⟨hc_sum, hc_tsum⟩ := l2_inner_summable_bound b φ
    have hfin (s : Finset (Fin n → ℕ)) :
        ∑ α ∈ s, ‖b.repr φ α‖ * ‖v α‖ ≤ M * ‖φ‖ := by
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq s (fun α => ‖b.repr φ α‖) (fun α => ‖v α‖)
      have h1 : ∑ α ∈ s, ‖b.repr φ α‖ ^ 2 ≤ ‖φ‖ ^ 2 := by
        rw [← hc_tsum]
        exact hc_sum.sum_le_tsum s fun _ _ => sq_nonneg _
      have h2 : ∑ α ∈ s, ‖v α‖ ^ 2 ≤ ∑' α : Fin n → ℕ, ‖v α‖ ^ 2 :=
        hv.sum_le_tsum s fun _ _ => sq_nonneg _
      have hsq_le : (∑ α ∈ s, ‖b.repr φ α‖ * ‖v α‖) ^ 2 ≤ (M * ‖φ‖) ^ 2 := by
        have hMsq : M ^ 2 = ∑' α : Fin n → ℕ, ‖v α‖ ^ 2 :=
          Real.sq_sqrt (tsum_nonneg fun _ => sq_nonneg _)
        calc (∑ α ∈ s, ‖b.repr φ α‖ * ‖v α‖) ^ 2
            ≤ (∑ α ∈ s, ‖b.repr φ α‖ ^ 2) * ∑ α ∈ s, ‖v α‖ ^ 2 := hcs
          _ ≤ ‖φ‖ ^ 2 * ∑' α : Fin n → ℕ, ‖v α‖ ^ 2 :=
              mul_le_mul h1 h2 (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)
          _ = (M * ‖φ‖) ^ 2 := by rw [mul_pow, hMsq]; ring
      exact (abs_le_of_sq_le_sq' hsq_le (mul_nonneg hM_nn (norm_nonneg _))).2
    have hsum : Summable (fun α => ‖b.repr φ α‖ * ‖v α‖) :=
      summable_of_sum_le (fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)) hfin
    exact ⟨hsum, hsum.tsum_le_of_sum_le hfin⟩
  have h_sum (φ : L2Rn n) : Summable (fun α : Fin n → ℕ => b.repr φ α • v α) :=
    Summable.of_norm ((h_abs_sum φ).1.congr fun α => (norm_smul _ _).symm)
  let Llin : L2Rn n →ₗ[ℂ] L2Rn n :=
    { toFun := fun φ => ∑' α : Fin n → ℕ, b.repr φ α • v α
      map_add' := fun φ ψ => by
        have h1 := h_sum φ
        have h2 := h_sum ψ
        have hfun : (fun α => b.repr (φ + ψ) α • v α) =
            fun α => b.repr φ α • v α + b.repr ψ α • v α := by
          ext α
          rw [map_add, lp.coeFn_add, Pi.add_apply, add_smul]
        rw [hfun]
        exact h1.tsum_add h2
      map_smul' := fun c φ => by
        have hfun : (fun α => b.repr (c • φ) α • v α) =
            fun α => c • (b.repr φ α • v α) := by
          ext α
          rw [map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, smul_smul]
        rw [RingHom.id_apply, hfun]
        exact (h_sum φ).tsum_const_smul c }
  let T : L2Rn n →L[ℂ] L2Rn n :=
    LinearMap.mkContinuous Llin M fun φ => by
      dsimp only [Llin, LinearMap.coe_mk, AddHom.coe_mk]
      calc ‖∑' α : Fin n → ℕ, b.repr φ α • v α‖
          ≤ ∑' α : Fin n → ℕ, ‖b.repr φ α‖ * ‖v α‖ := by
            refine le_of_tendsto_of_tendsto'
              (continuous_norm.continuousAt.tendsto.comp (h_sum φ).hasSum)
              (h_abs_sum φ).1.hasSum fun s => ?_
            dsimp only [Function.comp_apply]
            simpa only [norm_smul] using norm_sum_le s fun α => b.repr φ α • v α
        _ ≤ M * ‖φ‖ := (h_abs_sum φ).2
  have hT_basis (α : Fin n → ℕ) : T (hermiteFunLp n |lam| α) = v α := by
    have hbα : hermiteFunLp n |lam| α = b α := by simp [b, coe_hermiteBasis]
    rw [hbα]
    change ∑' β : Fin n → ℕ, b.repr (b α) β • v β = v α
    have hterm (β : Fin n → ℕ) : b.repr (b α) β • v β = if β = α then v α else 0 := by
      rw [b.repr_self]
      by_cases hβα : β = α
      · subst hβα; simp [lp.single_apply]
      · simp [lp.single_apply, hβα]
    simp_rw [hterm]
    rw [tsum_eq_single α fun β hβα => by simp [hβα]]
    simp
  refine ⟨T, ?_, hT_basis⟩
  rw [isHilbertSchmidt_iff_scaled hlam T]
  exact hv.congr fun α => by rw [hT_basis α]

/-! ### 2. Finite-Dimensional Hermite Eigenspaces and Semigroup ODE Bounds -/

/-- Finite-dimensional Hermite eigenspace $V_m(\lambda) \subset L^2(\mathbb{R}^n)$ spanned by
$\Phi_\alpha^{|\lambda|}$ with $|\alpha| = m$. -/
@[nolint defsWithUnderscore]
def hermiteEigenspace (n : ℕ) (lam : ℝ) (m : ℕ) : Submodule ℂ (L2Rn n) :=
  Submodule.span ℂ
    (Set.range (fun α : {α : Fin n → ℕ // multiIndexLen α = m} => hermiteFunLp n |lam| α.1))

private lemma finite_multiIndex_len (n m : ℕ) :
    Finite {α : Fin n → ℕ // multiIndexLen α = m} := by
  let ι := Fin n → Fin (m + 1)
  have hι : Finite ι := inferInstance
  let f : {α : Fin n → ℕ // multiIndexLen α = m} → ι := fun α j =>
    ⟨α.1 j, Nat.lt_succ_of_le (by
      have hle : α.1 j ≤ ∑ k : Fin n, α.1 k :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
      have h2 : ∑ k : Fin n, α.1 k = m := by simpa [multiIndexLen_def] using α.2
      exact hle.trans_eq h2)⟩
  refine Finite.of_injective f fun a b hab => ?_
  ext j
  exact congrArg (fun g => (g j).1) hab

instance instFiniteDimensionalHermiteEigenspace (n : ℕ) (lam : ℝ) (m : ℕ) :
    FiniteDimensional ℂ (hermiteEigenspace n lam m) := by
  have := finite_multiIndex_len n m
  exact FiniteDimensional.span_of_finite ℂ (Set.finite_range _)

lemma hermiteFunLp_mem_eigenspace {n : ℕ} (lam : ℝ) (α : Fin n → ℕ) :
    hermiteFunLp n |lam| α ∈ hermiteEigenspace n lam (multiIndexLen α) :=
  Submodule.subset_span ⟨⟨α, rfl⟩, rfl⟩

private lemma hasDerivAt_norm_sq_complex {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {f : ℝ → E} {f' : E} {s : ℝ} (hf : HasDerivAt f f' s) :
    HasDerivAt (fun t => ‖f t‖ ^ 2) (2 * (⟪f', f s⟫_ℂ).re) s := by
  have hinner : HasDerivAt (fun t => ⟪f t, f t⟫_ℂ) (⟪f s, f'⟫_ℂ + ⟪f', f s⟫_ℂ) s := by
    have h1 := hf.inner ℂ hf
    simpa only [add_comm] using h1
  have hre : HasDerivAt (fun t => (⟪f t, f t⟫_ℂ).re) ((⟪f s, f'⟫_ℂ + ⟪f', f s⟫_ℂ).re) s :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt s hinner
  have hfun : (fun t => ‖f t‖ ^ 2) = fun t => (⟪f t, f t⟫_ℂ).re := funext fun t => by
    have hc : ⟪f t, f t⟫_ℂ = ((‖f t‖ ^ 2 : ℝ) : ℂ) := by
      rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
    rw [hc, Complex.ofReal_re]
  have hval : (⟪f s, f'⟫_ℂ + ⟪f', f s⟫_ℂ).re = 2 * (⟪f', f s⟫_ℂ).re := by
    rw [Complex.add_re, ← inner_conj_symm f' (f s), Complex.conj_re]
    ring
  rw [hfun, ← hval]
  exact hre

lemma semigroup_norm_le_of_coercive {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (A : E →ₗ[ℂ] E) (S : ℝ → (E →ₗ[ℂ] E)) {μ : ℝ}
    (hA : ∀ v : E, μ * ‖v‖ ^ 2 ≤ (⟪A v, v⟫_ℂ).re)
    (hS0 : S 0 = LinearMap.id)
    (hS_cont : ∀ φ : E, ContinuousOn (fun t => S t φ) (Ici 0))
    (hS_deriv : ∀ (φ : E) {s : ℝ}, 0 < s → HasDerivAt (fun t => S t φ) (-(A (S s φ))) s)
    {t : ℝ} (ht : 0 ≤ t) (φ : E) :
    ‖S t φ‖ ≤ Real.exp (-μ * t) * ‖φ‖ := by
  let g : ℝ → ℝ := fun r => Real.exp (2 * μ * r) * ‖S r φ‖ ^ 2
  have hg_cont : ContinuousOn g (Ici 0) :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).mul
      (((hS_cont φ).norm).pow 2)
  have hg_anti : AntitoneOn g (Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0) hg_cont ?_ ?_
    · intro s hs
      rw [interior_Ici] at hs
      have hd1 : HasDerivAt (fun r => Real.exp (2 * μ * r))
          ((2 * μ) * Real.exp (2 * μ * s)) s := by
        have hlin : HasDerivAt (fun r : ℝ => 2 * μ * r) (2 * μ) s := by
          simpa using (hasDerivAt_id s).const_mul (2 * μ)
        exact hlin.exp.congr_deriv (mul_comm _ _)
      have hd2 := hasDerivAt_norm_sq_complex (hS_deriv φ hs)
      exact (hd1.mul hd2).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [interior_Ici] at hs
      have hd1 : HasDerivAt (fun r => Real.exp (2 * μ * r))
          ((2 * μ) * Real.exp (2 * μ * s)) s := by
        have hlin : HasDerivAt (fun r : ℝ => 2 * μ * r) (2 * μ) s := by
          simpa using (hasDerivAt_id s).const_mul (2 * μ)
        exact hlin.exp.congr_deriv (mul_comm _ _)
      have hd2 := hasDerivAt_norm_sq_complex (hS_deriv φ hs)
      have hd := hd1.mul hd2
      change deriv ((fun r => Real.exp (2 * μ * r)) * fun t => ‖S t φ‖ ^ 2) s ≤ 0
      rw [hd.deriv, inner_neg_left, Complex.neg_re]
      have hc := hA (S s φ)
      have hexp_pos : 0 < Real.exp (2 * μ * s) := Real.exp_pos _
      nlinarith
  have hle := hg_anti self_mem_Ici ht ht
  dsimp only [g] at hle
  rw [hS0, LinearMap.id_apply, mul_zero, Real.exp_zero, one_mul] at hle
  have hsq : ‖S t φ‖ ^ 2 ≤ (Real.exp (-μ * t) * ‖φ‖) ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hle (Real.exp_pos (-2 * μ * t)).le
    have h_lhs : Real.exp (-2 * μ * t) * (Real.exp (2 * μ * t) * ‖S t φ‖ ^ 2) = ‖S t φ‖ ^ 2 := by
      rw [← mul_assoc, ← Real.exp_add]
      have h0 : -2 * μ * t + 2 * μ * t = 0 := by ring
      rw [h0, Real.exp_zero, one_mul]
    have h_rhs : Real.exp (-2 * μ * t) * ‖φ‖ ^ 2 = (Real.exp (-μ * t) * ‖φ‖) ^ 2 := by
      rw [mul_pow, ← Real.exp_nat_mul]
      congr 1; ring_nf
    linarith
  exact (abs_le_of_sq_le_sq' hsq (mul_nonneg (Real.exp_pos _).le (norm_nonneg _))).2

lemma semigroup_injective_surjective_of_ode {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (A : E →ₗ[ℂ] E) (S : ℝ → (E →ₗ[ℂ] E))
    (hS0 : S 0 = LinearMap.id)
    (hS_cont : ∀ φ : E, ContinuousOn (fun t => S t φ) (Ici 0))
    (hS_deriv : ∀ (φ : E) {s : ℝ}, 0 < s → HasDerivAt (fun t => S t φ) (-(A (S s φ))) s)
    {t : ℝ} (ht : 0 ≤ t) :
    Function.Injective (S t) ∧ Function.Surjective (S t) := by
  let Aclm : E →L[ℂ] E := A.toContinuousLinearMap
  let M : ℝ := ‖Aclm‖
  have hA_bd (v : E) : (⟪A v, v⟫_ℂ).re ≤ M * ‖v‖ ^ 2 := by
    have h1 : ‖⟪A v, v⟫_ℂ‖ ≤ ‖A v‖ * ‖v‖ := norm_inner_le_norm _ _
    have h2 : ‖A v‖ ≤ M * ‖v‖ := Aclm.le_opNorm v
    have h3 : (⟪A v, v⟫_ℂ).re ≤ ‖⟪A v, v⟫_ℂ‖ :=
      (Complex.abs_re_le_norm _).trans' (le_abs_self _)
    have h4 : ‖A v‖ * ‖v‖ ≤ M * ‖v‖ ^ 2 := by
      nlinarith [norm_nonneg v]
    linarith
  have hS_inj : Function.Injective (S t) := by
    rw [injective_iff_map_eq_zero]
    intro φ hφ
    let k : ℝ → ℝ := fun r => Real.exp (2 * M * r) * ‖S r φ‖ ^ 2
    have hk_cont : ContinuousOn k (Ici 0) :=
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).mul
        (((hS_cont φ).norm).pow 2)
    have hk_mono : MonotoneOn k (Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0) hk_cont ?_ ?_
      · intro s hs
        rw [interior_Ici] at hs
        have hd1 : HasDerivAt (fun r => Real.exp (2 * M * r))
            ((2 * M) * Real.exp (2 * M * s)) s := by
          have hlin : HasDerivAt (fun r : ℝ => 2 * M * r) (2 * M) s := by
            simpa using (hasDerivAt_id s).const_mul (2 * M)
          exact hlin.exp.congr_deriv (mul_comm _ _)
        have hd2 := hasDerivAt_norm_sq_complex (hS_deriv φ hs)
        exact (hd1.mul hd2).differentiableAt.differentiableWithinAt
      · intro s hs
        rw [interior_Ici] at hs
        have hd1 : HasDerivAt (fun r => Real.exp (2 * M * r))
            ((2 * M) * Real.exp (2 * M * s)) s := by
          have hlin : HasDerivAt (fun r : ℝ => 2 * M * r) (2 * M) s := by
            simpa using (hasDerivAt_id s).const_mul (2 * M)
          exact hlin.exp.congr_deriv (mul_comm _ _)
        have hd2 := hasDerivAt_norm_sq_complex (hS_deriv φ hs)
        have hd := hd1.mul hd2
        change 0 ≤ deriv ((fun r => Real.exp (2 * M * r)) * fun t => ‖S t φ‖ ^ 2) s
        rw [hd.deriv, inner_neg_left, Complex.neg_re]
        have hc := hA_bd (S s φ)
        have hdiff : 0 ≤ M * ‖S s φ‖ ^ 2 - (⟪A (S s φ), S s φ⟫_ℂ).re := sub_nonneg.mpr hc
        have hexp_pos : 0 < Real.exp (2 * M * s) := Real.exp_pos _
        have hmul : 0 ≤ 2 * Real.exp (2 * M * s) *
            (M * ‖S s φ‖ ^ 2 - (⟪A (S s φ), S s φ⟫_ℂ).re) := by positivity
        linarith
    have hle := hk_mono self_mem_Ici ht ht
    dsimp only [k] at hle
    rw [hS0, LinearMap.id_apply, mul_zero, Real.exp_zero, one_mul, hφ, norm_zero, sq 0,
      mul_zero, mul_zero] at hle
    have hnorm0 : ‖φ‖ = 0 := by
      have : ‖φ‖ ^ 2 = 0 := le_antisymm hle (sq_nonneg _)
      exact sq_eq_zero_iff.mp this
    exact norm_eq_zero.mp hnorm0
  exact ⟨hS_inj, LinearMap.injective_iff_surjective.mp hS_inj⟩

/-! ### 3. Left-Invariant Homogeneous Degree-2 Differential Operators and Theorem 1.3 -/

/-- The canonical sublaplacian $\mathcal{L} = -\sum_{j=1}^n (X_j^2 + Y_j^2)$ (`main.tex:104`). -/
@[expose]
def sublaplacianOp (n : ℕ) : LeftInvariantHomog2Op n where
  coeff := 1
  centralCoeff := 0

private def shiftUp {n : ℕ} (j : Fin n) (α : Fin n → ℕ) : Fin n → ℕ :=
  Function.update α j (α j + 1)

private def shiftDown {n : ℕ} (j : Fin n) (α : Fin n → ℕ) : Fin n → ℕ :=
  Function.update α j (α j - 1)

private def basisLinearMap {ι : Type*} (f : ι → (ι →₀ ℂ)) : (ι →₀ ℂ) →ₗ[ℂ] (ι →₀ ℂ) where
  toFun u := u.sum fun α c => c • f α
  map_add' u v := Finsupp.sum_add_index' (fun _ => zero_smul _ _) fun _ _ _ => add_smul _ _ _
  map_smul' r u := by
    rw [RingHom.id_apply]
    by_cases hr : r = 0
    · subst hr; simp
    · dsimp only [Finsupp.sum]
      rw [Finsupp.support_smul_eq hr, Finset.smul_sum]
      refine Finset.sum_congr rfl fun α _ => ?_
      simp [smul_smul]

private lemma basisLinearMap_single {ι : Type*} (f : ι → (ι →₀ ℂ)) (α : ι) :
    basisLinearMap f (Finsupp.single α (1 : ℂ)) = f α := by
  dsimp only [basisLinearMap, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Finsupp.sum_single_index (zero_smul ℂ (f α)), one_smul]

/-- Infinitesimal Schrödinger action $d\pi_\lambda(X_j) = i\lambda x_j$ on the Hermite span
`(Fin n → ℕ) →₀ ℂ` (`main.tex:128-135`, `main.tex:295-299`). -/
def dPiX (n : ℕ) (lam : ℝ) (j : Fin n) :
    ((Fin n → ℕ) →₀ ℂ) →ₗ[ℂ] ((Fin n → ℕ) →₀ ℂ) :=
  let sgn : ℂ := if 0 ≤ lam then 1 else -1
  let scale : ℂ := Complex.I * sgn * ((Real.sqrt (|lam| / 2) : ℝ) : ℂ)
  basisLinearMap fun α =>
    (scale * (Real.sqrt (α j + 1 : ℝ) : ℂ)) • Finsupp.single (shiftUp j α) 1 +
      (scale * (Real.sqrt (α j : ℝ) : ℂ)) • Finsupp.single (shiftDown j α) 1

/-- Infinitesimal Schrödinger action $d\pi_\lambda(Y_j) = \partial_{x_j}$ on the Hermite span
`(Fin n → ℕ) →₀ ℂ`. -/
def dPiY (n : ℕ) (lam : ℝ) (j : Fin n) :
    ((Fin n → ℕ) →₀ ℂ) →ₗ[ℂ] ((Fin n → ℕ) →₀ ℂ) :=
  let scale : ℂ := ((Real.sqrt (|lam| / 2) : ℝ) : ℂ)
  basisLinearMap fun α =>
    (scale * (Real.sqrt (α j : ℝ) : ℂ)) • Finsupp.single (shiftDown j α) 1 -
      (scale * (Real.sqrt (α j + 1 : ℝ) : ℂ)) • Finsupp.single (shiftUp j α) 1

/-- Combined vector field $d\pi_\lambda(Z_k)$ ($Z_j = X_j$, $Z_{n+j} = Y_j$). -/
def dPiZ (n : ℕ) (lam : ℝ) (k : Fin (2 * n)) :
    ((Fin n → ℕ) →₀ ℂ) →ₗ[ℂ] ((Fin n → ℕ) →₀ ℂ) :=
  if h : k.1 < n then dPiX n lam ⟨k.1, h⟩
  else dPiY n lam ⟨k.1 - n, by omega⟩

lemma dPiZ_lt {n : ℕ} (lam : ℝ) {k : Fin (2 * n)} (hk : k.1 < n) :
    dPiZ n lam k = dPiX n lam ⟨k.1, hk⟩ := by
  dsimp only [dPiZ]
  exact dite_eq_left hk

lemma dPiZ_not_lt {n : ℕ} (lam : ℝ) {k : Fin (2 * n)} (hk : ¬ k.1 < n) :
    dPiZ n lam k = dPiY n lam ⟨k.1 - n, by omega⟩ := by
  dsimp only [dPiZ]
  exact dite_eq_right hk

/-- Infinitesimal Schrödinger action $d\pi_\lambda(T) = i\lambda\,\mathrm{id}$ on the Hermite
span. -/
def dPiT (n : ℕ) (lam : ℝ) : ((Fin n → ℕ) →₀ ℂ) →ₗ[ℂ] ((Fin n → ℕ) →₀ ℂ) :=
  (Complex.I * (lam : ℂ)) • LinearMap.id

lemma dPiT_apply {n : ℕ} (lam : ℝ) (u : (Fin n → ℕ) →₀ ℂ) :
    dPiT n lam u = (Complex.I * (lam : ℂ)) • u := by rfl

/-- Infinitesimal Schrödinger representation $d\pi_\lambda(L)$ of a left-invariant homogeneous
degree-2 operator $L$ on the Hermite span `(Fin n → ℕ) →₀ ℂ` (`main.tex:164-165`). -/
def dPiOp (n : ℕ) (lam : ℝ) (L : LeftInvariantHomog2Op n) :
    ((Fin n → ℕ) →₀ ℂ) →ₗ[ℂ] ((Fin n → ℕ) →₀ ℂ) :=
  -(∑ j : Fin (2 * n), ∑ k : Fin (2 * n), L.coeff j k • ((dPiZ n lam j).comp (dPiZ n lam k))) +
    (Complex.I * L.centralCoeff) • dPiT n lam

lemma dPiOp_apply {n : ℕ} (lam : ℝ) (L : LeftInvariantHomog2Op n) (u : (Fin n → ℕ) →₀ ℂ) :
    dPiOp n lam L u =
      -(∑ j : Fin (2 * n), ∑ k : Fin (2 * n),
        L.coeff j k • dPiZ n lam j (dPiZ n lam k u)) +
        (Complex.I * L.centralCoeff) • dPiT n lam u := by
  rcases L with ⟨coeff, centralCoeff⟩
  dsimp only [dPiOp]
  rw [LinearMap.add_apply, LinearMap.neg_apply, LinearMap.sum_apply]
  congr 1
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp

/-- Sesquilinear inner product on the Hermite coordinate space `(Fin n → ℕ) →₀ ℂ`. -/
def hermiteCoeffInner {n : ℕ} (u v : (Fin n → ℕ) →₀ ℂ) : ℂ :=
  ∑ α ∈ u.support, starRingEnd ℂ (u α) * v α

lemma hermiteCoeffInner_def {n : ℕ} (u v : (Fin n → ℕ) →₀ ℂ) :
    hermiteCoeffInner u v = ∑ α ∈ u.support, starRingEnd ℂ (u α) * v α := by rfl

lemma hermiteCoeffInner_eq_l2_inner {n : ℕ} {lam : ℝ} (hlam : lam ≠ 0)
    (u v : (Fin n → ℕ) →₀ ℂ) :
    hermiteCoeffInner u v =
      ⟪u.sum (fun α c => c • hermiteFunLp n |lam| α),
        v.sum (fun β d => d • hermiteFunLp n |lam| β)⟫_ℂ := by
  have hortho (α β : Fin n → ℕ) :
      ⟪hermiteFunLp n |lam| α, hermiteFunLp n |lam| β⟫_ℂ = if α = β then 1 else 0 :=
    inner_hermiteFunLp (abs_ne_zero.mpr hlam) α β
  rw [Finsupp.sum, Finsupp.sum, sum_inner]
  dsimp only [hermiteCoeffInner]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [inner_sum]
  simp_rw [inner_smul_left, inner_smul_right, hortho]
  have hsum : (∑ β ∈ v.support, starRingEnd ℂ (u α) * (v β * if α = β then (1 : ℂ) else 0)) =
      starRingEnd ℂ (u α) * v α := by
    by_cases hα : α ∈ v.support
    · rw [Finset.sum_eq_single α
        (fun β _ hβα => by simp [Ne.symm hβα])
        (fun habs => absurd hα habs)]
      simp
    · have hv0 : v α = 0 := Finsupp.notMem_support_iff.mp hα
      rw [hv0, mul_zero]
      refine Finset.sum_eq_zero fun β hβ => ?_
      have hne : α ≠ β := fun heq => hα (heq ▸ hβ)
      simp [hne]
  exact hsum.symm

private lemma dPiX_single {n : ℕ} (lam : ℝ) (j : Fin n) (α : Fin n → ℕ) :
    dPiX n lam j (Finsupp.single α 1) =
      (Complex.I * (if 0 ≤ lam then (1 : ℂ) else -1) * ((Real.sqrt (|lam| / 2) : ℝ) : ℂ) *
        (Real.sqrt (α j + 1 : ℝ) : ℂ)) • Finsupp.single (shiftUp j α) 1 +
      (Complex.I * (if 0 ≤ lam then (1 : ℂ) else -1) * ((Real.sqrt (|lam| / 2) : ℝ) : ℂ) *
        (Real.sqrt (α j : ℝ) : ℂ)) • Finsupp.single (shiftDown j α) 1 := by
  dsimp only [dPiX]
  exact basisLinearMap_single _ α

private lemma dPiY_single {n : ℕ} (lam : ℝ) (j : Fin n) (α : Fin n → ℕ) :
    dPiY n lam j (Finsupp.single α 1) =
      (((Real.sqrt (|lam| / 2) : ℝ) : ℂ) * (Real.sqrt (α j : ℝ) : ℂ)) •
        Finsupp.single (shiftDown j α) 1 -
      (((Real.sqrt (|lam| / 2) : ℝ) : ℂ) * (Real.sqrt (α j + 1 : ℝ) : ℂ)) •
        Finsupp.single (shiftUp j α) 1 := by
  dsimp only [dPiY]
  exact basisLinearMap_single _ α

private lemma shiftDown_shiftUp {n : ℕ} (j : Fin n) (α : Fin n → ℕ) :
    shiftDown j (shiftUp j α) = α := by
  ext k
  dsimp only [shiftDown, shiftUp]
  by_cases hkj : k = j
  · subst hkj; simp
  · simp [hkj]

private lemma shiftUp_shiftDown {n : ℕ} (j : Fin n) (α : Fin n → ℕ) (hα : 0 < α j) :
    shiftUp j (shiftDown j α) = α := by
  ext k
  dsimp only [shiftUp, shiftDown]
  by_cases hkj : k = j
  · subst hkj; simp [Nat.sub_add_cancel hα]
  · simp [hkj]

lemma dPiX_sq_add_dPiY_sq_single {n : ℕ} (lam : ℝ) (j : Fin n) (α : Fin n → ℕ) :
    dPiX n lam j (dPiX n lam j (Finsupp.single α 1)) +
      dPiY n lam j (dPiY n lam j (Finsupp.single α 1)) =
      ((-(((2 * α j + 1 : ℕ) : ℝ) * |lam|) : ℝ) : ℂ) • Finsupp.single α 1 := by
  have hX1 := dPiX_single lam j α
  have hY1 := dPiY_single lam j α
  have hXu := dPiX_single lam j (shiftUp j α)
  have hXd := dPiX_single lam j (shiftDown j α)
  have hYu := dPiY_single lam j (shiftUp j α)
  have hYd := dPiY_single lam j (shiftDown j α)
  have hsu : shiftUp j α j = α j + 1 := by simp [shiftUp]
  have hsd : shiftDown j α j = α j - 1 := by simp [shiftDown]
  rw [hX1, map_add, map_smul, map_smul, hXu, hXd, hY1, map_sub, map_smul, map_smul, hYd, hYu]
  rw [shiftDown_shiftUp]
  by_cases hα0 : α j = 0
  · rw [hα0]
    simp only [hsu, hα0, Nat.cast_zero, zero_add, Real.sqrt_zero, Complex.ofReal_zero,
      Real.sqrt_one, Complex.ofReal_one, zero_mul, mul_zero,
      mul_one, smul_add, smul_sub, smul_smul]
    ext β
    simp only [Finsupp.coe_add, Finsupp.coe_sub, Finsupp.coe_smul,
      Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    have hsgn_sq : (if 0 ≤ lam then (1 : ℂ) else -1) ^ 2 = 1 := by split_ifs <;> norm_num
    have hsq : ((Real.sqrt (|lam| * (1 / 2)) : ℝ) : ℂ) ^ 2 = ((|lam| * (1 / 2) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by positivity)]
    ring_nf
    rw [Complex.I_sq, hsgn_sq, hsq]
    push_cast
    ring_nf
    simp only [Real.sqrt_one, Complex.ofReal_one, mul_one]
  · have hpos : 0 < α j := Nat.pos_of_ne_zero hα0
    rw [shiftUp_shiftDown j α hpos]
    have hsd1 : ((shiftDown j α j : ℕ) : ℝ) + 1 = (α j : ℝ) := by
      rw [hsd]; norm_cast; omega
    have hr_sd : (Real.sqrt (↑(shiftDown j α j) + 1 : ℝ) : ℂ) = (Real.sqrt (α j : ℝ) : ℂ) := by
      rw [hsd1]
    have hr_su : (Real.sqrt (↑(shiftUp j α j) : ℝ) : ℂ) = (Real.sqrt (α j + 1 : ℝ) : ℂ) := by
      rw [hsu]; norm_cast
    rw [hr_sd, hr_su]
    ext β
    simp only [smul_add, smul_sub, smul_smul, Finsupp.coe_add, Finsupp.coe_sub, Finsupp.coe_smul,
      Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    have hsgn_sq : (if 0 ≤ lam then (1 : ℂ) else -1) ^ 2 = 1 := by split_ifs <;> norm_num
    have hsc_sq : ((Real.sqrt (|lam| * (1 / 2)) : ℝ) : ℂ) ^ 2 = ((|lam| * (1 / 2) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by positivity)]
    have hrup_sq : (Real.sqrt (1 + ↑(α j) : ℝ) : ℂ) ^ 2 = ((1 + ↑(α j) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by positivity)]
    have hrdn_sq : (Real.sqrt (↑(α j) : ℝ) : ℂ) ^ 2 = ((↑(α j) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by positivity)]
    ring_nf
    rw [Complex.I_sq, hsgn_sq, hsc_sq, hrup_sq, hrdn_sq]
    push_cast
    ring

private lemma sum_fin_two_mul {M : Type*} [AddCommMonoid M] {n : ℕ} (f : Fin (2 * n) → M) :
    (∑ k : Fin (2 * n), f k) =
      (∑ j : Fin n, f ⟨j.1, by omega⟩) + ∑ j : Fin n, f ⟨n + j.1, by omega⟩ := by
  let e : Fin (n + n) ≃ Fin (2 * n) := (Fin.castOrderIso (by omega)).toEquiv
  rw [← Equiv.sum_comp e f, Fin.sum_univ_add]
  rfl

theorem dPiOp_sublaplacian_single {n : ℕ} (lam : ℝ) (α : Fin n → ℕ) :
    dPiOp n lam (sublaplacianOp n) (Finsupp.single α 1) =
      ((((2 * multiIndexLen α + n : ℕ) : ℝ) * |lam| : ℝ) : ℂ) • Finsupp.single α 1 := by
  dsimp only [dPiOp, sublaplacianOp]
  rw [LinearMap.add_apply, LinearMap.neg_apply, LinearMap.sum_apply]
  simp only [mul_zero, zero_smul, LinearMap.zero_apply, add_zero, Matrix.one_apply, ite_smul,
    one_smul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [← LinearMap.sum_apply, sum_fin_two_mul, LinearMap.add_apply, LinearMap.sum_apply,
    LinearMap.sum_apply]
  simp only [LinearMap.comp_apply]
  have h1 : (∑ j : Fin n, dPiZ n lam ⟨j.1, by omega⟩
      (dPiZ n lam ⟨j.1, by omega⟩ (Finsupp.single α 1))) =
      ∑ j : Fin n, dPiX n lam j (dPiX n lam j (Finsupp.single α 1)) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [dPiZ, j.isLt]
  have h2 : (∑ j : Fin n, dPiZ n lam ⟨n + j.1, by omega⟩
      (dPiZ n lam ⟨n + j.1, by omega⟩ (Finsupp.single α 1))) =
      ∑ j : Fin n, dPiY n lam j (dPiY n lam j (Finsupp.single α 1)) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    have hnot : ¬ (n + j.1 < n) := by omega
    simp [dPiZ, hnot]
  rw [h1, h2, ← Finset.sum_add_distrib]
  simp_rw [dPiX_sq_add_dPiY_sq_single, Complex.ofReal_neg, neg_smul, Finset.sum_neg_distrib,
    ← Finset.sum_smul, neg_neg]
  congr 1
  simp only [← Complex.ofReal_sum, multiIndexLen_def]
  congr 1
  have hsum : (∑ j : Fin n, ((2 * α j + 1 : ℕ) : ℝ) * |lam|) =
      ((2 * ∑ j : Fin n, α j + n : ℕ) : ℝ) * |lam| := by
    rw [← Finset.sum_mul]
    congr 1
    push_cast
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one,
      ← Finset.mul_sum]
  exact hsum

/-- A left-invariant homogeneous degree-2 differential operator $L$ on $H^n$ is a
**Rockland operator** (`main.tex:151-155`) if $\pi(L)$ is injective on $C^\infty$ vectors for
every non-trivial irreducible unitary representation $\pi$ of $H^n$ (the 1D characters
$\chi_\xi$ for $\xi \in \mathbb{R}^{2n} \setminus \{0\}$ and the Schrödinger representations
$\pi_\lambda$ for $\lambda \in \mathbb{R} \setminus \{0\}$). -/
structure IsRocklandOp {n : ℕ} (L : LeftInvariantHomog2Op n) : Prop where
  char_injective : ∀ ξ : Fin (2 * n) → ℝ, ξ ≠ 0 →
    (∑ j : Fin (2 * n), ∑ k : Fin (2 * n), L.coeff j k * (ξ j : ℂ) * (ξ k : ℂ)) ≠ 0
  schrodinger_injective : ∀ lam : ℝ, lam ≠ 0 → ∀ φ : SchwartzMap (Fin n → ℝ) ℂ,
    (∀ x : Fin n → ℝ, dPiFun lam L φ x = 0) → φ = 0

/-- Commutativity of $L$ with the sublaplacian $\mathcal{L}$ (`main.tex:164`):
$\pi_\lambda(L)$ commutes with $\pi_\lambda(\mathcal{L}) = H(\lambda)$ for all $\lambda \neq 0$. -/
@[expose]
def CommutesSublaplacian {n : ℕ} (L : LeftInvariantHomog2Op n) : Prop :=
  ∀ lam : ℝ, lam ≠ 0 → Commute (dPiOp n lam L) (dPiOp n lam (sublaplacianOp n))

/-- Submodule of finitely supported Hermite coefficient sequences supported on $|\alpha| = m$. -/
def hermiteCoeffEigenspace (n m : ℕ) : Submodule ℂ ((Fin n → ℕ) →₀ ℂ) where
  carrier := {u | ∀ α ∈ u.support, multiIndexLen α = m}
  zero_mem' := fun _ h => by simp at h
  add_mem' {u v} hu hv α hα := by
    rcases Finset.mem_union.mp (Finsupp.support_add hα) with h | h
    · exact hu α h
    · exact hv α h
  smul_mem' c u hu α hα := hu α (Finsupp.support_smul hα)

lemma multiIndexLen_eq_of_mem_hermiteCoeffEigenspace {n m : ℕ} {u : (Fin n → ℕ) →₀ ℂ}
    (hu : u ∈ hermiteCoeffEigenspace n m) {α : Fin n → ℕ} (hα : α ∈ u.support) :
    multiIndexLen α = m :=
  hu α hα

lemma mem_hermiteCoeffEigenspace_iff {n : ℕ} {lam : ℝ} (hlam : lam ≠ 0) (m : ℕ)
    (u : (Fin n → ℕ) →₀ ℂ) :
    u ∈ hermiteCoeffEigenspace n m ↔
      dPiOp n lam (sublaplacianOp n) u =
        ((((2 * m + n : ℕ) : ℝ) * |lam| : ℝ) : ℂ) • u := by
  have hu_expand : u = ∑ α ∈ u.support, u α • Finsupp.single α (1 : ℂ) := by
    ext β
    simp only [Finset.sum_apply', Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
      Finsupp.single_apply, mul_ite, mul_one, mul_zero]
    by_cases hβ : β ∈ u.support
    · rw [Finset.sum_eq_single β (fun α _ hαβ => by simp [hαβ]) (fun h => absurd hβ h)]
      simp
    · rw [Finset.sum_eq_zero (fun α hα => by
        have hne : α ≠ β := fun h => hβ (h ▸ hα)
        simp [hne])]
      exact Finsupp.notMem_support_iff.mp hβ
  have hact : dPiOp n lam (sublaplacianOp n) u =
      ∑ α ∈ u.support,
        ((u α * ((((2 * multiIndexLen α + n : ℕ) : ℝ) * |lam| : ℝ) : ℂ)) •
          Finsupp.single α (1 : ℂ)) := by
    conv_lhs => rw [hu_expand]
    simp only [map_sum, map_smul, dPiOp_sublaplacian_single, smul_smul]
  constructor
  · intro hu
    rw [hact]
    conv_rhs => rw [hu_expand, Finset.smul_sum]
    refine Finset.sum_congr rfl fun α hα => ?_
    rw [hu α hα, smul_smul, mul_comm]
  · intro heq α hα
    have hcoeff := congrArg (fun v : (Fin n → ℕ) →₀ ℂ => v α) heq
    rw [hact, Finset.sum_apply'] at hcoeff
    simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, Finsupp.single_apply, mul_ite,
      mul_one, mul_zero] at hcoeff
    rw [Finset.sum_eq_single α (fun β _ hβα => by simp [hβα]) (fun h => absurd hα h)] at hcoeff
    simp only [ite_true] at hcoeff
    rw [mul_comm _ (u α)] at hcoeff
    have huα : u α ≠ 0 := Finsupp.mem_support_iff.mp hα
    have hval := mul_left_cancel₀ huα hcoeff
    have hreal := congrArg Complex.re hval
    simp only [Complex.ofReal_re] at hreal
    have hlam_pos : 0 < |lam| := abs_pos.mpr hlam
    have hnat : ((2 * multiIndexLen α + n : ℕ) : ℝ) = ((2 * m + n : ℕ) : ℝ) :=
      mul_right_cancel₀ hlam_pos.ne' hreal
    have hnat' : 2 * multiIndexLen α + n = 2 * m + n := by exact_mod_cast hnat
    omega

lemma commute_preserves_hermiteCoeffEigenspace {n : ℕ}
    {T : ((Fin n → ℕ) →₀ ℂ) →ₗ[ℂ] ((Fin n → ℕ) →₀ ℂ)} {lam : ℝ} (hlam : lam ≠ 0)
    (hcomm : Commute T (dPiOp n lam (sublaplacianOp n)))
    (m : ℕ) {u : (Fin n → ℕ) →₀ ℂ} (hu : u ∈ hermiteCoeffEigenspace n m) :
    T u ∈ hermiteCoeffEigenspace n m := by
  rw [mem_hermiteCoeffEigenspace_iff hlam m] at hu ⊢
  have hc := congrArg (fun f => f u) hcomm.eq
  change T (dPiOp n lam (sublaplacianOp n) u) = dPiOp n lam (sublaplacianOp n) (T u) at hc
  rw [← hc, hu, map_smul]

/-- Evaluates a finitely supported Hermite coefficient sequence in $L^2(\mathbb{R}^n)$. -/
def coeffEval {n : ℕ} (lam : ℝ) :
    ((Fin n → ℕ) →₀ ℂ) →ₗ[ℂ] L2Rn n where
  toFun u := u.sum fun α c => c • hermiteFunLp n |lam| α
  map_add' u v := Finsupp.sum_add_index' (fun _ => zero_smul _ _) fun _ _ _ => add_smul _ _ _
  map_smul' r u := by
    rw [RingHom.id_apply]
    by_cases hr : r = 0
    · subst hr; simp
    · dsimp only [Finsupp.sum]
      rw [Finsupp.support_smul_eq hr, Finset.smul_sum]
      refine Finset.sum_congr rfl fun α _ => ?_
      simp [smul_smul]

lemma coeffEval_apply {n : ℕ} (lam : ℝ) (u : (Fin n → ℕ) →₀ ℂ) :
    coeffEval lam u = u.sum fun α c => c • hermiteFunLp n |lam| α := by rfl

lemma coeffEval_single {n : ℕ} (lam : ℝ) (α : Fin n → ℕ) :
    coeffEval lam (Finsupp.single α (1 : ℂ)) = hermiteFunLp n |lam| α := by
  dsimp only [coeffEval, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Finsupp.sum_single_index (zero_smul ℂ (hermiteFunLp n |lam| α)), one_smul]

lemma coeffEval_mem_eigenspace {n : ℕ} (lam : ℝ) (m : ℕ) {u : (Fin n → ℕ) →₀ ℂ}
    (hu : u ∈ hermiteCoeffEigenspace n m) :
    coeffEval lam u ∈ hermiteEigenspace n lam m := by
  dsimp only [coeffEval, LinearMap.coe_mk, AddHom.coe_mk, Finsupp.sum]
  refine Submodule.sum_mem _ fun α hα => ?_
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨α, hu α hα⟩, rfl⟩)

lemma coeffEval_surjective_eigenspace {n : ℕ} {lam : ℝ} (_hlam : lam ≠ 0) (m : ℕ)
    (φ : L2Rn n) (hφ : φ ∈ hermiteEigenspace n lam m) :
    ∃ u ∈ hermiteCoeffEigenspace n m, coeffEval lam u = φ := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hφ
  · rintro _ ⟨⟨α, hα⟩, rfl⟩
    refine ⟨Finsupp.single α 1, fun β hβ => ?_, coeffEval_single lam α⟩
    exact Finset.mem_singleton.mp (Finsupp.support_single_subset hβ) ▸ hα
  · exact ⟨0, (hermiteCoeffEigenspace n m).zero_mem, map_zero _⟩
  · rintro x y _ _ ⟨u, hu, hu_eq⟩ ⟨v, hv, hv_eq⟩
    exact ⟨u + v, (hermiteCoeffEigenspace n m).add_mem hu hv, by rw [map_add, hu_eq, hv_eq]⟩
  · rintro c x _ ⟨u, hu, hu_eq⟩
    exact ⟨c • u, (hermiteCoeffEigenspace n m).smul_mem c hu, by rw [map_smul, hu_eq]⟩

lemma coeffEval_injective {n : ℕ} {lam : ℝ} (hlam : lam ≠ 0) :
    Function.Injective (coeffEval (n := n) lam) := by
  rw [injective_iff_map_eq_zero]
  intro u hu
  ext α
  have horth : ⟪hermiteFunLp n |lam| α, coeffEval lam u⟫_ℂ = u α := by
    have heq := hermiteCoeffInner_eq_l2_inner hlam (Finsupp.single α 1) u
    change hermiteCoeffInner (Finsupp.single α 1) u =
      ⟪coeffEval lam (Finsupp.single α 1), coeffEval lam u⟫_ℂ at heq
    rw [coeffEval_single] at heq
    rw [← heq]
    simp [hermiteCoeffInner]
  rw [hu, inner_zero_right] at horth
  exact horth.symm

/-- Induced finite-dimensional endomorphism of `hermiteEigenspace n lam m` from a linear map on
`(Fin n → ℕ) →₀ ℂ` that commutes with $H(|\lambda|)$. -/
def hermiteEigenspaceEndo {n : ℕ} (T : ((Fin n → ℕ) →₀ ℂ) →ₗ[ℂ] ((Fin n → ℕ) →₀ ℂ))
    {lam : ℝ} (hlam : lam ≠ 0) (m : ℕ)
    (hcomm : Commute T (dPiOp n lam (sublaplacianOp n))) :
    hermiteEigenspace n lam m →ₗ[ℂ] hermiteEigenspace n lam m where
  toFun φ :=
    let u := Classical.choose (coeffEval_surjective_eigenspace hlam m φ.1 φ.2)
    have hu := Classical.choose_spec (coeffEval_surjective_eigenspace hlam m φ.1 φ.2)
    ⟨coeffEval lam (T u), coeffEval_mem_eigenspace lam m
      (commute_preserves_hermiteCoeffEigenspace hlam hcomm m hu.1)⟩
  map_add' φ ψ := by
    ext1
    let u := Classical.choose (coeffEval_surjective_eigenspace hlam m φ.1 φ.2)
    have hu := Classical.choose_spec (coeffEval_surjective_eigenspace hlam m φ.1 φ.2)
    let v := Classical.choose (coeffEval_surjective_eigenspace hlam m ψ.1 ψ.2)
    have hv := Classical.choose_spec (coeffEval_surjective_eigenspace hlam m ψ.1 ψ.2)
    let w := Classical.choose (coeffEval_surjective_eigenspace hlam m (φ + ψ).1 (φ + ψ).2)
    have hw := Classical.choose_spec (coeffEval_surjective_eigenspace hlam m (φ + ψ).1 (φ + ψ).2)
    have heq : w = u + v := coeffEval_injective hlam (by
      rw [hw.2, map_add, hu.2, hv.2]; rfl)
    change coeffEval lam (T w) = coeffEval lam (T u) + coeffEval lam (T v)
    rw [heq, map_add, map_add]
  map_smul' c φ := by
    ext1
    let u := Classical.choose (coeffEval_surjective_eigenspace hlam m φ.1 φ.2)
    have hu := Classical.choose_spec (coeffEval_surjective_eigenspace hlam m φ.1 φ.2)
    let w := Classical.choose (coeffEval_surjective_eigenspace hlam m (c • φ).1 (c • φ).2)
    have hw := Classical.choose_spec (coeffEval_surjective_eigenspace hlam m (c • φ).1 (c • φ).2)
    have heq : w = c • u := coeffEval_injective hlam (by
      rw [hw.2, map_smul, hu.2]; rfl)
    change coeffEval lam (T w) = c • coeffEval lam (T u)
    rw [heq, map_smul, map_smul]

lemma hermiteEigenspaceEndo_apply_of_eq {n : ℕ}
    {T : ((Fin n → ℕ) →₀ ℂ) →ₗ[ℂ] ((Fin n → ℕ) →₀ ℂ)} {lam : ℝ} (hlam : lam ≠ 0) (m : ℕ)
    (hcomm : Commute T (dPiOp n lam (sublaplacianOp n)))
    {φ : hermiteEigenspace n lam m} {u : (Fin n → ℕ) →₀ ℂ}
    (hu : coeffEval lam u = φ.1) :
    (hermiteEigenspaceEndo T hlam m hcomm φ : L2Rn n) = coeffEval lam (T u) := by
  have heq : Classical.choose (coeffEval_surjective_eigenspace hlam m φ.1 φ.2) = u :=
    coeffEval_injective hlam
      ((Classical.choose_spec (coeffEval_surjective_eigenspace hlam m φ.1 φ.2)).2.trans hu.symm)
  change coeffEval lam (T (Classical.choose (coeffEval_surjective_eigenspace hlam m φ.1 φ.2))) = _
  rw [heq]

/-- Induced finite-dimensional endomorphism of `hermiteEigenspace n lam m` given by
$d\pi_\lambda(L)$ when $L$ commutes with $\mathcal{L}$. -/
def opOnEigenspace {n : ℕ} (L : LeftInvariantHomog2Op n) (hcomm : CommutesSublaplacian L)
    {lam : ℝ} (hlam : lam ≠ 0) (m : ℕ) :
    hermiteEigenspace n lam m →ₗ[ℂ] hermiteEigenspace n lam m :=
  hermiteEigenspaceEndo (dPiOp n lam L) hlam m (hcomm lam hlam)

lemma opOnEigenspace_def {n : ℕ} (L : LeftInvariantHomog2Op n) (hcomm : CommutesSublaplacian L)
    {lam : ℝ} (hlam : lam ≠ 0) (m : ℕ) :
    opOnEigenspace L hcomm hlam m =
      hermiteEigenspaceEndo (dPiOp n lam L) hlam m (hcomm lam hlam) := by rfl

private lemma hermiteEigenspaceEndo_inner_re {n : ℕ}
    (T : ((Fin n → ℕ) →₀ ℂ) →ₗ[ℂ] ((Fin n → ℕ) →₀ ℂ)) {lam : ℝ} (hlam : lam ≠ 0) (m : ℕ)
    (hcomm : Commute T (dPiOp n lam (sublaplacianOp n)))
    (φ : hermiteEigenspace n lam m) :
    (⟪hermiteEigenspaceEndo T hlam m hcomm φ, φ⟫_ℂ).re =
      (let u := Classical.choose (coeffEval_surjective_eigenspace hlam m φ.1 φ.2)
       hermiteCoeffInner (T u) u).re := by
  let u := Classical.choose (coeffEval_surjective_eigenspace hlam m φ.1 φ.2)
  have hu := Classical.choose_spec (coeffEval_surjective_eigenspace hlam m φ.1 φ.2)
  change (⟪coeffEval lam (T u), φ.1⟫_ℂ).re = (hermiteCoeffInner (T u) u).re
  rw [← hu.2, hermiteCoeffInner_eq_l2_inner hlam]
  rfl

private lemma sublaplacian_inner_on_coeffEigenspace {n : ℕ} {lam : ℝ} (hlam : lam ≠ 0) (m : ℕ)
    {u : (Fin n → ℕ) →₀ ℂ} (hu : u ∈ hermiteCoeffEigenspace n m) :
    (hermiteCoeffInner (dPiOp n lam (sublaplacianOp n) u) u).re =
      ((2 * m + n : ℕ) : ℝ) * |lam| * ‖coeffEval lam u‖ ^ 2 := by
  rw [(mem_hermiteCoeffEigenspace_iff hlam m u).mp hu]
  rw [hermiteCoeffInner_eq_l2_inner hlam]
  change (⟪(((((2 * m + n : ℕ) : ℝ) * |lam| : ℝ) : ℂ) • u).sum
      (fun α c => c • hermiteFunLp n |lam| α), coeffEval lam u⟫_ℂ).re = _
  have heq : (((((2 * m + n : ℕ) : ℝ) * |lam| : ℝ) : ℂ) • u).sum
      (fun α c => c • hermiteFunLp n |lam| α) =
      ((((2 * m + n : ℕ) : ℝ) * |lam| : ℝ) : ℂ) • coeffEval lam u :=
    (coeffEval lam).map_smul _ u
  rw [heq, inner_smul_left, inner_self_eq_norm_sq_to_K]
  simp only [Complex.conj_ofReal, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero]
  norm_cast

/-- Package pairing a genuine left-invariant homogeneous degree-2 Rockland operator $L$ on $H^n$
with its diffusion heat kernel $q_t(z, s)$ (`main.tex:155-167`, `main.tex:278-312`), including:
* the Dziubański–Hebisch–Zienkiewicz [5] pointwise bound $|q_t(z, s)| \le C_0 t^{-(n+1)}
  e^{-A(|z|^2+|s|)/t}$,
* commutativity with $\mathcal{L}$ and coercivity $\pi_\lambda(L) \ge c H(\lambda)$,
* generation of the heat semigroup $\widehat{q_t}(\lambda) = e^{-t \pi_\lambda(L)}$ on each
  finite-dimensional Hermite eigenspace $V_m(\lambda)$. -/
structure RocklandHeatSystem (n : ℕ) where
  /-- Left-invariant homogeneous degree-2 Rockland operator $L$. -/
  op : LeftInvariantHomog2Op n
  rockland : IsRocklandOp op
  commutes : CommutesSublaplacian op
  /-- Coercivity constant $c > 0$ such that $\pi_\lambda(L) \ge c H(\lambda)$. -/
  c : ℝ
  hc_pos : 0 < c
  coercive : ∀ {lam : ℝ}, lam ≠ 0 → ∀ u : (Fin n → ℕ) →₀ ℂ,
    c * (hermiteCoeffInner (dPiOp n lam (sublaplacianOp n) u) u).re ≤
      (hermiteCoeffInner (dPiOp n lam op u) u).re
  /-- Diffusion heat kernel $q_t(z, s)$ of $L$. -/
  q : ℝ → HeisenbergGroup n → ℂ
  q_integrable : ∀ {t : ℝ}, 0 < t → Integrable (q t) volume
  /-- Prefactor constant $C_0 > 0$ in the heat kernel decay bound. -/
  C₀ : ℝ
  hC₀ : 0 < C₀
  /-- Exponential decay rate $A > 0$ in the heat kernel bound. -/
  A : ℝ
  hA : 0 < A
  q_bound : ∀ {t : ℝ}, 0 < t → ∀ p : HeisenbergGroup n,
    ‖q t p‖ ≤ C₀ * t ^ (-(n + 1 : ℤ)) *
      Real.exp (-A * (heisenbergNormSq p.z + |p.s|) / t)
  /-- Semigroup $t \mapsto e^{-t \pi_\lambda(L)}$ on each Hermite eigenspace $V_m(\lambda)$. -/
  eigenspaceSemigroup : ∀ {lam : ℝ}, lam ≠ 0 → ∀ (m : ℕ),
    ℝ → (hermiteEigenspace n lam m →ₗ[ℂ] hermiteEigenspace n lam m)
  semigroup_zero : ∀ {lam : ℝ} (hlam : lam ≠ 0) (m : ℕ),
    eigenspaceSemigroup hlam m 0 = LinearMap.id
  semigroup_eq_fourier : ∀ {lam : ℝ} (hlam : lam ≠ 0) (m : ℕ) {t : ℝ}, 0 < t →
    ∀ (φ : hermiteEigenspace n lam m),
    (eigenspaceSemigroup hlam m t φ : L2Rn n) = groupFourierTransform n (q t) lam (φ : L2Rn n)
  semigroup_continuousOn : ∀ {lam : ℝ} (hlam : lam ≠ 0) (m : ℕ)
    (φ : hermiteEigenspace n lam m),
    ContinuousOn (fun t => eigenspaceSemigroup hlam m t φ) (Ici 0)
  semigroup_hasDerivAt : ∀ {lam : ℝ} (hlam : lam ≠ 0) (m : ℕ)
    (φ : hermiteEigenspace n lam m) {s : ℝ}, 0 < s →
    HasDerivAt (fun t => eigenspaceSemigroup hlam m t φ)
      (-(opOnEigenspace op commutes hlam m (eigenspaceSemigroup hlam m s φ))) s

/-- Heat-kernel and eigenspace-semigroup data associated with a fixed left-invariant homogeneous
degree-2 operator $L$ commuting with $\mathcal{L}$ (`main.tex:155-167`, `main.tex:278-312`).
Unlike `RocklandHeatSystem`, this structure does not bundle `IsRocklandOp` or coercivity, so
Section 3 theorems derive those analytic properties from their explicit operator hypotheses. -/
structure RocklandHeatKernelData {n : ℕ} (L : LeftInvariantHomog2Op n)
    (hcomm : CommutesSublaplacian L) where
  /-- Diffusion heat kernel $q_t(z, s)$ of $L$. -/
  q : ℝ → HeisenbergGroup n → ℂ
  q_integrable : ∀ {t : ℝ}, 0 < t → Integrable (q t) volume
  /-- Prefactor constant $C_0 > 0$ in the heat kernel decay bound. -/
  C₀ : ℝ
  hC₀ : 0 < C₀
  /-- Exponential decay rate $A > 0$ in the heat kernel bound. -/
  A : ℝ
  hA : 0 < A
  q_bound : ∀ {t : ℝ}, 0 < t → ∀ p : HeisenbergGroup n,
    ‖q t p‖ ≤ C₀ * t ^ (-(n + 1 : ℤ)) *
      Real.exp (-A * (heisenbergNormSq p.z + |p.s|) / t)
  /-- Semigroup $t \mapsto e^{-t \pi_\lambda(L)}$ on each Hermite eigenspace $V_m(\lambda)$. -/
  eigenspaceSemigroup : ∀ {lam : ℝ}, lam ≠ 0 → ∀ (m : ℕ),
    ℝ → (hermiteEigenspace n lam m →ₗ[ℂ] hermiteEigenspace n lam m)
  semigroup_zero : ∀ {lam : ℝ} (hlam : lam ≠ 0) (m : ℕ),
    eigenspaceSemigroup hlam m 0 = LinearMap.id
  semigroup_eq_fourier : ∀ {lam : ℝ} (hlam : lam ≠ 0) (m : ℕ) {t : ℝ}, 0 < t →
    ∀ (φ : hermiteEigenspace n lam m),
    (eigenspaceSemigroup hlam m t φ : L2Rn n) = groupFourierTransform n (q t) lam (φ : L2Rn n)
  semigroup_continuousOn : ∀ {lam : ℝ} (hlam : lam ≠ 0) (m : ℕ)
    (φ : hermiteEigenspace n lam m),
    ContinuousOn (fun t => eigenspaceSemigroup hlam m t φ) (Ici 0)
  semigroup_hasDerivAt : ∀ {lam : ℝ} (hlam : lam ≠ 0) (m : ℕ)
    (φ : hermiteEigenspace n lam m) {s : ℝ}, 0 < s →
    HasDerivAt (fun t => eigenspaceSemigroup hlam m t φ)
      (-(opOnEigenspace L hcomm hlam m (eigenspaceSemigroup hlam m s φ))) s

/-- Assemble a `RocklandHeatSystem` from heat-kernel/semigroup data together with verified
Rockland and coercivity proofs. -/
@[expose]
def RocklandHeatKernelData.toRocklandHeatSystem {n : ℕ} {L : LeftInvariantHomog2Op n}
    {hcomm : CommutesSublaplacian L} (hk : RocklandHeatKernelData L hcomm)
    (hrock : IsRocklandOp L) (c : ℝ) (hc_pos : 0 < c)
    (hcoer : ∀ {lam : ℝ}, lam ≠ 0 → ∀ u : (Fin n → ℕ) →₀ ℂ,
      c * (hermiteCoeffInner (dPiOp n lam (sublaplacianOp n) u) u).re ≤
        (hermiteCoeffInner (dPiOp n lam L u) u).re) :
    RocklandHeatSystem n where
  op := L
  rockland := hrock
  commutes := hcomm
  c := c
  hc_pos := hc_pos
  coercive := hcoer
  q := hk.q
  q_integrable := hk.q_integrable
  C₀ := hk.C₀
  hC₀ := hk.hC₀
  A := hk.A
  hA := hk.hA
  q_bound := hk.q_bound
  eigenspaceSemigroup := hk.eigenspaceSemigroup
  semigroup_zero := hk.semigroup_zero
  semigroup_eq_fourier := hk.semigroup_eq_fourier
  semigroup_continuousOn := hk.semigroup_continuousOn
  semigroup_hasDerivAt := hk.semigroup_hasDerivAt

private lemma rockland_eigenspace_coercive {n : ℕ} (sys : RocklandHeatSystem n)
    {lam : ℝ} (hlam : lam ≠ 0) (m : ℕ) (φ : hermiteEigenspace n lam m) :
    sys.c * ((2 * m + n : ℕ) : ℝ) * |lam| * ‖φ‖ ^ 2 ≤
      (⟪opOnEigenspace sys.op sys.commutes hlam m φ, φ⟫_ℂ).re := by
  dsimp only [opOnEigenspace]
  rw [hermiteEigenspaceEndo_inner_re]
  let u := Classical.choose (coeffEval_surjective_eigenspace hlam m φ.1 φ.2)
  have hu := Classical.choose_spec (coeffEval_surjective_eigenspace hlam m φ.1 φ.2)
  have hcoe := sys.coercive hlam u
  rw [sublaplacian_inner_on_coeffEigenspace hlam m hu.1, hu.2] at hcoe
  have hnorm : ‖(φ : L2Rn n)‖ = ‖φ‖ := rfl
  simpa only [hnorm, mul_assoc] using hcoe

private lemma summable_pi_fin_pow : ∀ (n : ℕ) {r : ℝ}, 0 ≤ r → r < 1 →
    Summable (fun α : Fin n → ℕ => ∏ j : Fin n, r ^ (α j))
  | 0, _, _, _ => Summable.of_finite
  | n + 1, r, hr0, hr1 => by
      let e : (Fin (n + 1) → ℕ) ≃ ℕ × (Fin n → ℕ) :=
        { toFun := fun α => (α 0, fun j => α j.succ)
          invFun := fun p => Fin.cons p.1 p.2
          left_inv := fun α => by
            ext j
            refine Fin.cases rfl (fun k => rfl) j
          right_inv := fun ⟨a, b⟩ => Prod.ext rfl (by ext j; simp) }
      rw [← e.symm.summable_iff]
      have heq : (fun α : Fin (n + 1) → ℕ => ∏ j : Fin (n + 1), r ^ (α j)) ∘ e.symm =
          fun p : ℕ × (Fin n → ℕ) => r ^ p.1 * ∏ j : Fin n, r ^ (p.2 j) := by
        ext ⟨a, b⟩
        dsimp only [Function.comp_apply, e]
        rw [Fin.prod_univ_succ]
        rfl
      rw [heq]
      exact (summable_geometric_of_lt_one hr0 hr1).mul_of_nonneg
        (summable_pi_fin_pow n hr0 hr1) (fun _ => pow_nonneg hr0 _)
        (fun _ => Finset.prod_nonneg fun _ _ => pow_nonneg hr0 _)

private lemma hermite_exp_sq_summable {n : ℕ} {η : ℝ} (hη : 0 < η) :
    Summable (fun α : Fin n → ℕ =>
      (Real.exp (-η * ((2 * multiIndexLen α + n : ℕ) : ℝ))) ^ 2) := by
  let r : ℝ := Real.exp (-(4 * η))
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hprod : Summable (fun α : Fin n → ℕ => ∏ j : Fin n, r ^ (α j)) :=
    summable_pi_fin_pow n hr0 hr1
  refine (hprod.mul_left (Real.exp (-(2 * η * (n : ℝ))))).congr fun α => ?_
  have hr_pow : (∏ j : Fin n, r ^ (α j)) = Real.exp (-(4 * η) * (multiIndexLen α : ℝ)) := by
    have hterm (j : Fin n) : r ^ (α j) = Real.exp (-(4 * η) * (α j : ℝ)) := by
      dsimp only [r]; rw [← Real.exp_nat_mul]; congr 1; ring
    simp_rw [hterm, ← Real.exp_sum, ← Finset.mul_sum, multiIndexLen_def, Nat.cast_sum]
  rw [hr_pow, ← Real.exp_add, ← Real.exp_nat_mul]
  congr 1
  push_cast
  ring

theorem theorem_1_3_eq_zero {n : ℕ} (hn : 0 < n) (sys : RocklandHeatSystem n)
    {t t' C_t : ℝ} (ht : 0 < t) (ht' : 0 < t') (htt' : t' < 2 * sys.A * sys.c * t)
    {f : HeisenbergGroup n → ℂ} (hf_l2 : MemLp f 2 volume)
    (hbound : ∀ p : HeisenbergGroup n,
      ‖heisenbergConv f (sys.q t) p‖ ≤ C_t * ‖sys.q t' p‖) :
    f =ᵐ[volume] 0 := by
  let qt := sys.q t
  let u : HeisenbergGroup n → ℂ := heisenbergConv f qt
  have hqt_int : Integrable qt volume := sys.q_integrable ht
  have hu_l2 : MemLp u 2 volume := (heisenbergConv_memLp_two hf_l2 hqt_int).1
  have hu_meas : AEStronglyMeasurable u volume := hu_l2.aestronglyMeasurable
  have hq_range : ∀ᵐ lam : ℝ, lam ≠ 0 → ∀ α : Fin n → ℕ,
      hermiteFunLp n |lam| α ∈ Set.range (groupFourierTransform n qt lam) := by
    refine .of_forall fun lam hlam_ne α => ?_
    let m := multiIndexLen α
    have hsurj := (semigroup_injective_surjective_of_ode
      (opOnEigenspace sys.op sys.commutes hlam_ne m)
      (sys.eigenspaceSemigroup hlam_ne m) (sys.semigroup_zero hlam_ne m)
      (sys.semigroup_continuousOn hlam_ne m) (sys.semigroup_hasDerivAt hlam_ne m) ht.le).2
    let target : hermiteEigenspace n lam m :=
      ⟨hermiteFunLp n |lam| α, hermiteFunLp_mem_eigenspace lam α⟩
    obtain ⟨ψ, hψ⟩ := hsurj target
    refine ⟨ψ.1, ?_⟩
    rw [← sys.semigroup_eq_fourier hlam_ne m ht ψ, hψ]
  by_cases hC_pos : 0 < C_t
  swap
  · have hC_le : C_t ≤ 0 := le_of_not_gt hC_pos
    have hu0 : u =ᵐ[volume] 0 := .of_forall fun p => by
      have hp := hbound p
      have h2 : C_t * ‖sys.q t' p‖ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hC_le (norm_nonneg _)
      exact norm_eq_zero.mp (le_antisymm (hp.trans h2) (norm_nonneg _))
    exact ae_zero_of_conv_hermite_range hf_l2 hqt_int hu0 hq_range
  · have hA_pos : 0 < sys.A := sys.hA
    have hc_pos : 0 < sys.c := sys.hc_pos
    have hC₀_pos : 0 < sys.C₀ := sys.hC₀
    let a_exp : ℝ := sys.A / t'
    let C_exp : ℝ := C_t * (sys.C₀ * t' ^ (-(n + 1 : ℤ)))
    have ha_exp : 0 < a_exp := div_pos hA_pos ht'
    have hu_exp : ∀ p : HeisenbergGroup n,
        ‖u p‖ ≤ C_exp * Real.exp (-a_exp * (heisenbergNormSq p.z + |p.s|)) := fun p => by
      calc ‖u p‖
          ≤ C_t * ‖sys.q t' p‖ := hbound p
        _ ≤ C_t * (sys.C₀ * t' ^ (-(n + 1 : ℤ)) *
              Real.exp (-sys.A * (heisenbergNormSq p.z + |p.s|) / t')) :=
            mul_le_mul_of_nonneg_left (sys.q_bound ht' p) hC_pos.le
        _ = C_exp * Real.exp (-a_exp * (heisenbergNormSq p.z + |p.s|)) := by
            dsimp only [C_exp, a_exp]; ring_nf
    have hu_int : Integrable u volume := integrable_exp_decay_heisenberg hu_meas ha_exp hu_exp
    let b : ℝ := (sys.c + t' / (2 * sys.A * t)) / 2
    have hb_lt_c : b < sys.c := by
      have h1 : t' / (2 * sys.A * t) < sys.c := (div_lt_iff₀ (by positivity)).mpr (by linarith)
      dsimp only [b]; linarith
    have hb_pos : 0 < b := by
      have h1 : 0 < t' / (2 * sys.A * t) := by positivity
      dsimp only [b]; linarith
    have hbt_gt : t' < 2 * sys.A * b * t := by
      have h1 : t' / (2 * sys.A * t) < b := by
        have h2 : t' / (2 * sys.A * t) < sys.c := (div_lt_iff₀ (by positivity)).mpr (by linarith)
        dsimp only [b]; linarith
      have h2 := (div_lt_iff₀ (by positivity : 0 < 2 * sys.A * t)).mp h1
      linarith
    have hM : 2 < (4 * sys.A * b * t) / t' := by
      rw [lt_div_iff₀ ht']; linarith
    obtain ⟨δ, hδ, hδ_lt⟩ := exists_delta_exp_add_lt (mul_pos hb_pos ht) hM
    have hfac := l2_conv_factorization hf_l2 hqt_int hu_int
    have hcf_zero : ∀ᵐ lam : ℝ, lam ∈ Ioo 0 (2 * δ) →
        centralFourier u (lam : ℂ) =ᵐ[volume] 0 := by
      filter_upwards [hfac] with lam ⟨hlam_ne, F_lam, hF_hs, hcomp⟩ hlam_mem
      have hlam_pos : 0 < lam := hlam_mem.1
      have hlam_lt : lam < 2 * δ := hlam_mem.2
      let a_lam : ℝ := sys.A / (t' * lam)
      let C_lam : ℝ := C_exp * (2 / a_exp)
      have ha_lam : 0 < a_lam := by positivity
      have hg_meas : AEStronglyMeasurable (centralFourier u (lam : ℂ)) volume :=
        (centralFourier_integrable hu_int lam).1.aestronglyMeasurable
      have hg_bd (z : Fin n → ℂ) :
          ‖centralFourier u (lam : ℂ) z‖ ≤
            C_lam * Real.exp (-a_lam * lam * heisenbergNormSq z) := by
        have him : |(lam : ℂ).im| < a_exp := by simpa using ha_exp
        have hnb := centralFourier_norm_le ha_exp hu_exp him z
        simp only [Complex.ofReal_im, abs_zero, sub_zero] at hnb
        have ha_eq : -a_lam * lam = -a_exp := by
          dsimp only [a_lam, a_exp]; field_simp [ht'.ne', hlam_pos.ne']
        rwa [ha_eq]
      have hhs : IsHilbertSchmidtExpWeighted n lam (b * t)
          (weylTransform n lam (centralFourier u (lam : ℂ))) := by
        let v : (Fin n → ℕ) → L2Rn n := fun α =>
          (Real.exp (b * t * ((2 * multiIndexLen α + n : ℕ) : ℝ) * |lam|) : ℂ) •
            groupFourierTransform n qt lam (hermiteFunLp n |lam| α)
        have hv_bd (α : Fin n → ℕ) :
            ‖v α‖ ≤ Real.exp
              (-((sys.c - b) * t * |lam|) * ((2 * multiIndexLen α + n : ℕ) : ℝ)) := by
          let m := multiIndexLen α
          let φ : hermiteEigenspace n lam m :=
            ⟨hermiteFunLp n |lam| α, hermiteFunLp_mem_eigenspace lam α⟩
          have hnorm_φ : ‖φ‖ = 1 := by
            change ‖hermiteFunLp n |lam| α‖ = 1
            have h1 := inner_hermiteFunLp (n := n) (abs_ne_zero.mpr hlam_ne) α α
            simp only [↓reduceIte] at h1
            have hc : ⟪hermiteFunLp n |lam| α, hermiteFunLp n |lam| α⟫_ℂ =
                ((‖hermiteFunLp n |lam| α‖ ^ 2 : ℝ) : ℂ) := by
              rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
            have hsq : ‖hermiteFunLp n |lam| α‖ ^ 2 = 1 :=
              Complex.ofReal_injective (hc.symm.trans h1)
            have hprod : (‖hermiteFunLp n |lam| α‖ - 1) *
                (‖hermiteFunLp n |lam| α‖ + 1) = 0 := by linarith
            rcases mul_eq_zero.mp hprod with h | h
            · linarith
            · linarith [norm_nonneg (hermiteFunLp n |lam| α)]
          have hdec := semigroup_norm_le_of_coercive
            (opOnEigenspace sys.op sys.commutes hlam_ne m)
            (sys.eigenspaceSemigroup hlam_ne m)
            (fun w => rockland_eigenspace_coercive sys hlam_ne m w)
            (sys.semigroup_zero hlam_ne m)
            (sys.semigroup_continuousOn hlam_ne m)
            (sys.semigroup_hasDerivAt hlam_ne m) ht.le φ
          rw [hnorm_φ, mul_one] at hdec
          have heq_f : groupFourierTransform n qt lam (hermiteFunLp n |lam| α) =
              (sys.eigenspaceSemigroup hlam_ne m t φ : L2Rn n) :=
            (sys.semigroup_eq_fourier hlam_ne m ht φ).symm
          dsimp only [v]
          rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, heq_f]
          calc Real.exp (b * t * ((2 * m + n : ℕ) : ℝ) * |lam|) *
                ‖(sys.eigenspaceSemigroup hlam_ne m t φ : L2Rn n)‖
              ≤ Real.exp (b * t * ((2 * m + n : ℕ) : ℝ) * |lam|) *
                  Real.exp (-(sys.c * ((2 * m + n : ℕ) : ℝ) * |lam|) * t) := by
                gcongr
                exact hdec
            _ = Real.exp (-((sys.c - b) * t * |lam|) * ((2 * m + n : ℕ) : ℝ)) := by
                rw [← Real.exp_add]; congr 1; ring
        have hv_sum : Summable (fun α : Fin n → ℕ => ‖v α‖ ^ 2) := by
          have hη : 0 < (sys.c - b) * t * |lam| :=
            mul_pos (mul_pos (sub_pos.mpr hb_lt_c) ht) (abs_pos.mpr hlam_ne)
          refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun α => ?_)
            (hermite_exp_sq_summable hη)
          exact pow_le_pow_left₀ (norm_nonneg _) (hv_bd α) 2
        obtain ⟨T_op, hT_hs, hT_eq⟩ := isHilbertSchmidt_of_basis_summable hlam_ne v hv_sum
        refine ⟨F_lam.comp T_op, isHilbertSchmidt_comp_left F_lam hT_hs, fun α => ?_⟩
        have hgf_u : groupFourierTransform n u lam =
            weylTransform n lam (centralFourier u (lam : ℂ)) :=
          groupFourierTransform_eq_weylTransform_centralFourier hu_int lam
        have hev := congrFun (congrArg DFunLike.coe hcomp) (hermiteFunLp n |lam| α)
        change groupFourierTransform n u lam (hermiteFunLp n |lam| α) =
          F_lam (groupFourierTransform n qt lam (hermiteFunLp n |lam| α)) at hev
        rw [ContinuousLinearMap.comp_apply, hT_eq α, ← hgf_u, hev, map_smul]
      have hab_lam : 1 / 4 < a_lam * Real.tanh ((b * t) * lam / 2) := by
        have hlt_y : (b * t) * lam / 2 < (b * t) * δ := by
          simpa only [mul_div_assoc] using
            mul_lt_mul_of_pos_left (by linarith : lam / 2 < δ) (mul_pos hb_pos ht)
        have htanh := div_exp_add_lt_tanh (mul_pos hb_pos ht) hδ
          (half_pos (mul_pos (mul_pos hb_pos ht) hlam_pos)) hlt_y
        have hdiv : (t' * lam) / (4 * sys.A) <
            (b * t * lam) / (Real.exp (b * t * δ) + Real.exp (-(b * t) * δ)) := by
          have hpos_den : 0 < Real.exp (b * t * δ) + Real.exp (-(b * t) * δ) := by positivity
          have h4A : 0 < 4 * sys.A := by positivity
          rw [div_lt_div_iff₀ h4A hpos_den]
          have h1 : t' * (Real.exp (b * t * δ) + Real.exp (-(b * t) * δ)) <
              4 * sys.A * b * t := by
            have := (lt_div_iff₀ ht').mp hδ_lt
            linarith
          nlinarith
        have hmain : (t' * lam) / (4 * sys.A) < Real.tanh (b * t * lam / 2) := by
          refine hdiv.trans ?_
          simpa only [show 2 * (b * t * lam / 2) = b * t * lam by ring] using htanh
        have hmul := mul_lt_mul_of_pos_left hmain ha_lam
        have hlhs : a_lam * ((t' * lam) / (4 * sys.A)) = 1 / 4 := by
          dsimp only [a_lam]
          field_simp [sys.hA.ne', ht'.ne', hlam_pos.ne']
        rwa [hlhs] at hmul
      exact theorem_2_1 hn hlam_pos hg_meas ha_lam (mul_pos hb_pos ht) hab_lam hg_bd hhs
    have hu0 : u =ᵐ[volume] 0 :=
      ae_zero_of_exp_decay_of_centralFourier_ae_interval_zero hu_meas ha_exp hδ hu_exp hcf_zero
    exact ae_zero_of_conv_hermite_range hf_l2 hqt_int hu0 hq_range

/-- **Theorem 1.3** (`main.tex:163-167`): Let $L$ be a non-negative Rockland operator homogeneous
of degree 2 commuting with $\mathcal{L}$ and satisfying $\pi_\lambda(L) \ge c H(\lambda)$ for
all $\lambda \ne 0$, with heat kernel $q_t(z, s)$. For any non-trivial $f \in L^2(H^n)$, there is
a constant $B > 0$ (specifically $B = 2 A c$, `main.tex:292`) such that the estimate
$|f * q_t(z, s)| \le C_t |q_{t'}(z, s)|$ is impossible whenever $0 < t' < B t$. -/
theorem theorem_1_3 {n : ℕ} (hn : 0 < n) (sys : RocklandHeatSystem n) :
    ∃ B > 0, ∀ {f : HeisenbergGroup n → ℂ} {t t' C_t : ℝ},
      MemLp f 2 volume → ¬ (f =ᵐ[volume] 0) → 0 < t → 0 < t' → t' < B * t →
        ¬ (∀ p : HeisenbergGroup n, ‖heisenbergConv f (sys.q t) p‖ ≤ C_t * ‖sys.q t' p‖) :=
  ⟨2 * sys.A * sys.c, mul_pos (mul_pos two_pos sys.hA) sys.hc_pos,
    fun hf_l2 hfnz ht ht' htt' hbd => hfnz (theorem_1_3_eq_zero hn sys ht ht' htt' hf_l2 hbd)⟩

/-! ### 4. Second-Order Uniformly Elliptic Operators on $\mathbb{R}^n$ and Theorem 1.4 -/

/-- A second-order uniformly elliptic differential operator $P(x, D)$ on $\mathbb{R}^n$
(`main.tex:180-182`, `main.tex:377`), together with its action on the finite Hermite span
`(Fin n → ℕ) →₀ ℂ`. -/
structure EuclideanSecondOrderOp (n : ℕ) where
  /-- Principal second-order symbol matrix $(a_{jk}(x))_{1 \le j,k \le n}$. -/
  principal : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ
  /-- Symmetry of the principal second-order symbol matrix $(a_{jk}(x))$. -/
  principal_symm : ∀ x : Fin n → ℝ, (principal x).IsSymm
  /-- First-order drift coefficient vector $(b_j(x))_{1 \le j \le n}$. -/
  firstOrder : (Fin n → ℝ) → (Fin n → ℂ)
  /-- Zero-order potential term $c(x)$. -/
  zeroOrder : (Fin n → ℝ) → ℂ
  /-- Uniform ellipticity constant $\theta > 0$. -/
  ellipticConst : ℝ
  helliptic : 0 < ellipticConst
  uniformlyElliptic : ∀ x v : Fin n → ℝ,
    ellipticConst * (∑ j : Fin n, v j ^ 2) ≤
      ∑ j : Fin n, ∑ k : Fin n, principal x j k * v j * v k
  /-- Action of $P$ on the finite span of Hermite functions. -/
  onHermiteSpan : ((Fin n → ℕ) →₀ ℂ) →ₗ[ℂ] ((Fin n → ℕ) →₀ ℂ)
  /-- Consistency of `onHermiteSpan` with the genuine differential operator `P(x, D)` on
  Hermite basis functions. -/
  onHermiteSpan_eq : ∀ (α : Fin n → ℕ) (x : Fin n → ℝ),
    (onHermiteSpan (Finsupp.single α 1)).sum (fun β c => c * (hermiteFun n β x : ℂ)) =
      euclideanSecondOrderApply principal firstOrder zeroOrder
        (fun y => (hermiteFun n α y : ℂ)) x

/-- Package pairing a second-order uniformly elliptic operator $P$ on $\mathbb{R}^n$ commuting
with $H = -\Delta + |x|^2$ and satisfying $P \ge c H$ (`main.tex:179-186`, `main.tex:323-335`)
with its heat semigroup $e^{-tP}$ and Davies [4] heat kernel $K_t(x, y)$. -/
structure EllipticHermiteSystem (n : ℕ) where
  /-- Underlying second-order uniformly elliptic operator $P$. -/
  op : EuclideanSecondOrderOp n
  commutes_hermite : Commute op.onHermiteSpan (dPiOp n 1 (sublaplacianOp n))
  /-- Coercivity constant $c > 0$ such that $P \ge c H$. -/
  c : ℝ
  hc_pos : 0 < c
  coercive : ∀ u : (Fin n → ℕ) →₀ ℂ,
    c * (hermiteCoeffInner (dPiOp n 1 (sublaplacianOp n) u) u).re ≤
      (hermiteCoeffInner (op.onHermiteSpan u) u).re
  /-- Davies heat kernel $K_t(x, y)$ associated with $e^{-tP}$. -/
  K : ℝ → (Fin n → ℝ) → (Fin n → ℝ) → ℂ
  /-- Prefactor constant $C_0 > 0$ in the Davies Gaussian bound. -/
  C₀ : ℝ
  hC₀ : 0 < C₀
  /-- Gaussian exponent constant $A > 0$ in the Davies heat kernel bound. -/
  A : ℝ
  hA : 0 < A
  K_bound : ∀ {t : ℝ}, 0 < t → ∀ x y : Fin n → ℝ,
    ‖K t x y‖ ≤ C₀ * t ^ (-(n : ℝ) / 2) * Real.exp (-A * (∑ j : Fin n, (x j - y j) ^ 2) / t)
  /-- Heat semigroup $t \mapsto e^{-tP}$ as bounded linear operators on $L^2(\mathbb{R}^n)$. -/
  semigroup : ℝ → L2Rn n →L[ℂ] L2Rn n
  semigroup_zero : semigroup 0 = ContinuousLinearMap.id ℂ (L2Rn n)
  semigroup_kernel_rep : ∀ {t : ℝ}, 0 < t → ∀ f : L2Rn n,
    (semigroup t f : (Fin n → ℝ) → ℂ) =ᵐ[volume]
      fun x : Fin n → ℝ => ∫ y : Fin n → ℝ, K t x y * f y
  semigroup_selfAdjoint_hermite : ∀ {t : ℝ}, 0 < t → ∀ (f : L2Rn n) (α : Fin n → ℕ),
    ⟪semigroup t f, hermiteFunLp n 1 α⟫_ℂ = ⟪f, semigroup t (hermiteFunLp n 1 α)⟫_ℂ
  /-- Restriction of $e^{-tP}$ to each finite-dimensional Hermite eigenspace $V_m(1)$. -/
  semigroupEigenspace : ∀ (m : ℕ),
    ℝ → (hermiteEigenspace n 1 m →ₗ[ℂ] hermiteEigenspace n 1 m)
  eigenspace_zero : ∀ (m : ℕ), semigroupEigenspace m 0 = LinearMap.id
  eigenspace_eq_semigroup : ∀ (m : ℕ) {t : ℝ}, 0 ≤ t → ∀ φ : hermiteEigenspace n 1 m,
    (semigroupEigenspace m t φ : L2Rn n) = semigroup t (φ : L2Rn n)
  eigenspace_continuousOn : ∀ (m : ℕ) (φ : hermiteEigenspace n 1 m),
    ContinuousOn (fun t => semigroupEigenspace m t φ) (Ici 0)
  eigenspace_hasDerivAt : ∀ (m : ℕ) (φ : hermiteEigenspace n 1 m) {s : ℝ}, 0 < s →
    HasDerivAt (fun t => semigroupEigenspace m t φ)
      (-(hermiteEigenspaceEndo op.onHermiteSpan one_ne_zero m commutes_hermite
        (semigroupEigenspace m s φ))) s

private def ellipticOnEigenspace {n : ℕ} (sys : EllipticHermiteSystem n) (m : ℕ) :
    hermiteEigenspace n 1 m →ₗ[ℂ] hermiteEigenspace n 1 m :=
  hermiteEigenspaceEndo sys.op.onHermiteSpan one_ne_zero m sys.commutes_hermite

private lemma elliptic_eigenspace_coercive {n : ℕ} (sys : EllipticHermiteSystem n) (m : ℕ)
    (φ : hermiteEigenspace n 1 m) :
    sys.c * ((2 * m + n : ℕ) : ℝ) * ‖φ‖ ^ 2 ≤
      (⟪ellipticOnEigenspace sys m φ, φ⟫_ℂ).re := by
  dsimp only [ellipticOnEigenspace]
  rw [hermiteEigenspaceEndo_inner_re]
  let u := Classical.choose (coeffEval_surjective_eigenspace one_ne_zero m φ.1 φ.2)
  have hu := Classical.choose_spec (coeffEval_surjective_eigenspace one_ne_zero m φ.1 φ.2)
  have hcoe := sys.coercive u
  rw [sublaplacian_inner_on_coeffEigenspace one_ne_zero m hu.1, abs_one, mul_one, hu.2] at hcoe
  have hnorm : ‖(φ : L2Rn n)‖ = ‖φ‖ := rfl
  simpa only [hnorm, mul_assoc] using hcoe

theorem theorem_1_4_eq_zero {n : ℕ} (hn : 0 < n) (sys : EllipticHermiteSystem n)
    {t t' C : ℝ} (ht : 0 < t) (ht' : 0 < t') (htt' : t' < 2 * sys.A * Real.tanh (sys.c * t))
    {f : L2Rn n}
    (hbound : ∀ x : Fin n → ℝ,
      ‖∫ y : Fin n → ℝ, sys.K t x y * f y‖ ≤ C * ‖sys.K t' x 0‖) :
    f = 0 := by
  let ut : (Fin n → ℝ) → ℂ := fun x => ∫ y : Fin n → ℝ, sys.K t x y * f y
  have hut_ae : (sys.semigroup t f : (Fin n → ℝ) → ℂ) =ᵐ[volume] ut :=
    sys.semigroup_kernel_rep ht f
  have hut_meas : AEStronglyMeasurable ut volume :=
    (Lp.aestronglyMeasurable (sys.semigroup t f)).congr hut_ae
  have hut_bound_exp : ∀ x : Fin n → ℝ,
      ‖ut x‖ ≤ (max C 0 * sys.C₀ * t' ^ (-(n : ℝ) / 2)) *
        Real.exp (-(sys.A / t') * ∑ j : Fin n, (x j) ^ 2) := fun x => by
    have h1 := hbound x
    have hK := sys.K_bound ht' x 0
    simp only [Pi.zero_apply, sub_zero] at hK
    have hCmax : C * ‖sys.K t' x 0‖ ≤ max C 0 * ‖sys.K t' x 0‖ :=
      mul_le_mul_of_nonneg_right (le_max_left C 0) (norm_nonneg _)
    calc ‖ut x‖
        ≤ C * ‖sys.K t' x 0‖ := h1
      _ ≤ max C 0 * ‖sys.K t' x 0‖ := hCmax
      _ ≤ max C 0 * (sys.C₀ * t' ^ (-(n : ℝ) / 2) *
            Real.exp (-sys.A * (∑ j : Fin n, (x j) ^ 2) / t')) :=
          mul_le_mul_of_nonneg_left hK (le_max_right C 0)
      _ = (max C 0 * sys.C₀ * t' ^ (-(n : ℝ) / 2)) *
            Real.exp (-(sys.A / t') * ∑ j : Fin n, (x j) ^ 2) := by
          ring_nf
  let M : ℝ := max (max C 0 * sys.C₀ * t' ^ (-(n : ℝ) / 2)) ‖f‖
  have hut_M (x : Fin n → ℝ) :
      ‖ut x‖ ≤ M * Real.exp (-(sys.A / t') * ∑ j : Fin n, (x j) ^ 2) :=
    (hut_bound_exp x).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
  have hcoeff_bd (α : Fin n → ℕ) :
      ‖∫ x : Fin n → ℝ, ut x * (hermiteFun n α x : ℂ)‖ ≤
        M * Real.exp (-(sys.c * t) * ((2 * multiIndexLen α + n : ℕ) : ℝ)) := by
    let m := multiIndexLen α
    let φ : hermiteEigenspace n 1 m :=
      ⟨hermiteFunLp n 1 α, by simpa only [abs_one] using hermiteFunLp_mem_eigenspace 1 α⟩
    have hnorm_φ : ‖φ‖ = 1 := by
      change ‖hermiteFunLp n 1 α‖ = 1
      have h1 := inner_hermiteFunLp (n := n) one_ne_zero α α
      simp only [↓reduceIte] at h1
      have hc : ⟪hermiteFunLp n 1 α, hermiteFunLp n 1 α⟫_ℂ =
          ((‖hermiteFunLp n 1 α‖ ^ 2 : ℝ) : ℂ) := by
        rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
      have hsq : ‖hermiteFunLp n 1 α‖ ^ 2 = 1 := Complex.ofReal_injective (hc.symm.trans h1)
      have hprod : (‖hermiteFunLp n 1 α‖ - 1) * (‖hermiteFunLp n 1 α‖ + 1) = 0 := by linarith
      rcases mul_eq_zero.mp hprod with h | h
      · linarith
      · linarith [norm_nonneg (hermiteFunLp n 1 α)]
    have hdec := semigroup_norm_le_of_coercive
      (ellipticOnEigenspace sys m) (sys.semigroupEigenspace m)
      (fun w => elliptic_eigenspace_coercive sys m w)
      (sys.eigenspace_zero m)
      (sys.eigenspace_continuousOn m)
      (sys.eigenspace_hasDerivAt m) ht.le φ
    rw [hnorm_φ, mul_one] at hdec
    have heq_int : ∫ x : Fin n → ℝ, ut x * (hermiteFun n α x : ℂ) =
        ⟪hermiteFunLp n 1 α, sys.semigroup t f⟫_ℂ := by
      rw [MeasureTheory.L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hut_ae, hermiteFunLp_coeFn (n := n) one_ne_zero α] with x hx1 hx2
      rw [hx1, hx2, hermiteFunScaled_one, RCLike.inner_apply, Complex.conj_ofReal, mul_comm]
    rw [heq_int, ← inner_conj_symm, Complex.norm_conj, sys.semigroup_selfAdjoint_hermite ht f α]
    have hcs : ‖⟪f, sys.semigroup t (hermiteFunLp n 1 α)⟫_ℂ‖ ≤
        ‖f‖ * ‖sys.semigroup t (hermiteFunLp n 1 α)‖ := norm_inner_le_norm _ _
    have heq_semi : sys.semigroup t (hermiteFunLp n 1 α) =
        (sys.semigroupEigenspace m t φ : L2Rn n) :=
      (sys.eigenspace_eq_semigroup m ht.le φ).symm
    rw [heq_semi] at hcs ⊢
    calc ‖⟪f, (sys.semigroupEigenspace m t φ : L2Rn n)⟫_ℂ‖
        ≤ ‖f‖ * ‖sys.semigroupEigenspace m t φ‖ := hcs
      _ ≤ M * Real.exp (-(sys.c * ((2 * m + n : ℕ) : ℝ)) * t) :=
          mul_le_mul (le_max_right _ _) hdec (norm_nonneg _)
            (le_trans (norm_nonneg _) (le_max_right _ _))
      _ = M * Real.exp (-(sys.c * t) * ((2 * m + n : ℕ) : ℝ)) := by ring_nf
  have ha : 0 < sys.A / t' := div_pos sys.hA ht'
  have hb : 0 < sys.c * t := mul_pos sys.hc_pos ht
  have hab : 1 / 2 < (sys.A / t') * Real.tanh (sys.c * t) := by
    rw [div_mul_eq_mul_div, lt_div_iff₀ ht']
    linarith
  have hut_zero : ut =ᵐ[volume] 0 :=
    theorem_2_2 hn hut_meas ha hb hab hut_M hcoeff_bd
  have hsemi_zero : sys.semigroup t f = 0 := by
    refine Lp.ext ?_
    filter_upwards [hut_ae, hut_zero, Lp.coeFn_zero ℂ 2 (volume : Measure (Fin n → ℝ))] with
      x hx1 hx2 hx3
    rw [hx1, hx2, hx3]
  have hf_ortho (α : Fin n → ℕ) : ⟪f, hermiteFunLp n 1 α⟫_ℂ = 0 := by
    let m := multiIndexLen α
    have hsurj := (semigroup_injective_surjective_of_ode
      (ellipticOnEigenspace sys m) (sys.semigroupEigenspace m)
      (sys.eigenspace_zero m) (sys.eigenspace_continuousOn m)
      (sys.eigenspace_hasDerivAt m) ht.le).2
    let target : hermiteEigenspace n 1 m :=
      ⟨hermiteFunLp n 1 α, by simpa only [abs_one] using hermiteFunLp_mem_eigenspace 1 α⟩
    obtain ⟨ψ, hψ⟩ := hsurj target
    obtain ⟨u, _, hu⟩ := coeffEval_surjective_eigenspace one_ne_zero m ψ.1 ψ.2
    have heq_target : (hermiteFunLp n 1 α) = sys.semigroup t (ψ : L2Rn n) := by
      have := congrArg Subtype.val hψ
      rw [← sys.eigenspace_eq_semigroup m ht.le ψ]
      exact this.symm
    have hsum_u : coeffEval 1 u = ∑ β ∈ u.support, u β • hermiteFunLp n 1 β := by
      dsimp only [coeffEval, LinearMap.coe_mk, AddHom.coe_mk, Finsupp.sum]
      refine Finset.sum_congr rfl fun β _ => ?_
      rw [abs_one]
    rw [heq_target, ← hu, hsum_u, map_sum, inner_sum]
    refine Finset.sum_eq_zero fun β _ => ?_
    rw [map_smul, inner_smul_right, ← sys.semigroup_selfAdjoint_hermite ht f β, hsemi_zero,
      inner_zero_left, mul_zero]
  let b := hermiteBasis n 1 one_ne_zero
  apply b.repr.injective
  ext1
  funext α
  rw [map_zero, lp.coeFn_zero, Pi.zero_apply, HilbertBasis.repr_apply_apply]
  have hbα : b α = hermiteFunLp n 1 α := by simp [b, coe_hermiteBasis]
  rw [hbα, ← inner_conj_symm (hermiteFunLp n 1 α) f, hf_ortho α, map_zero]

/-- **Theorem 1.4** (`main.tex:179-186`): Let $P = P(x, D)$ be a second-order uniformly elliptic
differential operator on $\mathbb{R}^n$ commuting with $H = -\Delta + |x|^2$ and satisfying
$P \ge c H$ for some $c > 0$, with heat kernel $K_t(x, y)$ and $u(x, t) = e^{-tP}f(x)$.
For any non-trivial $f \in L^2(\mathbb{R}^n)$, there is a constant $B > 0$ (specifically $B = 2A$,
`main.tex:334`) such that $|u(x, t)| \le C |K_{t'}(x, 0)|$ is impossible for any
$0 < t' < B \tanh(ct)$. -/
theorem theorem_1_4 {n : ℕ} (hn : 0 < n) (sys : EllipticHermiteSystem n) :
    ∃ B > 0, ∀ {f : L2Rn n} {t t' C : ℝ},
      f ≠ 0 → 0 < t → 0 < t' → t' < B * Real.tanh (sys.c * t) →
        ¬ (∀ x : Fin n → ℝ, ‖∫ y : Fin n → ℝ, sys.K t x y * f y‖ ≤ C * ‖sys.K t' x 0‖) :=
  ⟨2 * sys.A, mul_pos two_pos sys.hA,
    fun hfnz ht ht' htt' hbd => hfnz (theorem_1_4_eq_zero hn sys ht ht' htt' hbd)⟩

attribute [nolint defsWithUnderscore] sublaplacianOp dPiX dPiY dPiZ dPiT dPiOp hermiteCoeffInner
  CommutesSublaplacian hermiteCoeffEigenspace coeffEval hermiteEigenspaceEndo opOnEigenspace
  RocklandHeatKernelData.q RocklandHeatKernelData.C₀ RocklandHeatKernelData.A
  RocklandHeatKernelData.eigenspaceSemigroup
  RocklandHeatSystem.op RocklandHeatSystem.c RocklandHeatSystem.q RocklandHeatSystem.C₀
  RocklandHeatSystem.A RocklandHeatSystem.eigenspaceSemigroup EuclideanSecondOrderOp.principal
  EuclideanSecondOrderOp.principal_symm EuclideanSecondOrderOp.firstOrder
  EuclideanSecondOrderOp.zeroOrder EuclideanSecondOrderOp.ellipticConst
  EuclideanSecondOrderOp.onHermiteSpan EuclideanSecondOrderOp.onHermiteSpan_eq
  EllipticHermiteSystem.op EllipticHermiteSystem.c EllipticHermiteSystem.K EllipticHermiteSystem.C₀
  EllipticHermiteSystem.A EllipticHermiteSystem.semigroup EllipticHermiteSystem.semigroupEigenspace

end Papers.thangavelu_hardys_theorem_heisenberg_group_2001

end
