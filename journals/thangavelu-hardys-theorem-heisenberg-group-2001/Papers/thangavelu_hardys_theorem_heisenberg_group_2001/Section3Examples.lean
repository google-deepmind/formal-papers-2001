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

public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.thangavelu_hardys_theorem_heisenberg_group_2001.Defs
public import Papers.thangavelu_hardys_theorem_heisenberg_group_2001.RocklandElliptic

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.Tactic.Linter.Style
import Papers.thangavelu_hardys_theorem_heisenberg_group_2001.HeatKernel
import Papers.thangavelu_hardys_theorem_heisenberg_group_2001.HeatKernelWeyl
import Papers.thangavelu_hardys_theorem_heisenberg_group_2001.HeisenbergConv
import Papers.thangavelu_hardys_theorem_heisenberg_group_2001.HeisenbergHardy
import Papers.thangavelu_hardys_theorem_heisenberg_group_2001.HeisenbergUniqueness
import Papers.thangavelu_hardys_theorem_heisenberg_group_2001.HermiteFunctions
import Papers.thangavelu_hardys_theorem_heisenberg_group_2001.OperatorAction
import Papers.thangavelu_hardys_theorem_heisenberg_group_2001.SchrodingerRep

/-!
# Section 3 Examples: Folland–Stein, $U(n)$/$T(n)$ Operators, and Kernel Transfer

This module formalizes Section 3 of Thangavelu (2001) (`main.tex:337-390`):

* **Folland–Stein operators (`follandSteinOp`)**: $\mathcal{L}_\gamma = \mathcal{L} + i\gamma T$,
  proving Rockland property (`follandSteinOp_isRocklandOp`) for admissible $|\gamma| \ne 2k + n$,
  coercivity $\pi_\lambda(\mathcal{L}_\gamma) \ge (1 - |\gamma|/n) H(\lambda)$ for
  $|\gamma| < n$, and Theorem 1.3 (`follandStein_theorem_1_3`).
* **$K$-invariant and $T(n)$-invariant partial sublaplacians (`unitaryAction`,
  `partialSublaplacianOp`, `linearCombPartialSublaplacianOp`)**: $U(n)$-invariance of the
  Heisenberg group law and heat kernel $p_t$, coercivity of $\sum_{j=1}^n c_j \mathcal{L}_j$
  with $c_{\min} = \min_j c_j$, and Theorem 1.3 (`linearCombPartialSublaplacianOp_theorem_1_3`).
* **Transferred operators $\pi_1(L)$ (`transferredKernel`, `transferredKernel_gaussian_decay`,
  `pi1_kernel_transfer`)**: the Euclidean kernel relation
  $$K(\xi, \eta) = \int_{\mathbb{R}} \int_{\mathbb{R}^n}
    p(x + i(\eta - \xi), s) e^{i s} e^{(i/2) x \cdot (\xi + \eta)}\,dx\,ds$$
  and preservation of Gaussian decay.

Unconditional non-vacuity witnesses for Theorems 1.1–1.4 and Section 3 are constructed in
`NonVacuity.lean`.
-/

public section

noncomputable section

open MeasureTheory Complex Real Set Filter Topology
open scoped ENNReal InnerProductSpace ComplexInnerProductSpace

namespace Papers.thangavelu_hardys_theorem_heisenberg_group_2001

/-! ### 1. Folland–Stein Operators $\mathcal{L}_\gamma = \mathcal{L} + i\gamma T$ -/

/-- The Folland–Stein operator $\mathcal{L}_\gamma = \mathcal{L} + i\gamma T$ (`main.tex:339`). -/
@[expose, nolint defsWithUnderscore]
def follandSteinOp (n : ℕ) (γ : ℝ) : LeftInvariantHomog2Op n where
  coeff := 1
  centralCoeff := (γ : ℂ)

theorem follandSteinOp_zero_eq (n : ℕ) : follandSteinOp n 0 = sublaplacianOp n := rfl

private lemma dPiOp_sub_part_eq {n : ℕ} (lam : ℝ) (M : Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ)
    (β : ℂ) :
    dPiOp n lam ⟨M, β⟩ =
      dPiOp n lam ⟨M, 0⟩ + (Complex.I * β) • dPiT n lam := by
  refine LinearMap.ext fun u => ?_
  rw [LinearMap.add_apply, LinearMap.smul_apply, dPiOp_apply, dPiOp_apply]
  simp

theorem dPiOp_follandStein_single (n : ℕ) (γ lam : ℝ) (α : Fin n → ℕ) :
    dPiOp n lam (follandSteinOp n γ) (Finsupp.single α 1) =
      ((((2 * multiIndexLen α + n : ℕ) : ℝ) * |lam| - γ * lam : ℝ) : ℂ) •
        Finsupp.single α 1 := by
  have hsplit : follandSteinOp n γ = ⟨(sublaplacianOp n).coeff, (γ : ℂ)⟩ := rfl
  rw [hsplit, dPiOp_sub_part_eq, LinearMap.add_apply]
  have hsub : (⟨(sublaplacianOp n).coeff, (0 : ℂ)⟩ : LeftInvariantHomog2Op n) =
      sublaplacianOp n := rfl
  rw [hsub, dPiOp_sublaplacian_single, LinearMap.smul_apply, dPiT_apply, smul_smul, ← add_smul]
  congr 1
  have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
  calc ((((2 * multiIndexLen α + n : ℕ) : ℝ) * |lam| : ℝ) : ℂ) +
        Complex.I * (γ : ℂ) * (Complex.I * (lam : ℂ))
      = ((((2 * multiIndexLen α + n : ℕ) : ℝ) * |lam| : ℝ) : ℂ) +
          (Complex.I * Complex.I) * ((γ : ℂ) * (lam : ℂ)) := by ring
    _ = ((((2 * multiIndexLen α + n : ℕ) : ℝ) * |lam| - γ * lam : ℝ) : ℂ) := by
          rw [hI2]; push_cast; ring

private lemma finsupp_expand {ι : Type*} (u : ι →₀ ℂ) :
    u = ∑ α ∈ u.support, u α • Finsupp.single α (1 : ℂ) := by
  classical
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

private lemma diag_op_coeff {n : ℕ} {T : ((Fin n → ℕ) →₀ ℂ) →ₗ[ℂ] ((Fin n → ℕ) →₀ ℂ)}
    {μ : (Fin n → ℕ) → ℝ}
    (hsingle : ∀ α : Fin n → ℕ, T (Finsupp.single α 1) = (μ α : ℂ) • Finsupp.single α 1)
    (u : (Fin n → ℕ) →₀ ℂ) (α : Fin n → ℕ) :
    T u α = (μ α : ℂ) * u α := by
  conv_lhs => rw [finsupp_expand u]
  rw [map_sum]
  simp only [map_smul, hsingle, Finset.sum_apply', Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
    Finsupp.single_apply, mul_ite, mul_one, mul_zero]
  by_cases hα : α ∈ u.support
  · rw [Finset.sum_eq_single α (fun β _ hβα => by simp [hβα]) (fun h => absurd hα h)]
    simp [mul_comm]
  · rw [Finset.sum_eq_zero (fun β hβ => by
      have hne : β ≠ α := fun h => hα (h ▸ hβ)
      simp [hne])]
    rw [Finsupp.notMem_support_iff.mp hα, mul_zero]

private lemma diag_op_commutes {n : ℕ} {T S : ((Fin n → ℕ) →₀ ℂ) →ₗ[ℂ] ((Fin n → ℕ) →₀ ℂ)}
    {μ ν : (Fin n → ℕ) → ℝ}
    (hT : ∀ α : Fin n → ℕ, T (Finsupp.single α 1) = (μ α : ℂ) • Finsupp.single α 1)
    (hS : ∀ α : Fin n → ℕ, S (Finsupp.single α 1) = (ν α : ℂ) • Finsupp.single α 1) :
    Commute T S := by
  rw [commute_iff_eq]
  refine LinearMap.ext fun u => ?_
  ext α
  change T (S u) α = S (T u) α
  rw [diag_op_coeff hT, diag_op_coeff hS, diag_op_coeff hS, diag_op_coeff hT]
  ring

private lemma diag_op_hermiteCoeffInner_re {n : ℕ}
    {T : ((Fin n → ℕ) →₀ ℂ) →ₗ[ℂ] ((Fin n → ℕ) →₀ ℂ)} {μ : (Fin n → ℕ) → ℝ}
    (hsingle : ∀ α : Fin n → ℕ, T (Finsupp.single α 1) = (μ α : ℂ) • Finsupp.single α 1)
    (u : (Fin n → ℕ) →₀ ℂ) :
    (hermiteCoeffInner (T u) u).re = ∑ α ∈ u.support, μ α * ‖u α‖ ^ 2 := by
  have hsub : (T u).support ⊆ u.support := by
    intro α hα
    rw [Finsupp.mem_support_iff, diag_op_coeff hsingle] at hα
    exact Finsupp.mem_support_iff.mpr (right_ne_zero_of_mul hα)
  rw [hermiteCoeffInner_def]
  rw [Finset.sum_subset hsub (fun α _ hα => by
    have hz : T u α = 0 := Finsupp.notMem_support_iff.mp hα
    rw [hz, map_zero, zero_mul])]
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [diag_op_coeff hsingle, map_mul, Complex.conj_ofReal, mul_assoc]
  have hc : starRingEnd ℂ (u α) * u α = ((‖u α‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.conj_mul', Complex.ofReal_pow]
  rw [hc, ← Complex.ofReal_mul, Complex.ofReal_re]

theorem follandSteinOp_commutesSublaplacian (n : ℕ) (γ : ℝ) :
    CommutesSublaplacian (follandSteinOp n γ) := fun lam _ =>
  diag_op_commutes (dPiOp_follandStein_single n γ lam) (dPiOp_sublaplacian_single lam)

theorem follandSteinOp_isRocklandOp {n : ℕ} (hn : 0 < n) {γ : ℝ}
    (hadm : ∀ k : ℕ, |γ| ≠ ((2 * k + n : ℕ) : ℝ)) :
    IsRocklandOp (follandSteinOp n γ) where
  char_injective ξ hξ := by
    dsimp only [follandSteinOp]
    have hsum : (∑ j : Fin (2 * n), ∑ k : Fin (2 * n),
        (1 : Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ) j k * (ξ j : ℂ) * (ξ k : ℂ)) =
        ((∑ j : Fin (2 * n), (ξ j) ^ 2 : ℝ) : ℂ) := by
      simp only [Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
        ↓reduceIte, Complex.ofReal_sum, sq, ← Complex.ofReal_mul]
    rw [hsum, Complex.ofReal_ne_zero]
    intro hzero
    apply hξ
    ext j
    have hj_le : (ξ j) ^ 2 ≤ ∑ k : Fin (2 * n), (ξ k) ^ 2 :=
      Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
    have hsq0 : (ξ j) ^ 2 = 0 := le_antisymm (hj_le.trans_eq hzero) (sq_nonneg _)
    exact sq_eq_zero_iff.mp hsq0
  schrodinger_injective lam hlam φ hzero :=
    schrodinger_injective_follandStein hn hadm hlam φ hzero

theorem follandSteinOp_coercive {n : ℕ} (hn : 0 < n) {γ : ℝ} (hγ : |γ| < (n : ℝ)) :
    0 < 1 - |γ| / (n : ℝ) ∧
      ∀ {lam : ℝ}, lam ≠ 0 → ∀ u : (Fin n → ℕ) →₀ ℂ,
        (1 - |γ| / (n : ℝ)) * (hermiteCoeffInner (dPiOp n lam (sublaplacianOp n) u) u).re ≤
          (hermiteCoeffInner (dPiOp n lam (follandSteinOp n γ) u) u).re := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hc_pos : 0 < 1 - |γ| / (n : ℝ) := by
    rw [sub_pos, div_lt_one hn_pos]
    exact hγ
  refine ⟨hc_pos, fun {lam} _ u => ?_⟩
  rw [diag_op_hermiteCoeffInner_re (dPiOp_sublaplacian_single lam),
    diag_op_hermiteCoeffInner_re (dPiOp_follandStein_single n γ lam), Finset.mul_sum]
  refine Finset.sum_le_sum fun α _ => ?_
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  have h1 : |γ| / (n : ℝ) * ((2 * multiIndexLen α + n : ℕ) : ℝ) * |lam| ≥ |γ| * |lam| := by
    have hle : (n : ℝ) ≤ ((2 * multiIndexLen α + n : ℕ) : ℝ) := by
      exact_mod_cast Nat.le_add_left n (2 * multiIndexLen α)
    have hmul : |γ| / (n : ℝ) * (n : ℝ) * |lam| ≤
        |γ| / (n : ℝ) * ((2 * multiIndexLen α + n : ℕ) : ℝ) * |lam| := by
      gcongr
    have hsimp : |γ| / (n : ℝ) * (n : ℝ) * |lam| = |γ| * |lam| := by
      field_simp [hn_pos.ne']
    linarith
  have h2 : γ * lam ≤ |γ| * |lam| := by
    rw [← abs_mul]
    exact le_abs_self (γ * lam)
  linarith

/-- **Theorem 1.3** applied to the Folland–Stein operator
$\mathcal{L}_\gamma = \mathcal{L} + i\gamma T$ with $|\gamma| < n$ (`main.tex:339-342`): given
heat-kernel and eigenspace-semigroup data `hk` for $\mathcal{L}_\gamma$, derives admissibility
($|\gamma| \ne 2k + n$), the Rockland condition `follandSteinOp_isRocklandOp`, and coercivity
$c = 1 - |\gamma|/n$ from `hγ`, and concludes that no estimate $|f * q_t| \le C_t |q_{t'}|$ holds
when $0 < t' < 2 A (1 - |\gamma|/n) t$ for nontrivial $f \in L^2(H^n)$. -/
theorem follandStein_theorem_1_3 {n : ℕ} (hn : 0 < n) {γ : ℝ} (hγ : |γ| < (n : ℝ))
    (hk : RocklandHeatKernelData (follandSteinOp n γ)
      (follandSteinOp_commutesSublaplacian n γ)) :
    ∀ {f : HeisenbergGroup n → ℂ} {t t' C_t : ℝ},
      MemLp f 2 volume → ¬ (f =ᵐ[volume] 0) → 0 < t → 0 < t' →
        t' < 2 * hk.A * (1 - |γ| / (n : ℝ)) * t →
        ¬ (∀ p : HeisenbergGroup n, ‖heisenbergConv f (hk.q t) p‖ ≤ C_t * ‖hk.q t' p‖) := by
  have hadm : ∀ k : ℕ, |γ| ≠ ((2 * k + n : ℕ) : ℝ) := fun k => by
    have hle : (n : ℝ) ≤ ((2 * k + n : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left n (2 * k)
    exact ne_of_lt (hγ.trans_le hle)
  have hrock := follandSteinOp_isRocklandOp hn hadm
  obtain ⟨hc_pos, hcoer⟩ := follandSteinOp_coercive hn hγ
  let sys := hk.toRocklandHeatSystem hrock (1 - |γ| / (n : ℝ)) hc_pos hcoer
  intro f t t' C_t hf_l2 hfnz ht ht' htt' hbd
  exact hfnz (theorem_1_3_eq_zero hn sys ht ht' htt' hf_l2 hbd)

/-! ### 2. $U(n)$-Invariance and $T(n)$-Invariant Partial Sublaplacians (`main.tex:344-363`) -/

/-- Natural action of the unitary group $U(n)$ on the Heisenberg group $H^n$ via
$\sigma(z, s) = (\sigma \cdot z, s)$ (`main.tex:348`). -/
@[expose, nolint defsWithUnderscore]
def unitaryAction {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℂ) (p : HeisenbergGroup n) :
    HeisenbergGroup n where
  z := fun j => ∑ k : Fin n, U.1 j k * p.z k
  s := p.s

private lemma unitary_sum_mul_conj {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℂ) (z w : Fin n → ℂ) :
    (∑ j : Fin n, (∑ k : Fin n, U.1 j k * z k) *
        starRingEnd ℂ (∑ l : Fin n, U.1 j l * w l)) =
      ∑ k : Fin n, z k * starRingEnd ℂ (w k) := by
  have hU : star U.1 * U.1 = 1 := Matrix.mem_unitaryGroup_iff'.mp U.2
  have h1 : (∑ j : Fin n, (∑ k : Fin n, U.1 j k * z k) *
      starRingEnd ℂ (∑ l : Fin n, U.1 j l * w l)) =
      ∑ k : Fin n, ∑ l : Fin n, (∑ j : Fin n, starRingEnd ℂ (U.1 j l) * U.1 j k) *
        (z k * starRingEnd ℂ (w l)) := by
    simp_rw [map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [h1]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hentry (l : Fin n) :
      (∑ j : Fin n, starRingEnd ℂ (U.1 j l) * U.1 j k) = if l = k then (1 : ℂ) else 0 := by
    have hkl := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => M l k) hU
    simpa [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply] using hkl
  simp_rw [hentry, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_ite_eq']
  simp

lemma unitaryAction_heisenbergNormSq {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℂ) (z : Fin n → ℂ) :
    heisenbergNormSq (fun j => ∑ k : Fin n, U.1 j k * z k) = heisenbergNormSq z := by
  have him := congrArg Complex.re (unitary_sum_mul_conj U z z)
  simp only [Complex.re_sum, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re,
    heisenbergNormSq_def] at him ⊢
  exact him

lemma unitaryAction_heisenbergSymplectic {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℂ)
    (z w : Fin n → ℂ) :
    heisenbergSymplectic (fun j => ∑ k : Fin n, U.1 j k * z k)
        (fun j => ∑ k : Fin n, U.1 j k * w k) =
      heisenbergSymplectic z w := by
  have him := congrArg Complex.im (unitary_sum_mul_conj U z w)
  simp only [Complex.im_sum] at him ⊢
  exact him

theorem unitaryAction_mul {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℂ)
    (p q : HeisenbergGroup n) :
    unitaryAction U (p * q) = unitaryAction U p * unitaryAction U q := by
  ext j
  · dsimp only [unitaryAction, HeisenbergGroup.mul_z]
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  · dsimp only [unitaryAction, HeisenbergGroup.mul_s]
    rw [unitaryAction_heisenbergSymplectic]

theorem heatKernel_unitary_invariant {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℂ)
    (t : ℝ) (p : HeisenbergGroup n) :
    heatKernel n t (unitaryAction U p) = heatKernel n t p := by
  simp only [heatKernel_def, unitaryAction, heatKernelIntegrand_def, unitaryAction_heisenbergNormSq]

/-- The $j$-th partial sublaplacian $\mathcal{L}_j = -(X_j^2 + Y_j^2)$ (`main.tex:360`). -/
@[expose, nolint defsWithUnderscore]
def partialSublaplacianOp (n : ℕ) (j : Fin n) : LeftInvariantHomog2Op n where
  coeff := Matrix.diagonal (fun k => if k.1 = j.1 ∨ k.1 = n + j.1 then (1 : ℂ) else 0)
  centralCoeff := 0

/-- Linear combination $L = \sum_{j=1}^n c_j \mathcal{L}_j$ of partial sublaplacians
(`main.tex:361`). -/
@[expose, nolint defsWithUnderscore]
def linearCombPartialSublaplacianOp (n : ℕ) (c : Fin n → ℝ) : LeftInvariantHomog2Op n where
  coeff := Matrix.diagonal
    (fun k => if h : k.1 < n then (c ⟨k.1, h⟩ : ℂ) else (c ⟨k.1 - n, by omega⟩ : ℂ))
  centralCoeff := 0

theorem linearCombPartialSublaplacianOp_ones_eq (n : ℕ) :
    linearCombPartialSublaplacianOp n (fun _ => 1) = sublaplacianOp n := by
  have hc : (linearCombPartialSublaplacianOp n (fun _ => 1)).coeff = 1 := by
    ext j k
    by_cases hjk : j = k
    · subst hjk; simp [linearCombPartialSublaplacianOp]
    · simp [linearCombPartialSublaplacianOp, hjk]
  change (⟨(linearCombPartialSublaplacianOp n (fun _ => 1)).coeff, 0⟩ :
      LeftInvariantHomog2Op n) = ⟨1, 0⟩
  rw [hc]

private lemma sum_fin_two_mul_examples {M : Type*} [AddCommMonoid M] {n : ℕ}
    (f : Fin (2 * n) → M) :
    (∑ k : Fin (2 * n), f k) =
      (∑ j : Fin n, f ⟨j.1, by omega⟩) + ∑ j : Fin n, f ⟨n + j.1, by omega⟩ := by
  let e : Fin (n + n) ≃ Fin (2 * n) := (Fin.castOrderIso (by omega)).toEquiv
  rw [← Equiv.sum_comp e f, Fin.sum_univ_add]
  rfl

theorem dPiOp_partialSublaplacian_single {n : ℕ} (lam : ℝ) (j : Fin n) (α : Fin n → ℕ) :
    dPiOp n lam (partialSublaplacianOp n j) (Finsupp.single α 1) =
      ((((2 * α j + 1 : ℕ) : ℝ) * |lam| : ℝ) : ℂ) • Finsupp.single α 1 := by
  rw [dPiOp_apply]
  dsimp only [partialSublaplacianOp]
  simp only [mul_zero, zero_smul, add_zero, Matrix.diagonal_apply, ite_smul, one_smul,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [sum_fin_two_mul_examples]
  dsimp only
  have h1 : (∑ i : Fin n, if i.1 = j.1 ∨ i.1 = n + j.1 then
      dPiZ n lam ⟨i.1, by omega⟩ (dPiZ n lam ⟨i.1, by omega⟩ (Finsupp.single α 1)) else 0) =
      dPiX n lam j (dPiX n lam j (Finsupp.single α 1)) := by
    have hsplit : ∀ i : Fin n,
        (if i.1 = j.1 ∨ i.1 = n + j.1 then
          dPiZ n lam ⟨i.1, by omega⟩ (dPiZ n lam ⟨i.1, by omega⟩ (Finsupp.single α 1)) else 0) =
        if i = j then dPiX n lam j (dPiX n lam j (Finsupp.single α 1)) else 0 := fun i => by
      by_cases hij : i = j
      · subst hij
        simp [dPiZ_lt lam (k := ⟨i.1, by omega⟩) i.isLt]
      · have hnot : ¬ (i.1 = j.1 ∨ i.1 = n + j.1) := by
          intro h
          rcases h with h | h
          · exact hij (Fin.ext h)
          · omega
        simp [hnot, hij]
    simp_rw [hsplit]
    simp
  have h2 : (∑ i : Fin n, if n + i.1 = j.1 ∨ n + i.1 = n + j.1 then
      dPiZ n lam ⟨n + i.1, by omega⟩ (dPiZ n lam ⟨n + i.1, by omega⟩ (Finsupp.single α 1))
      else 0) = dPiY n lam j (dPiY n lam j (Finsupp.single α 1)) := by
    have hsplit : ∀ i : Fin n,
        (if n + i.1 = j.1 ∨ n + i.1 = n + j.1 then
          dPiZ n lam ⟨n + i.1, by omega⟩ (dPiZ n lam ⟨n + i.1, by omega⟩ (Finsupp.single α 1))
          else 0) =
        if i = j then dPiY n lam j (dPiY n lam j (Finsupp.single α 1)) else 0 := fun i => by
      by_cases hij : i = j
      · subst hij
        have hn : ¬ (n + i.1 < n) := by omega
        simp [dPiZ_not_lt lam (k := ⟨n + i.1, by omega⟩) hn]
      · have hlt : n + i.1 ≠ j.1 := by omega
        have hne : i.1 ≠ j.1 := fun h => hij (Fin.ext h)
        simp [hij, hlt, hne]
    simp_rw [hsplit]
    simp
  rw [h1, h2, dPiX_sq_add_dPiY_sq_single, Complex.ofReal_neg, neg_smul, neg_neg]

theorem dPiOp_linearCombPartialSublaplacian_single {n : ℕ} (c : Fin n → ℝ) (lam : ℝ)
    (α : Fin n → ℕ) :
    dPiOp n lam (linearCombPartialSublaplacianOp n c) (Finsupp.single α 1) =
      ((∑ j : Fin n, c j * ((2 * α j + 1 : ℕ) : ℝ) * |lam| : ℝ) : ℂ) •
        Finsupp.single α 1 := by
  rw [dPiOp_apply]
  dsimp only [linearCombPartialSublaplacianOp]
  simp only [mul_zero, zero_smul, add_zero, Matrix.diagonal_apply, ite_smul,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [sum_fin_two_mul_examples]
  have h1 : (∑ j : Fin n,
      (if h : j.1 < n then (c ⟨j.1, h⟩ : ℂ) else (c ⟨j.1 - n, by omega⟩ : ℂ)) •
        dPiZ n lam ⟨j.1, by omega⟩ (dPiZ n lam ⟨j.1, by omega⟩ (Finsupp.single α 1))) =
      ∑ j : Fin n, (c j : ℂ) • dPiX n lam j (dPiX n lam j (Finsupp.single α 1)) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [dite_eq_left j.isLt, dPiZ_lt lam j.isLt]
  have h2 : (∑ j : Fin n,
      (if h : n + j.1 < n then (c ⟨n + j.1, h⟩ : ℂ)
        else (c ⟨n + j.1 - n, by omega⟩ : ℂ)) •
        dPiZ n lam ⟨n + j.1, by omega⟩ (dPiZ n lam ⟨n + j.1, by omega⟩ (Finsupp.single α 1))) =
      ∑ j : Fin n, (c j : ℂ) • dPiY n lam j (dPiY n lam j (Finsupp.single α 1)) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    have hnot : ¬ (n + j.1 < n) := by omega
    have hidx : (⟨n + j.1 - n, by omega⟩ : Fin n) = j := Fin.ext (by dsimp; omega)
    rw [dite_eq_right hnot, dPiZ_not_lt lam hnot, hidx]
  rw [h1, h2, ← Finset.sum_add_distrib]
  simp_rw [← smul_add, dPiX_sq_add_dPiY_sq_single, smul_smul]
  rw [← Finset.sum_smul, ← neg_smul, Complex.ofReal_sum]
  congr 1
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  push_cast
  ring

theorem linearCombPartialSublaplacianOp_commutesSublaplacian {n : ℕ} (c : Fin n → ℝ) :
    CommutesSublaplacian (linearCombPartialSublaplacianOp n c) := fun lam _ =>
  diag_op_commutes (dPiOp_linearCombPartialSublaplacian_single c lam)
    (dPiOp_sublaplacian_single lam)

theorem linearCombPartialSublaplacianOp_isRocklandOp {n : ℕ} (hn : 0 < n) {c : Fin n → ℝ}
    (hc : ∀ j : Fin n, 0 < c j) :
    IsRocklandOp (linearCombPartialSublaplacianOp n c) where
  char_injective ξ hξ := by
    dsimp only [linearCombPartialSublaplacianOp]
    simp only [Matrix.diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      ↓reduceIte]
    rw [sum_fin_two_mul_examples]
    have h1 : (∑ j : Fin n, (if h : j.1 < n then (c ⟨j.1, h⟩ : ℂ)
        else (c ⟨j.1 - n, by omega⟩ : ℂ)) * (ξ ⟨j.1, by omega⟩ : ℂ) *
          (ξ ⟨j.1, by omega⟩ : ℂ)) =
        ∑ j : Fin n, ((c j * (ξ ⟨j.1, by omega⟩) ^ 2 : ℝ) : ℂ) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [dite_eq_left j.isLt]
      push_cast
      ring
    have h2 : (∑ j : Fin n, (if h : n + j.1 < n then (c ⟨n + j.1, h⟩ : ℂ)
        else (c ⟨n + j.1 - n, by omega⟩ : ℂ)) * (ξ ⟨n + j.1, by omega⟩ : ℂ) *
          (ξ ⟨n + j.1, by omega⟩ : ℂ)) =
        ∑ j : Fin n, ((c j * (ξ ⟨n + j.1, by omega⟩) ^ 2 : ℝ) : ℂ) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      have hnot : ¬ (n + j.1 < n) := by omega
      have hidx : (⟨n + j.1 - n, by omega⟩ : Fin n) = j := Fin.ext (by simp)
      rw [dite_eq_right hnot, hidx]
      push_cast
      ring
    rw [h1, h2, ← Complex.ofReal_sum, ← Complex.ofReal_sum, ← Complex.ofReal_add,
      Complex.ofReal_ne_zero]
    intro hzero
    have hnonneg1 : ∀ j ∈ Finset.univ, 0 ≤ c j * (ξ ⟨j.1, by omega⟩) ^ 2 :=
      fun j _ => mul_nonneg (hc j).le (sq_nonneg _)
    have hnonneg2 : ∀ j ∈ Finset.univ, 0 ≤ c j * (ξ ⟨n + j.1, by omega⟩) ^ 2 :=
      fun j _ => mul_nonneg (hc j).le (sq_nonneg _)
    have hsum1 : 0 ≤ ∑ j : Fin n, c j * (ξ ⟨j.1, by omega⟩) ^ 2 := Finset.sum_nonneg hnonneg1
    have hsum2 : 0 ≤ ∑ j : Fin n, c j * (ξ ⟨n + j.1, by omega⟩) ^ 2 := Finset.sum_nonneg hnonneg2
    have hzero1 : ∑ j : Fin n, c j * (ξ ⟨j.1, by omega⟩) ^ 2 = 0 := by linarith
    have hzero2 : ∑ j : Fin n, c j * (ξ ⟨n + j.1, by omega⟩) ^ 2 = 0 := by linarith
    apply hξ
    ext k
    by_cases hk : k.1 < n
    · let j : Fin n := ⟨k.1, hk⟩
      have hj0 := (Finset.sum_eq_zero_iff_of_nonneg hnonneg1).mp hzero1 j (Finset.mem_univ j)
      rcases mul_eq_zero.mp hj0 with hcj | hxj
      · exact absurd hcj (hc j).ne'
      · exact sq_eq_zero_iff.mp hxj
    · let j : Fin n := ⟨k.1 - n, by omega⟩
      have hj0 := (Finset.sum_eq_zero_iff_of_nonneg hnonneg2).mp hzero2 j (Finset.mem_univ j)
      have hjk : (⟨n + j.1, by omega⟩ : Fin (2 * n)) = k := Fin.ext (by dsimp [j]; omega)
      rw [hjk] at hj0
      rcases mul_eq_zero.mp hj0 with hcj | hxj
      · exact absurd hcj (hc j).ne'
      · exact sq_eq_zero_iff.mp hxj
  schrodinger_injective lam hlam φ hzero :=
    schrodinger_injective_linearCombPartial hn hc hlam φ hzero

theorem linearCombPartialSublaplacianOp_coercive {n : ℕ} (hn : 0 < n) {c : Fin n → ℝ}
    (hc : ∀ j : Fin n, 0 < c j) :
    let j0 : Fin n := ⟨0, hn⟩
    let cMin : ℝ := Finset.univ.inf' ⟨j0, Finset.mem_univ j0⟩ c
    0 < cMin ∧
      ∀ {lam : ℝ}, lam ≠ 0 → ∀ u : (Fin n → ℕ) →₀ ℂ,
        cMin * (hermiteCoeffInner (dPiOp n lam (sublaplacianOp n) u) u).re ≤
          (hermiteCoeffInner (dPiOp n lam (linearCombPartialSublaplacianOp n c) u) u).re := by
  intro j0 cMin
  have hcMin_pos : 0 < cMin :=
    (Finset.lt_inf'_iff (⟨j0, Finset.mem_univ j0⟩ : Finset.univ.Nonempty)).mpr fun j _ => hc j
  refine ⟨hcMin_pos, fun {lam} _ u => ?_⟩
  rw [diag_op_hermiteCoeffInner_re (dPiOp_sublaplacian_single lam),
    diag_op_hermiteCoeffInner_re (dPiOp_linearCombPartialSublaplacian_single c lam),
    Finset.mul_sum]
  refine Finset.sum_le_sum fun α _ => ?_
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  have hsum_eq : cMin * (((2 * multiIndexLen α + n : ℕ) : ℝ) * |lam|) =
      ∑ j : Fin n, cMin * ((2 * α j + 1 : ℕ) : ℝ) * |lam| := by
    have hnat : ((2 * multiIndexLen α + n : ℕ) : ℝ) =
        ∑ j : Fin n, ((2 * α j + 1 : ℕ) : ℝ) := by
      simp only [multiIndexLen_def, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sum]
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
        ← Finset.mul_sum]
      ring
    rw [hnat, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [hsum_eq]
  refine Finset.sum_le_sum fun j _ => ?_
  have hcle : cMin ≤ c j := Finset.inf'_le c (Finset.mem_univ j)
  have hpos : 0 ≤ ((2 * α j + 1 : ℕ) : ℝ) * |lam| := by positivity
  calc cMin * ((2 * α j + 1 : ℕ) : ℝ) * |lam|
      = cMin * (((2 * α j + 1 : ℕ) : ℝ) * |lam|) := by ring
    _ ≤ c j * (((2 * α j + 1 : ℕ) : ℝ) * |lam|) := mul_le_mul_of_nonneg_right hcle hpos
    _ = c j * ((2 * α j + 1 : ℕ) : ℝ) * |lam| := by ring

/-- **Theorem 1.3** applied to a $T(n)$-invariant linear combination of partial sublaplacians
$L = \sum_{j=1}^n c_j \mathcal{L}_j$ with $c_j > 0$ (`main.tex:359-363`): derives the Rockland
condition and coercivity constant $c_{\min} = \min_j c_j$ from `hc`, and concludes that no
estimate $|f * q_t| \le C_t |q_{t'}|$ holds when $0 < t' < 2 A c_{\min} t$ for nontrivial
$f \in L^2(H^n)$. -/
theorem linearCombPartialSublaplacianOp_theorem_1_3 {n : ℕ} (hn : 0 < n) {c : Fin n → ℝ}
    (hc : ∀ j : Fin n, 0 < c j)
    (hk : RocklandHeatKernelData (linearCombPartialSublaplacianOp n c)
      (linearCombPartialSublaplacianOp_commutesSublaplacian c)) :
    let j0 : Fin n := ⟨0, hn⟩
    let cMin : ℝ := Finset.univ.inf' ⟨j0, Finset.mem_univ j0⟩ c
    ∀ {f : HeisenbergGroup n → ℂ} {t t' C_t : ℝ},
      MemLp f 2 volume → ¬ (f =ᵐ[volume] 0) → 0 < t → 0 < t' →
        t' < 2 * hk.A * cMin * t →
        ¬ (∀ p : HeisenbergGroup n, ‖heisenbergConv f (hk.q t) p‖ ≤ C_t * ‖hk.q t' p‖) := by
  intro j0 cMin f t t' C_t hf_l2 hfnz ht ht' htt' hbd
  have hrock := linearCombPartialSublaplacianOp_isRocklandOp hn hc
  obtain ⟨hc_pos, hcoer⟩ := linearCombPartialSublaplacianOp_coercive hn hc
  let sys := hk.toRocklandHeatSystem hrock cMin hc_pos hcoer
  exact hfnz (theorem_1_3_eq_zero hn sys ht ht' htt' hf_l2 hbd)

/-! ### 3. Transferred Operators $\pi_1(L)$ and Kernel Relation (`main.tex:370-389`) -/

/-- Transferred Euclidean heat kernel associated with a Heisenberg-group kernel $p(z, s)$ via
the Schrödinger representation $\pi_1$ (`main.tex:384`):
$$K(\xi, \eta) = \int_{\mathbb{R}} \int_{\mathbb{R}^n}
  p(x + i(\eta - \xi), s) e^{is} e^{(i/2) x \cdot (\xi + \eta)}\,dx\,ds.$$ -/
@[expose, nolint defsWithUnderscore]
def transferredKernel {n : ℕ} (p : HeisenbergGroup n → ℂ) (ξ η : Fin n → ℝ) : ℂ :=
  ∫ s : ℝ, ∫ x : Fin n → ℝ,
    p ⟨fun j => (x j : ℂ) + Complex.I * ((η j - ξ j : ℝ) : ℂ), s⟩ *
      Complex.exp (Complex.I * (s : ℂ)) *
      Complex.exp ((Complex.I / 2 : ℂ) * ∑ j : Fin n, ((x j * (ξ j + η j) : ℝ) : ℂ))

private lemma heisenbergNormSq_x_sub {n : ℕ} (x y : Fin n → ℝ) :
    heisenbergNormSq (fun j => (x j : ℂ) + Complex.I * (y j : ℂ)) =
      (∑ j : Fin n, (x j) ^ 2) + ∑ j : Fin n, (y j) ^ 2 := by
  simp only [heisenbergNormSq_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.sq_norm, Complex.normSq_apply]
  have hre : ((x j : ℂ) + Complex.I * (y j : ℂ)).re = x j := by simp
  have him : ((x j : ℂ) + Complex.I * (y j : ℂ)).im = y j := by simp
  rw [hre, him, sq, sq]

private lemma integrable_rn_gaussian {n : ℕ} {a : ℝ} (ha : 0 < a) :
    Integrable (fun x : Fin n → ℝ => Real.exp (-a * ∑ j : Fin n, (x j) ^ 2)) volume ∧
      ∫ x : Fin n → ℝ, Real.exp (-a * ∑ j : Fin n, (x j) ^ 2) =
        (Real.sqrt (Real.pi / a)) ^ n := by
  have h1d : Integrable (fun t : ℝ => Real.exp (-a * t ^ 2)) volume := integrable_exp_neg_mul_sq ha
  have hpi := Integrable.fintype_prod (f := fun (_ : Fin n) (t : ℝ) => Real.exp (-a * t ^ 2))
    fun _ => h1d
  have heq : (fun x : Fin n → ℝ => Real.exp (-a * ∑ j : Fin n, (x j) ^ 2)) =
      fun x : Fin n → ℝ => ∏ j : Fin n, Real.exp (-a * (x j) ^ 2) := by
    ext x
    rw [← Real.exp_sum, ← Finset.mul_sum]
  rw [heq]
  refine ⟨hpi, ?_⟩
  rw [integral_fintype_prod_volume_eq_pow (fun t : ℝ => Real.exp (-a * t ^ 2)),
    integral_gaussian, Fintype.card_fin]

private lemma integrable_real_abs_exp {a : ℝ} (ha : 0 < a) :
    Integrable (fun s : ℝ => Real.exp (-a * |s|)) volume ∧
      ∫ s : ℝ, Real.exp (-a * |s|) = 2 / a := by
  have h1 : IntegrableOn (fun s : ℝ => Real.exp (-a * s)) (Ioi 0) volume :=
    integrableOn_exp_mul_Ioi (by linarith) 0
  have h2 : IntegrableOn (fun s : ℝ => Real.exp (a * s)) (Iic 0) volume :=
    integrableOn_exp_mul_Iic ha 0
  have hint : Integrable (fun s : ℝ => Real.exp (-a * |s|)) volume := by
    rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
    refine IntegrableOn.union ?_ ?_
    · refine h2.congr_fun (fun s hs => ?_) measurableSet_Iic
      rw [abs_of_nonpos hs]; ring_nf
    · refine h1.congr_fun (fun s hs => ?_) measurableSet_Ioi
      rw [abs_of_pos hs]
  refine ⟨hint, ?_⟩
  rw [← setIntegral_univ, ← Iic_union_Ioi (a := (0 : ℝ)),
    setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
      hint.integrableOn hint.integrableOn]
  have hIoi : ∫ s in Ioi (0 : ℝ), Real.exp (-a * |s|) = a⁻¹ := by
    have heq : EqOn (fun s : ℝ => Real.exp (-a * |s|)) (fun s : ℝ => Real.exp (-a * s)) (Ioi 0) :=
      fun s hs => by dsimp only; rw [abs_of_pos hs]
    rw [setIntegral_congr_fun measurableSet_Ioi heq, integral_exp_mul_Ioi (by linarith) 0]
    simp [neg_div_neg_eq]
  have hIic : ∫ s in Iic (0 : ℝ), Real.exp (-a * |s|) = a⁻¹ := by
    have heq : EqOn (fun s : ℝ => Real.exp (-a * |s|)) (fun s : ℝ => Real.exp (a * s)) (Iic 0) :=
      fun s hs => by dsimp only; rw [abs_of_nonpos hs]; ring_nf
    rw [setIntegral_congr_fun measurableSet_Iic heq, integral_exp_mul_Iic ha 0]
    simp
  rw [hIic, hIoi]
  ring

private lemma norm_transferred_integrand_le {n : ℕ} {p : HeisenbergGroup n → ℂ} {a C : ℝ}
    (hp : ∀ q : HeisenbergGroup n,
      ‖p q‖ ≤ C * Real.exp (-a * (heisenbergNormSq q.z + |q.s|)))
    (ξ η : Fin n → ℝ) (s : ℝ) (x : Fin n → ℝ) :
    ‖p ⟨fun j => (x j : ℂ) + Complex.I * ((η j - ξ j : ℝ) : ℂ), s⟩ *
        Complex.exp (Complex.I * (s : ℂ)) *
        Complex.exp ((Complex.I / 2 : ℂ) * ∑ j : Fin n, ((x j * (ξ j + η j) : ℝ) : ℂ))‖ ≤
      C * Real.exp (-a * |s|) * Real.exp (-a * ∑ j : Fin n, (η j - ξ j) ^ 2) *
        Real.exp (-a * ∑ j : Fin n, (x j) ^ 2) := by
  have hexp1 : ‖Complex.exp (Complex.I * (s : ℂ))‖ = 1 := by
    rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
  have hexp2 :
      ‖Complex.exp ((Complex.I / 2 : ℂ) * ∑ j : Fin n, ((x j * (ξ j + η j) : ℝ) : ℂ))‖ = 1 := by
    have hsum :
        (Complex.I / 2 : ℂ) * ∑ j : Fin n, ((x j * (ξ j + η j) : ℝ) : ℂ) =
          (((∑ j : Fin n, x j * (ξ j + η j)) / 2 : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [hsum, Complex.norm_exp_ofReal_mul_I]
  rw [norm_mul, norm_mul, hexp1, hexp2, mul_one, mul_one]
  refine (hp ⟨fun j => (x j : ℂ) + Complex.I * ((η j - ξ j : ℝ) : ℂ), s⟩).trans_eq ?_
  dsimp only
  rw [heisenbergNormSq_x_sub]
  have harg : -a * ((∑ j : Fin n, (x j) ^ 2) + (∑ j : Fin n, (η j - ξ j) ^ 2) + |s|) =
      (-a * |s|) + ((-a * ∑ j : Fin n, (η j - ξ j) ^ 2) + (-a * ∑ j : Fin n, (x j) ^ 2)) := by
    ring
  rw [harg, Real.exp_add, Real.exp_add]
  ring

private lemma nonneg_const_of_exp_decay {n : ℕ} {p : HeisenbergGroup n → ℂ} {a C : ℝ}
    (hp : ∀ q : HeisenbergGroup n,
      ‖p q‖ ≤ C * Real.exp (-a * (heisenbergNormSq q.z + |q.s|))) :
    0 ≤ C := by
  have h1 := hp 1
  simp only [HeisenbergGroup.one_z, heisenbergNormSq_zero, HeisenbergGroup.one_s, abs_zero,
    add_zero, mul_zero, Real.exp_zero, mul_one] at h1
  exact (norm_nonneg (p 1)).trans h1

/-- Preservation of Gaussian/exponential decay under the kernel transfer formula
`transferredKernel` (`main.tex:384`). -/
theorem transferredKernel_gaussian_decay {n : ℕ} {p : HeisenbergGroup n → ℂ}
    {a C : ℝ} (ha : 0 < a)
    (hp : ∀ q : HeisenbergGroup n,
      ‖p q‖ ≤ C * Real.exp (-a * (heisenbergNormSq q.z + |q.s|)))
    (ξ η : Fin n → ℝ) :
    ‖transferredKernel p ξ η‖ ≤
      C * (2 / a) * (Real.sqrt (Real.pi / a)) ^ n *
        Real.exp (-a * ∑ j : Fin n, (η j - ξ j) ^ 2) := by
  have hC : 0 ≤ C := nonneg_const_of_exp_decay hp
  have hrn := integrable_rn_gaussian (n := n) ha
  have hreal := integrable_real_abs_exp ha
  let F : ℝ → (Fin n → ℝ) → ℂ := fun s x =>
    p ⟨fun j => (x j : ℂ) + Complex.I * ((η j - ξ j : ℝ) : ℂ), s⟩ *
      Complex.exp (Complex.I * (s : ℂ)) *
      Complex.exp ((Complex.I / 2 : ℂ) * ∑ j : Fin n, ((x j * (ξ j + η j) : ℝ) : ℂ))
  have hs_bound (s : ℝ) :
      ‖∫ x : Fin n → ℝ, F s x‖ ≤
        (C * Real.exp (-a * ∑ j : Fin n, (η j - ξ j) ^ 2) * (Real.sqrt (Real.pi / a)) ^ n) *
          Real.exp (-a * |s|) := by
    refine (norm_integral_le_integral_norm _).trans ?_
    have hdom : Integrable (fun x : Fin n → ℝ =>
        (C * Real.exp (-a * |s|) * Real.exp (-a * ∑ j : Fin n, (η j - ξ j) ^ 2)) *
          Real.exp (-a * ∑ j : Fin n, (x j) ^ 2)) volume :=
      hrn.1.const_mul _
    refine (integral_mono_of_nonneg (.of_forall fun _ => norm_nonneg _) hdom
      (.of_forall (norm_transferred_integrand_le hp ξ η s))).trans_eq ?_
    rw [integral_const_mul, hrn.2]
    ring
  change ‖∫ s : ℝ, ∫ x : Fin n → ℝ, F s x‖ ≤ _
  refine (norm_integral_le_integral_norm _).trans ?_
  have hdom : Integrable (fun s : ℝ =>
      (C * Real.exp (-a * ∑ j : Fin n, (η j - ξ j) ^ 2) * (Real.sqrt (Real.pi / a)) ^ n) *
        Real.exp (-a * |s|)) volume :=
    hreal.1.const_mul _
  refine (integral_mono_of_nonneg (.of_forall fun _ => norm_nonneg _) hdom
    (.of_forall hs_bound)).trans_eq ?_
  rw [integral_const_mul, hreal.2]
  ring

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
    realProdEquivComplex n uv j = (uv.1 j : ℂ) + Complex.I * (uv.2 j : ℂ) := by
  change (Complex.measurableEquivRealProd.symm (uv.1 j, uv.2 j)) = _
  apply Complex.ext <;> simp

private lemma schrodingerApply_one_x_sub {n : ℕ} (x ξ η : Fin n → ℝ) (s : ℝ)
    (φ : (Fin n → ℝ) → ℂ) :
    schrodingerApply 1
        ⟨fun j => (x j : ℂ) + Complex.I * ((η j - ξ j : ℝ) : ℂ), s⟩ φ ξ =
      Complex.exp (Complex.I * (s : ℂ)) *
        Complex.exp ((Complex.I / 2 : ℂ) * ∑ j : Fin n, ((x j * (ξ j + η j) : ℝ) : ℂ)) *
        φ η := by
  rw [schrodingerApply_def]
  have hre : ∀ j : Fin n, ((x j : ℂ) + Complex.I * ((η j - ξ j : ℝ) : ℂ)).re = x j := by
    intro j; simp
  have him : ∀ j : Fin n, ((x j : ℂ) + Complex.I * ((η j - ξ j : ℝ) : ℂ)).im = η j - ξ j := by
    intro j; simp
  simp_rw [hre, him]
  have hη : (ξ + fun j => η j - ξ j) = η := by
    ext j; simp
  rw [hη]
  congr 1
  rw [← Complex.exp_add]
  congr 1
  have hsum : (∑ j : Fin n, x j * ξ j) + (∑ j : Fin n, x j * (η j - ξ j)) / 2 =
      (1 / 2 : ℝ) * ∑ j : Fin n, x j * (ξ j + η j) := by
    rw [Finset.mul_sum, Finset.sum_div, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [Complex.ofReal_one, mul_one, add_assoc, hsum]
  push_cast
  ring

private lemma integrable_transferred_slice {n : ℕ} {p : HeisenbergGroup n → ℂ}
    (hp_meas : Measurable p) {a C : ℝ} (ha : 0 < a)
    (hp : ∀ q : HeisenbergGroup n,
      ‖p q‖ ≤ C * Real.exp (-a * (heisenbergNormSq q.z + |q.s|)))
    (φ : L2Rn n) (ξ : Fin n → ℝ) :
    Integrable (fun p4 : (ℝ × (Fin n → ℝ)) × (Fin n → ℝ) =>
      p ⟨fun j => (p4.1.2 j : ℂ) + Complex.I * ((p4.2 j - ξ j : ℝ) : ℂ), p4.1.1⟩ *
        Complex.exp (Complex.I * (p4.1.1 : ℂ)) *
        Complex.exp ((Complex.I / 2 : ℂ) *
          ∑ j : Fin n, ((p4.1.2 j * (ξ j + p4.2 j) : ℝ) : ℂ)) * φ p4.2)
      volume := by
  have hC : 0 ≤ C := nonneg_const_of_exp_decay hp
  have hrn := integrable_rn_gaussian (n := n) ha
  have hreal := integrable_real_abs_exp ha
  let f1 : ℝ × (Fin n → ℝ) → ℝ := fun sx =>
    C * Real.exp (-a * |sx.1|) * Real.exp (-a * ∑ j : Fin n, (sx.2 j) ^ 2)
  have hf1 : Integrable f1 volume := (hreal.1.const_mul C).mul_prod hrn.1
  let f2_g : (Fin n → ℝ) → ℝ := fun η => Real.exp (-a * ∑ j : Fin n, (η j - ξ j) ^ 2)
  have hf2_g_mem : MemLp f2_g 2 volume := by
    have ha2 : 0 < 2 * a := by linarith
    have h2 := (integrable_rn_gaussian (n := n) ha2).1
    have h2_shift : Integrable (fun η : Fin n → ℝ =>
        Real.exp (-(2 * a) * ∑ j : Fin n, (η j - ξ j) ^ 2)) volume :=
      (measurePreserving_sub_right (volume : Measure (Fin n → ℝ)) ξ).integrable_comp_emb
        (MeasurableEquiv.subRight ξ).measurableEmbedding |>.mpr h2
    refine (memLp_two_iff_integrable_sq_norm ?_).mpr ?_
    · exact Continuous.aestronglyMeasurable (by fun_prop)
    · refine h2_shift.congr (.of_forall fun η => ?_)
      dsimp only [f2_g]
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_nat_mul]
      congr 1; ring
  have hφ_norm : MemLp (fun η : Fin n → ℝ => ‖φ η‖) 2 volume := (Lp.memLp φ).norm
  have hf2 : Integrable (fun η : Fin n → ℝ => f2_g η * ‖φ η‖) volume :=
    hf2_g_mem.integrable_mul hφ_norm
  have hdom : Integrable (fun p4 : (ℝ × (Fin n → ℝ)) × (Fin n → ℝ) =>
      f1 p4.1 * (f2_g p4.2 * ‖φ p4.2‖)) volume := hf1.mul_prod hf2
  refine hdom.mono' ?_ (.of_forall fun p4 => ?_)
  · have hm_p : Measurable (fun p4 : (ℝ × (Fin n → ℝ)) × (Fin n → ℝ) =>
        p ⟨fun j => (p4.1.2 j : ℂ) + Complex.I * ((p4.2 j - ξ j : ℝ) : ℂ), p4.1.1⟩) := by
      refine hp_meas.comp ?_
      have hz : Measurable (fun p4 : (ℝ × (Fin n → ℝ)) × (Fin n → ℝ) =>
          fun j : Fin n => (p4.1.2 j : ℂ) + Complex.I * ((p4.2 j - ξ j : ℝ) : ℂ)) := by
        refine measurable_pi_iff.mpr fun j => ?_
        have h1 : Measurable (fun p4 : (ℝ × (Fin n → ℝ)) × (Fin n → ℝ) => (p4.1.2 j : ℂ)) :=
          Complex.continuous_ofReal.measurable.comp
            ((measurable_pi_apply j).comp (measurable_snd.comp measurable_fst))
        have h2 : Measurable (fun p4 : (ℝ × (Fin n → ℝ)) × (Fin n → ℝ) =>
            Complex.I * ((p4.2 j - ξ j : ℝ) : ℂ)) :=
          measurable_const.mul (Complex.continuous_ofReal.measurable.comp
            (((measurable_pi_apply j).comp measurable_snd).sub measurable_const))
        exact h1.add h2
      have hprod : Measurable (fun p4 : (ℝ × (Fin n → ℝ)) × (Fin n → ℝ) =>
          (HeisenbergGroup.measurableEquivProd n).symm
            (fun j : Fin n => (p4.1.2 j : ℂ) + Complex.I * ((p4.2 j - ξ j : ℝ) : ℂ), p4.1.1)) :=
        (HeisenbergGroup.measurableEquivProd n).symm.measurable.comp
          (hz.prodMk (measurable_fst.comp measurable_fst))
      simpa only [HeisenbergGroup.measurableEquivProd_symm_apply] using hprod
    have hm_exp : Measurable (fun p4 : (ℝ × (Fin n → ℝ)) × (Fin n → ℝ) =>
        Complex.exp (Complex.I * (p4.1.1 : ℂ)) *
          Complex.exp ((Complex.I / 2 : ℂ) *
            ∑ j : Fin n, ((p4.1.2 j * (ξ j + p4.2 j) : ℝ) : ℂ))) := by fun_prop
    have hm_φ : AEStronglyMeasurable (fun p4 : (ℝ × (Fin n → ℝ)) × (Fin n → ℝ) => φ p4.2) volume :=
      (Lp.aestronglyMeasurable φ).comp_snd
    exact ((hm_p.aestronglyMeasurable.mul hm_exp.aestronglyMeasurable).mul hm_φ).congr
      (.of_forall fun _ => by simp only [Pi.mul_apply, mul_assoc])
  · rw [norm_mul]
    refine (mul_le_mul_of_nonneg_right
      (norm_transferred_integrand_le hp ξ p4.2 p4.1.1 p4.1.2) (norm_nonneg _)).trans_eq ?_
    dsimp only [f1, f2_g]
    ring

private lemma inner_kernel_slice_eq {n : ℕ} {p : HeisenbergGroup n → ℂ}
    (hp_meas : Measurable p) {a C : ℝ} (ha : 0 < a)
    (hp : ∀ q : HeisenbergGroup n,
      ‖p q‖ ≤ C * Real.exp (-a * (heisenbergNormSq q.z + |q.s|)))
    (φ : L2Rn n) (ξ : Fin n → ℝ) :
    ∫ q : HeisenbergGroup n, p q * schrodingerApply 1 q (fun y => φ y) ξ =
      ∫ η : Fin n → ℝ, transferredKernel p ξ η * φ η := by
  have hint3 : Integrable (fun p4 : (ℝ × (Fin n → ℝ)) × (Fin n → ℝ) =>
      p ⟨fun j => (p4.1.2 j : ℂ) + Complex.I * ((p4.2 j - ξ j : ℝ) : ℂ), p4.1.1⟩ *
        Complex.exp (Complex.I * (p4.1.1 : ℂ)) *
        Complex.exp ((Complex.I / 2 : ℂ) *
          ∑ j : Fin n, ((p4.1.2 j * (ξ j + p4.2 j) : ℝ) : ℂ)) * φ p4.2)
      (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact integrable_transferred_slice hp_meas ha hp φ ξ
  have h1 : (∫ q : HeisenbergGroup n, p q * schrodingerApply 1 q (fun y => φ y) ξ) =
      ∫ zs : (Fin n → ℂ) × ℝ,
        p ⟨zs.1, zs.2⟩ * schrodingerApply 1 ⟨zs.1, zs.2⟩ (fun y => φ y) ξ := by
    have hmp := (HeisenbergGroup.measurePreserving_equivProd_symm n).integral_comp
      (HeisenbergGroup.measurableEquivProd n).symm.measurableEmbedding
      (fun q : HeisenbergGroup n => p q * schrodingerApply 1 q (fun y => φ y) ξ)
    simpa only [HeisenbergGroup.measurableEquivProd_symm_apply] using hmp.symm
  have h2 : (∫ zs : (Fin n → ℂ) × ℝ,
      p ⟨zs.1, zs.2⟩ * schrodingerApply 1 ⟨zs.1, zs.2⟩ (fun y => φ y) ξ) =
      ∫ uvs : ((Fin n → ℝ) × (Fin n → ℝ)) × ℝ,
        p ⟨realProdEquivComplex n uvs.1, uvs.2⟩ *
          schrodingerApply 1 ⟨realProdEquivComplex n uvs.1, uvs.2⟩ (fun y => φ y) ξ := by
    let mp := (measurePreserving_realProdEquivComplex n).prod
      (MeasurePreserving.id (volume : Measure ℝ))
    let emb := ((realProdEquivComplex n).prodCongr (MeasurableEquiv.refl ℝ)).measurableEmbedding
    have hmp := mp.integral_comp emb
      (fun zs : (Fin n → ℂ) × ℝ =>
        p ⟨zs.1, zs.2⟩ * schrodingerApply 1 ⟨zs.1, zs.2⟩ (fun y => φ y) ξ)
    exact hmp.symm
  have h3 : (∫ uvs : ((Fin n → ℝ) × (Fin n → ℝ)) × ℝ,
      p ⟨realProdEquivComplex n uvs.1, uvs.2⟩ *
        schrodingerApply 1 ⟨realProdEquivComplex n uvs.1, uvs.2⟩ (fun y => φ y) ξ) =
      ∫ xηs : ((Fin n → ℝ) × (Fin n → ℝ)) × ℝ,
        p ⟨fun j => (xηs.1.1 j : ℂ) + Complex.I * ((xηs.1.2 j - ξ j : ℝ) : ℂ), xηs.2⟩ *
          Complex.exp (Complex.I * (xηs.2 : ℂ)) *
          Complex.exp ((Complex.I / 2 : ℂ) *
            ∑ j : Fin n, ((xηs.1.1 j * (ξ j + xηs.1.2 j) : ℝ) : ℂ)) * φ xηs.1.2 := by
    let mp := ((MeasurePreserving.id (volume : Measure (Fin n → ℝ))).prod
      (measurePreserving_sub_right (volume : Measure (Fin n → ℝ)) ξ)).prod
      (MeasurePreserving.id (volume : Measure ℝ))
    let emb := (((MeasurableEquiv.refl (Fin n → ℝ)).prodCongr
      (MeasurableEquiv.subRight ξ)).prodCongr (MeasurableEquiv.refl ℝ)).measurableEmbedding
    have hmp := mp.integral_comp emb (fun uvs : ((Fin n → ℝ) × (Fin n → ℝ)) × ℝ =>
      p ⟨realProdEquivComplex n uvs.1, uvs.2⟩ *
        schrodingerApply 1 ⟨realProdEquivComplex n uvs.1, uvs.2⟩ (fun y => φ y) ξ)
    simp only [← Measure.volume_eq_prod] at hmp
    rw [← hmp]
    refine integral_congr_ae (.of_forall fun xηs => ?_)
    have hz : realProdEquivComplex n (xηs.1.1, xηs.1.2 - ξ) =
        fun j => (xηs.1.1 j : ℂ) + Complex.I * ((xηs.1.2 j - ξ j : ℝ) : ℂ) := by
      ext j; rw [realProdEquivComplex_apply]; simp
    change p ⟨realProdEquivComplex n (xηs.1.1, xηs.1.2 - ξ), xηs.2⟩ *
        schrodingerApply 1 ⟨realProdEquivComplex n (xηs.1.1, xηs.1.2 - ξ), xηs.2⟩
          (fun y => φ y) ξ = _
    rw [hz, schrodingerApply_one_x_sub]
    ring
  rw [h1, h2, h3]
  let e : ((Fin n → ℝ) × (Fin n → ℝ)) × ℝ ≃ᵐ (ℝ × (Fin n → ℝ)) × (Fin n → ℝ) :=
    { toFun := fun xηs => ((xηs.2, xηs.1.1), xηs.1.2)
      invFun := fun sxη => ((sxη.1.2, sxη.2), sxη.1.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      measurable_toFun :=
        (measurable_snd.prodMk (measurable_fst.comp measurable_fst)).prodMk
          (measurable_snd.comp measurable_fst)
      measurable_invFun :=
        ((measurable_snd.comp measurable_fst).prodMk measurable_snd).prodMk
          (measurable_fst.comp measurable_fst) }
  have he_mp : MeasurePreserving e volume volume := by
    refine ⟨e.measurable, ?_⟩
    ext S hS
    rw [Measure.map_apply e.measurable hS, ← lintegral_indicator_one (hS.preimage e.measurable),
      ← lintegral_indicator_one hS]
    change (∫⁻ xηs, (e ⁻¹' S).indicator (fun _ => (1 : ℝ≥0∞)) xηs
        ∂((volume.prod volume).prod volume)) =
      ∫⁻ sxη, S.indicator (fun _ => (1 : ℝ≥0∞)) sxη ∂((volume.prod volume).prod volume)
    have hm_pre : AEMeasurable ((e ⁻¹' S).indicator (fun _ => (1 : ℝ≥0∞)))
        ((volume.prod volume).prod volume) :=
      ((measurable_const : Measurable (fun _ : ((Fin n → ℝ) × (Fin n → ℝ)) × ℝ =>
        (1 : ℝ≥0∞))).indicator (hS.preimage e.measurable)).aemeasurable
    have hm_S : AEMeasurable (S.indicator (fun _ => (1 : ℝ≥0∞)))
        ((volume.prod volume).prod volume) :=
      ((measurable_const : Measurable (fun _ : (ℝ × (Fin n → ℝ)) × (Fin n → ℝ) =>
        (1 : ℝ≥0∞))).indicator hS).aemeasurable
    rw [lintegral_prod _ hm_pre, lintegral_prod _ hm_S,
      lintegral_prod _ hm_pre.lintegral_prod_right',
      lintegral_prod_symm _ hm_S.lintegral_prod_right']
    refine lintegral_congr fun x => ?_
    have hm : AEMeasurable (Function.uncurry fun η : Fin n → ℝ => fun s : ℝ =>
        S.indicator (fun _ => (1 : ℝ≥0∞)) ((s, x), η)) (volume.prod volume) :=
      (((measurable_const : Measurable (fun _ : (ℝ × (Fin n → ℝ)) × (Fin n → ℝ) =>
        (1 : ℝ≥0∞))).indicator hS).comp
          ((measurable_snd.prodMk measurable_const).prodMk measurable_fst)).aemeasurable
    rw [← lintegral_lintegral_swap hm]
    refine lintegral_congr fun η => lintegral_congr fun s => ?_
    have hmem : ((x, η), s) ∈ e ⁻¹' S ↔ ((s, x), η) ∈ S := Set.mem_preimage
    let _ := Classical.propDecidable
    simp only [Set.indicator_apply, hmem]
  have hswap := he_mp.integral_comp e.measurableEmbedding
    (fun p4 : (ℝ × (Fin n → ℝ)) × (Fin n → ℝ) =>
      p ⟨fun j => (p4.1.2 j : ℂ) + Complex.I * ((p4.2 j - ξ j : ℝ) : ℂ), p4.1.1⟩ *
        Complex.exp (Complex.I * (p4.1.1 : ℂ)) *
        Complex.exp ((Complex.I / 2 : ℂ) *
          ∑ j : Fin n, ((p4.1.2 j * (ξ j + p4.2 j) : ℝ) : ℂ)) * φ p4.2)
  change (∫ x : ((Fin n → ℝ) × (Fin n → ℝ)) × ℝ, _ ) = _ at hswap
  have hswap' :
      (∫ xηs : ((Fin n → ℝ) × (Fin n → ℝ)) × ℝ,
        p ⟨fun j => (xηs.1.1 j : ℂ) + Complex.I * ((xηs.1.2 j - ξ j : ℝ) : ℂ), xηs.2⟩ *
          Complex.exp (Complex.I * (xηs.2 : ℂ)) *
          Complex.exp ((Complex.I / 2 : ℂ) *
            ∑ j : Fin n, ((xηs.1.1 j * (ξ j + xηs.1.2 j) : ℝ) : ℂ)) * φ xηs.1.2) =
      ∫ p4 : (ℝ × (Fin n → ℝ)) × (Fin n → ℝ),
        p ⟨fun j => (p4.1.2 j : ℂ) + Complex.I * ((p4.2 j - ξ j : ℝ) : ℂ), p4.1.1⟩ *
          Complex.exp (Complex.I * (p4.1.1 : ℂ)) *
          Complex.exp ((Complex.I / 2 : ℂ) *
            ∑ j : Fin n, ((p4.1.2 j * (ξ j + p4.2 j) : ℝ) : ℂ)) * φ p4.2 :=
    hswap
  rw [hswap']
  change (∫ p4 : (ℝ × (Fin n → ℝ)) × (Fin n → ℝ),
      p ⟨fun j => (p4.1.2 j : ℂ) + Complex.I * ((p4.2 j - ξ j : ℝ) : ℂ), p4.1.1⟩ *
        Complex.exp (Complex.I * (p4.1.1 : ℂ)) *
        Complex.exp ((Complex.I / 2 : ℂ) *
          ∑ j : Fin n, ((p4.1.2 j * (ξ j + p4.2 j) : ℝ) : ℂ)) * φ p4.2
      ∂(volume.prod volume)) = _
  rw [integral_prod_symm _ hint3]
  refine integral_congr_ae (.of_forall fun η => ?_)
  dsimp only
  have hint_sx : Integrable (fun sx : ℝ × (Fin n → ℝ) =>
      p ⟨fun j => (sx.2 j : ℂ) + Complex.I * ((η j - ξ j : ℝ) : ℂ), sx.1⟩ *
        Complex.exp (Complex.I * (sx.1 : ℂ)) *
        Complex.exp ((Complex.I / 2 : ℂ) *
          ∑ j : Fin n, ((sx.2 j * (ξ j + η j) : ℝ) : ℂ))) volume := by
    have hC : 0 ≤ C := nonneg_const_of_exp_decay hp
    have hrn := integrable_rn_gaussian (n := n) ha
    have hreal := integrable_real_abs_exp ha
    have hdom : Integrable (fun sx : ℝ × (Fin n → ℝ) =>
        (C * Real.exp (-a * |sx.1|)) *
          (Real.exp (-a * ∑ j : Fin n, (η j - ξ j) ^ 2) *
            Real.exp (-a * ∑ j : Fin n, (sx.2 j) ^ 2))) volume :=
      (hreal.1.const_mul C).mul_prod (hrn.1.const_mul _)
    refine hdom.mono' ?_ (.of_forall fun sx => ?_)
    · have hm_p : Measurable (fun sx : ℝ × (Fin n → ℝ) =>
          p ⟨fun j => (sx.2 j : ℂ) + Complex.I * ((η j - ξ j : ℝ) : ℂ), sx.1⟩) := by
        refine hp_meas.comp ?_
        have hz : Measurable (fun sx : ℝ × (Fin n → ℝ) =>
            fun j : Fin n => (sx.2 j : ℂ) + Complex.I * ((η j - ξ j : ℝ) : ℂ)) :=
          measurable_pi_iff.mpr fun j =>
            (Complex.continuous_ofReal.measurable.comp
              ((measurable_pi_apply j).comp measurable_snd)).add measurable_const
        have hprod : Measurable (fun sx : ℝ × (Fin n → ℝ) =>
            (HeisenbergGroup.measurableEquivProd n).symm
              (fun j : Fin n => (sx.2 j : ℂ) + Complex.I * ((η j - ξ j : ℝ) : ℂ), sx.1)) :=
          (HeisenbergGroup.measurableEquivProd n).symm.measurable.comp (hz.prodMk measurable_fst)
        simpa only [HeisenbergGroup.measurableEquivProd_symm_apply] using hprod
      have hm_exp : Measurable (fun sx : ℝ × (Fin n → ℝ) =>
          Complex.exp (Complex.I * (sx.1 : ℂ)) *
            Complex.exp ((Complex.I / 2 : ℂ) *
              ∑ j : Fin n, ((sx.2 j * (ξ j + η j) : ℝ) : ℂ))) := by fun_prop
      exact (hm_p.aestronglyMeasurable.mul hm_exp.aestronglyMeasurable).congr
        (.of_forall fun _ => by simp only [Pi.mul_apply, mul_assoc])
    · refine (norm_transferred_integrand_le hp ξ η sx.1 sx.2).trans_eq (by ring)
  have hint_mul : Integrable (fun sx : ℝ × (Fin n → ℝ) =>
      p ⟨fun j => (sx.2 j : ℂ) + Complex.I * ((η j - ξ j : ℝ) : ℂ), sx.1⟩ *
        Complex.exp (Complex.I * (sx.1 : ℂ)) *
        Complex.exp ((Complex.I / 2 : ℂ) *
          ∑ j : Fin n, ((sx.2 j * (ξ j + η j) : ℝ) : ℂ)) * φ η) volume :=
    hint_sx.mul_const _
  rw [Measure.volume_eq_prod] at hint_mul
  change (∫ sx : ℝ × (Fin n → ℝ), _ ∂(volume.prod volume)) = _
  rw [integral_prod _ hint_mul]
  dsimp only [transferredKernel]
  have heq : (∫ s : ℝ, ∫ x : Fin n → ℝ,
      p ⟨fun j => (x j : ℂ) + Complex.I * ((η j - ξ j : ℝ) : ℂ), s⟩ *
        Complex.exp (Complex.I * (s : ℂ)) *
        Complex.exp ((Complex.I / 2 : ℂ) * ∑ j : Fin n, ((x j * (ξ j + η j) : ℝ) : ℂ)) * φ η) =
      ∫ s : ℝ, (∫ x : Fin n → ℝ,
        p ⟨fun j => (x j : ℂ) + Complex.I * ((η j - ξ j : ℝ) : ℂ), s⟩ *
          Complex.exp (Complex.I * (s : ℂ)) *
          Complex.exp ((Complex.I / 2 : ℂ) * ∑ j : Fin n, ((x j * (ξ j + η j) : ℝ) : ℂ))) * φ η :=
    integral_congr_ae (.of_forall fun s => integral_mul_const _ _)
  rw [heq, integral_mul_const]

private lemma memLp_transferredKernel_mul {n : ℕ} {p : HeisenbergGroup n → ℂ}
    (hp_meas : Measurable p) {a C : ℝ} (ha : 0 < a)
    (hp : ∀ q : HeisenbergGroup n,
      ‖p q‖ ≤ C * Real.exp (-a * (heisenbergNormSq q.z + |q.s|)))
    (φ : L2Rn n) :
    MemLp (fun ξ : Fin n → ℝ => ∫ η : Fin n → ℝ, transferredKernel p ξ η * φ η) 2 volume := by
  let M : ℝ := C * (2 / a) * (Real.sqrt (Real.pi / a)) ^ n
  have hC : 0 ≤ C := nonneg_const_of_exp_decay hp
  have hM : 0 ≤ M := by positivity
  let g : (Fin n → ℝ) → ℝ := fun y => M * Real.exp (-a * ∑ j : Fin n, (y j) ^ 2)
  have hg_int : Integrable g volume := (integrable_rn_gaussian (n := n) ha).1.const_mul M
  have hg_lt : ∫⁻ y : Fin n → ℝ, ‖g y‖ₑ < ⊤ := hg_int.hasFiniteIntegral
  let G : (Fin n → ℝ) → ℂ := fun ξ => ∫ η : Fin n → ℝ, transferredKernel p ξ η * φ η
  have hmp_shift : MeasurePreserving
      (fun ξq : (Fin n → ℝ) × HeisenbergGroup n => (ξq.1 + (fun j => (ξq.2.z j).im), ξq.2))
      (volume.prod volume) (volume.prod volume) := by
    let f : (Fin n → ℝ) × HeisenbergGroup n → (Fin n → ℝ) × HeisenbergGroup n :=
      fun ξq => (ξq.1 + (fun j => (ξq.2.z j).im), ξq.2)
    have him : Measurable (fun q : HeisenbergGroup n => fun j : Fin n => (q.z j).im) :=
      measurable_pi_iff.mpr fun j => Complex.continuous_im.measurable.comp
        ((measurable_pi_apply j).comp (HeisenbergGroup.measurable_z n))
    have hm : Measurable f := (measurable_fst.add (him.comp measurable_snd)).prodMk measurable_snd
    refine ⟨hm, ?_⟩
    ext S hS
    rw [Measure.map_apply hm hS, ← lintegral_indicator_one (hS.preimage hm),
      ← lintegral_indicator_one hS]
    change (∫⁻ ξq, (f ⁻¹' S).indicator (fun _ => (1 : ℝ≥0∞)) ξq ∂(volume.prod volume)) =
      ∫⁻ xy, S.indicator (fun _ => (1 : ℝ≥0∞)) xy ∂(volume.prod volume)
    have := (HeisenbergGroup.measurePreserving_equivProd n).sigmaFinite
    have hm_pre : AEMeasurable ((f ⁻¹' S).indicator (fun _ => (1 : ℝ≥0∞))) (volume.prod volume) :=
      ((measurable_const : Measurable (fun _ : (Fin n → ℝ) × HeisenbergGroup n =>
        (1 : ℝ≥0∞))).indicator (hS.preimage hm)).aemeasurable
    have hm_S : AEMeasurable (S.indicator (fun _ => (1 : ℝ≥0∞))) (volume.prod volume) :=
      ((measurable_const : Measurable (fun _ : (Fin n → ℝ) × HeisenbergGroup n =>
        (1 : ℝ≥0∞))).indicator hS).aemeasurable
    rw [lintegral_prod_symm _ hm_pre, lintegral_prod_symm _ hm_S]
    refine lintegral_congr fun q => ?_
    have hadd := lintegral_add_right_eq_self (μ := (volume : Measure (Fin n → ℝ)))
      (fun x => S.indicator (fun _ => (1 : ℝ≥0∞)) (x, q)) (fun j => (q.z j).im)
    rw [← hadd]
    refine lintegral_congr fun ξ => ?_
    have hmem : (ξ, q) ∈ f ⁻¹' S ↔ (ξ + (fun j => (q.z j).im), q) ∈ S := Set.mem_preimage
    let _ := Classical.propDecidable
    simp only [Set.indicator_apply, hmem]
  have hG_meas : AEStronglyMeasurable G volume := by
    have hG_eq : G = fun ξ : Fin n → ℝ =>
        ∫ q : HeisenbergGroup n, p q * schrodingerApply 1 q (fun y => φ y) ξ := by
      ext1 ξ
      exact (inner_kernel_slice_eq hp_meas ha hp φ ξ).symm
    rw [hG_eq]
    have hm_φ : AEStronglyMeasurable
        (fun ξq : (Fin n → ℝ) × HeisenbergGroup n =>
          φ (ξq.1 + fun j => (ξq.2.z j).im)) (volume.prod volume) :=
      (Lp.aestronglyMeasurable φ).comp_fst.comp_measurePreserving hmp_shift
    have hm_phase : Measurable
        (fun ξq : (Fin n → ℝ) × HeisenbergGroup n =>
          p ξq.2 * Complex.exp (Complex.I * ((1 : ℝ) : ℂ) *
            ((ξq.2.s + (∑ j : Fin n, (ξq.2.z j).re * ξq.1 j) +
              (∑ j : Fin n, (ξq.2.z j).re * (ξq.2.z j).im) / 2 : ℝ) : ℂ))) := by
      have hm_p : Measurable (fun ξq : (Fin n → ℝ) × HeisenbergGroup n => p ξq.2) :=
        hp_meas.comp measurable_snd
      have hm_z : Measurable (fun ξq : (Fin n → ℝ) × HeisenbergGroup n => ξq.2.z) :=
        (HeisenbergGroup.measurable_z n).comp measurable_snd
      have hm_s : Measurable (fun ξq : (Fin n → ℝ) × HeisenbergGroup n => ξq.2.s) :=
        (HeisenbergGroup.measurable_s n).comp measurable_snd
      have hm_re : ∀ j : Fin n,
          Measurable (fun ξq : (Fin n → ℝ) × HeisenbergGroup n => (ξq.2.z j).re) := fun j =>
        Complex.continuous_re.measurable.comp ((measurable_pi_apply j).comp hm_z)
      have hm_im : ∀ j : Fin n,
          Measurable (fun ξq : (Fin n → ℝ) × HeisenbergGroup n => (ξq.2.z j).im) := fun j =>
        Complex.continuous_im.measurable.comp ((measurable_pi_apply j).comp hm_z)
      have hm_arg : Measurable (fun ξq : (Fin n → ℝ) × HeisenbergGroup n =>
          ξq.2.s + (∑ j : Fin n, (ξq.2.z j).re * ξq.1 j) +
            (∑ j : Fin n, (ξq.2.z j).re * (ξq.2.z j).im) / 2) := by
        refine (hm_s.add (Finset.measurable_sum Finset.univ fun j _ =>
          (hm_re j).mul ((measurable_pi_apply j).comp measurable_fst))).add ?_
        exact (Finset.measurable_sum Finset.univ fun j _ =>
          (hm_re j).mul (hm_im j)).div_const 2
      exact hm_p.mul (Complex.continuous_exp.measurable.comp
        (measurable_const.mul (Complex.continuous_ofReal.measurable.comp hm_arg)))
    have := (HeisenbergGroup.measurePreserving_equivProd n).sigmaFinite
    have hm_prod : AEStronglyMeasurable
        (fun ξq : (Fin n → ℝ) × HeisenbergGroup n =>
          p ξq.2 * schrodingerApply 1 ξq.2 (fun y => φ y) ξq.1) (volume.prod volume) := by
      refine (hm_phase.aestronglyMeasurable.mul hm_φ).congr (.of_forall fun ξq => ?_)
      simp only [schrodingerApply_def, Pi.mul_apply]
      rw [mul_assoc]
    exact hm_prod.integral_prod_right'
  have hcs_pt (ξ : Fin n → ℝ) :
      (∫⁻ η : Fin n → ℝ, ‖transferredKernel p ξ η * φ η‖ₑ) ^ 2 ≤
        (∫⁻ η : Fin n → ℝ, ‖g (η - ξ)‖ₑ * ‖φ η‖ₑ ^ 2) *
          ∫⁻ η : Fin n → ℝ, ‖g (η - ξ)‖ₑ := by
    have hle : ∫⁻ η : Fin n → ℝ, ‖transferredKernel p ξ η * φ η‖ₑ ≤
        ∫⁻ η : Fin n → ℝ,
          (‖g (η - ξ)‖ₑ ^ (1 / 2 : ℝ) * ‖φ η‖ₑ) * ‖g (η - ξ)‖ₑ ^ (1 / 2 : ℝ) := by
      refine lintegral_mono fun η => ?_
      rw [eNorm_mul]
      have hg_bd : ‖transferredKernel p ξ η‖ ≤ g (η - ξ) := by
        have hd := transferredKernel_gaussian_decay ha hp ξ η
        refine hd.trans_eq ?_
        dsimp only [g, M]
        simp only [Pi.sub_apply]
      have h_en : ‖transferredKernel p ξ η‖ₑ ≤ ‖g (η - ξ)‖ₑ := by
        rw [← ofReal_norm (transferredKernel p ξ η), Real.eNorm_eq_ofReal_abs,
          abs_of_nonneg (by dsimp only [g]; positivity)]
        exact ENNReal.ofReal_le_ofReal hg_bd
      calc ‖transferredKernel p ξ η‖ₑ * ‖φ η‖ₑ
          ≤ ‖g (η - ξ)‖ₑ * ‖φ η‖ₑ := mul_le_mul' h_en le_rfl
        _ = (‖g (η - ξ)‖ₑ ^ (1 / 2 : ℝ) * ‖φ η‖ₑ) * ‖g (η - ξ)‖ₑ ^ (1 / 2 : ℝ) := by
            rw [mul_assoc, mul_comm ‖φ η‖ₑ _, ← mul_assoc,
              ← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]
            norm_num
    have hconj : (2 : ℝ).HolderConjugate 2 := by constructor <;> norm_num
    have hm1 : AEMeasurable (fun η : Fin n → ℝ => ‖g (η - ξ)‖ₑ ^ (1 / 2 : ℝ) * ‖φ η‖ₑ) volume := by
      have hm_g : Continuous (fun η : Fin n → ℝ => g (η - ξ)) := by
        dsimp only [g]; fun_prop
      exact (hm_g.aemeasurable.eNorm.pow_const _).mul (Lp.aestronglyMeasurable φ).aemeasurable.eNorm
    have hm2 : AEMeasurable (fun η : Fin n → ℝ => ‖g (η - ξ)‖ₑ ^ (1 / 2 : ℝ)) volume := by
      have hm_g : Continuous (fun η : Fin n → ℝ => g (η - ξ)) := by
        dsimp only [g]; fun_prop
      exact hm_g.aemeasurable.eNorm.pow_const _
    have hholder := ENNReal.lintegral_mul_le_Lp_mul_Lq volume hconj hm1 hm2
    have hsq1 : (fun η => (‖g (η - ξ)‖ₑ ^ (1 / 2 : ℝ) * ‖φ η‖ₑ) ^ (2 : ℝ)) =
        fun η => ‖g (η - ξ)‖ₑ * ‖φ η‖ₑ ^ 2 := by
      ext η
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul]
      norm_num
    have hsq2 : (fun η => (‖g (η - ξ)‖ₑ ^ (1 / 2 : ℝ)) ^ (2 : ℝ)) = fun η => ‖g (η - ξ)‖ₑ := by
      ext η; rw [← ENNReal.rpow_mul]; norm_num
    rw [hsq1, hsq2] at hholder
    have hpow := ENNReal.rpow_le_rpow (hle.trans hholder) (by norm_num : (0 : ℝ) ≤ 2)
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
      at hpow
    norm_num at hpow
    simpa only [eNorm_mul] using hpow
  have hg_shift_int (ξ : Fin n → ℝ) :
      ∫⁻ η : Fin n → ℝ, ‖g (η - ξ)‖ₑ = ∫⁻ y : Fin n → ℝ, ‖g y‖ₑ :=
    (measurePreserving_sub_right (volume : Measure (Fin n → ℝ)) ξ).lintegral_comp_emb
      (MeasurableEquiv.subRight ξ).measurableEmbedding (fun y : Fin n → ℝ => ‖g y‖ₑ)
  have hφ_lt : ∫⁻ η : Fin n → ℝ, ‖φ η‖ₑ ^ 2 < ⊤ := by
    have hsq := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable φ)).mp (Lp.memLp φ)
    have heq : (fun η : Fin n → ℝ => ‖φ η‖ₑ ^ 2) = fun η => ‖‖φ η‖ ^ 2‖ₑ := by
      ext η
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (sq_nonneg _), ENNReal.ofReal_pow (norm_nonneg _),
        ofReal_norm]
    rw [heq]
    exact hsq.hasFiniteIntegral
  have htonelli :
      ∫⁻ ξ : Fin n → ℝ, ∫⁻ η : Fin n → ℝ, ‖g (η - ξ)‖ₑ * ‖φ η‖ₑ ^ 2 =
        (∫⁻ y : Fin n → ℝ, ‖g y‖ₑ) * ∫⁻ η : Fin n → ℝ, ‖φ η‖ₑ ^ 2 := by
    have hm_prod : AEMeasurable
        (fun ξη : (Fin n → ℝ) × (Fin n → ℝ) => ‖g (ξη.2 - ξη.1)‖ₑ * ‖φ ξη.2‖ₑ ^ 2)
        (volume.prod volume) := by
      have hm_g : Continuous (fun ξη : (Fin n → ℝ) × (Fin n → ℝ) => g (ξη.2 - ξη.1)) := by
        dsimp only [g]; fun_prop
      exact (hm_g.aemeasurable.eNorm).mul
        ((Lp.aestronglyMeasurable φ).comp_snd.aemeasurable.eNorm.pow_const 2 |>.congr
          (.of_forall fun _ => by simp))
    rw [← lintegral_prod _ hm_prod, lintegral_prod_symm _ hm_prod]
    have hinner : ∀ η : Fin n → ℝ,
        ∫⁻ ξ : Fin n → ℝ, ‖g (η - ξ)‖ₑ * ‖φ η‖ₑ ^ 2 =
          (∫⁻ y : Fin n → ℝ, ‖g y‖ₑ) * ‖φ η‖ₑ ^ 2 := by
      intro η
      rw [lintegral_mul_const' _ _ (ENNReal.pow_lt_top (eNorm_lt_top : ‖φ η‖ₑ < ⊤)).ne]
      congr 1
      have hneg := (Measure.measurePreserving_neg (volume : Measure (Fin n → ℝ))).lintegral_comp_emb
        (MeasurableEquiv.neg (Fin n → ℝ)).measurableEmbedding (fun y : Fin n → ℝ => ‖g y‖ₑ)
      have hsub := (measurePreserving_sub_right (volume : Measure (Fin n → ℝ)) η).lintegral_comp_emb
        (MeasurableEquiv.subRight η).measurableEmbedding (fun y : Fin n → ℝ => ‖g (-y)‖ₑ)
      have heq_sub : (fun y : Fin n → ℝ => ‖g (η - y)‖ₑ) =
          fun y : Fin n → ℝ => ‖g (-(y - η))‖ₑ := by
        ext y
        rw [neg_sub]
      change ∫⁻ x, ‖g (η - x)‖ₑ = _
      rw [heq_sub]
      refine hsub.trans ?_
      simpa only [Function.comp_def, MeasurableEquiv.neg_apply] using hneg
    simp_rw [hinner]
    rw [lintegral_const_mul' _ _ hg_lt.ne]
  have hG_lt : ∫⁻ ξ : Fin n → ℝ, ‖G ξ‖ₑ ^ 2 < ⊤ := by
    have hle : ∫⁻ ξ : Fin n → ℝ, ‖G ξ‖ₑ ^ 2 ≤
        (∫⁻ y : Fin n → ℝ, ‖g y‖ₑ) ^ 2 * ∫⁻ η : Fin n → ℝ, ‖φ η‖ₑ ^ 2 := by
      calc ∫⁻ ξ, ‖G ξ‖ₑ ^ 2
          ≤ ∫⁻ ξ, (∫⁻ η, ‖transferredKernel p ξ η * φ η‖ₑ) ^ 2 := by
            refine lintegral_mono fun ξ => pow_le_pow_left' ?_ 2
            exact eNorm_integral_le_lintegral_eNorm _
        _ ≤ ∫⁻ ξ, (∫⁻ η, ‖g (η - ξ)‖ₑ * ‖φ η‖ₑ ^ 2) * ∫⁻ η, ‖g (η - ξ)‖ₑ :=
            lintegral_mono hcs_pt
        _ = (∫⁻ ξ, ∫⁻ η, ‖g (η - ξ)‖ₑ * ‖φ η‖ₑ ^ 2) * ∫⁻ y, ‖g y‖ₑ := by
            simp_rw [hg_shift_int]
            exact lintegral_mul_const' _ _ hg_lt.ne
        _ = ((∫⁻ y, ‖g y‖ₑ) * ∫⁻ η, ‖φ η‖ₑ ^ 2) * ∫⁻ y, ‖g y‖ₑ := by rw [htonelli]
        _ = (∫⁻ y, ‖g y‖ₑ) ^ 2 * ∫⁻ η, ‖φ η‖ₑ ^ 2 := by ring
    exact hle.trans_lt (ENNReal.mul_lt_top (ENNReal.pow_lt_top hg_lt) hφ_lt)
  refine (memLp_two_iff_integrable_sq_norm hG_meas).mpr ⟨hG_meas.norm.pow 2, ?_⟩
  change ∫⁻ ξ : Fin n → ℝ, ‖‖G ξ‖ ^ 2‖ₑ < ⊤
  have heq : (fun ξ : Fin n → ℝ => ‖‖G ξ‖ ^ 2‖ₑ) = fun ξ => ‖G ξ‖ₑ ^ 2 := by
    ext ξ
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (sq_nonneg _), ENNReal.ofReal_pow (norm_nonneg _),
      ofReal_norm]
  rw [heq]
  exact hG_lt

/-- Kernel transfer identity for $\pi_1(p)$ (`main.tex:384`): for any measurable $p$ on $H^n$
with exponential decay $|p(z, s)| \le C e^{-a(|z|^2 + |s|)}$ ($a > 0$), $\pi_1(p)$ acts on
$L^2(\mathbb{R}^n)$ as the integral operator with kernel `transferredKernel p`. -/
theorem pi1_kernel_transfer {n : ℕ} {p : HeisenbergGroup n → ℂ}
    (hp_meas : Measurable p) {a C : ℝ} (ha : 0 < a)
    (hp : ∀ q : HeisenbergGroup n,
      ‖p q‖ ≤ C * Real.exp (-a * (heisenbergNormSq q.z + |q.s|)))
    (φ : L2Rn n) :
    (groupFourierTransform n p 1 φ : (Fin n → ℝ) → ℂ) =ᵐ[volume]
      fun ξ : Fin n → ℝ => ∫ η : Fin n → ℝ, transferredKernel p ξ η * φ η := by
  have hp_int : Integrable p volume :=
    integrable_exp_decay_heisenberg hp_meas.aestronglyMeasurable ha hp
  let G : (Fin n → ℝ) → ℂ := fun ξ => ∫ η : Fin n → ℝ, transferredKernel p ξ η * φ η
  have hG_mem : MemLp G 2 volume := memLp_transferredKernel_mul hp_meas ha hp φ
  let gLp : L2Rn n := hG_mem.toLp G
  have hinner_eq (ψ : L2Rn n) :
      ⟪ψ, groupFourierTransform n p 1 φ⟫_ℂ = ⟪ψ, gLp⟫_ℂ := by
    rw [groupFourierTransform_apply hp_int φ]
    have hint_gf : Integrable (fun q : HeisenbergGroup n => p q • schrodingerRep n 1 q φ) volume :=
      (hp_int.norm.mul_const ‖φ‖).mono'
        (hp_int.aestronglyMeasurable.smul (continuous_schrodingerRep 1 φ).aestronglyMeasurable)
        (.of_forall fun q => by
          rw [norm_smul]
          exact mul_le_mul_of_nonneg_left (schrodingerRep_norm_le 1 q φ) (norm_nonneg _))
    change (innerSL ℂ ψ) (∫ q : HeisenbergGroup n, p q • schrodingerRep n 1 q φ) = _
    rw [← (innerSL ℂ ψ).integral_comp_comm hint_gf]
    have hlhs : (∫ q : HeisenbergGroup n, (innerSL ℂ ψ) (p q • schrodingerRep n 1 q φ)) =
        ∫ q : HeisenbergGroup n, ∫ ξ : Fin n → ℝ,
          starRingEnd ℂ (ψ ξ) * (p q * schrodingerApply 1 q (fun y => φ y) ξ) := by
      refine integral_congr_ae (.of_forall fun q => ?_)
      simp only [innerSL_apply_apply, inner_smul_right]
      rw [MeasureTheory.L2.inner_def]
      have hcongr : (fun ξ : Fin n → ℝ => ⟪ψ ξ, (schrodingerRep n 1 q φ) ξ⟫_ℂ) =ᵐ[volume]
          fun ξ : Fin n → ℝ => starRingEnd ℂ (ψ ξ) * schrodingerApply 1 q (fun y => φ y) ξ := by
        filter_upwards [schrodingerRep_coeFn 1 q φ] with ξ hξ
        rw [hξ, RCLike.inner_apply, mul_comm]
      rw [integral_congr_ae hcongr, ← integral_const_mul]
      refine integral_congr_ae (.of_forall fun ξ => by ring)
    have hrhs : ⟪ψ, gLp⟫_ℂ =
        ∫ ξ : Fin n → ℝ, ∫ q : HeisenbergGroup n,
          starRingEnd ℂ (ψ ξ) * (p q * schrodingerApply 1 q (fun y => φ y) ξ) := by
      rw [MeasureTheory.L2.inner_def]
      have hcongr : (fun ξ : Fin n → ℝ => ⟪ψ ξ, gLp ξ⟫_ℂ) =ᵐ[volume]
          fun ξ : Fin n → ℝ => starRingEnd ℂ (ψ ξ) * G ξ := by
        filter_upwards [hG_mem.coeFn_toLp] with ξ hξ
        rw [hξ, RCLike.inner_apply, mul_comm]
      rw [integral_congr_ae hcongr]
      refine integral_congr_ae (.of_forall fun ξ => ?_)
      dsimp only [G]
      rw [← inner_kernel_slice_eq hp_meas ha hp φ ξ, ← integral_const_mul]
    let emb_shift : HeisenbergGroup n × (Fin n → ℝ) ≃ᵐ HeisenbergGroup n × (Fin n → ℝ) :=
      { toFun := fun qξ => (qξ.1, qξ.2 + fun j => (qξ.1.z j).im)
        invFun := fun qη => (qη.1, qη.2 - fun j => (qη.1.z j).im)
        left_inv := fun qξ => by ext <;> simp
        right_inv := fun qη => by ext <;> simp
        measurable_toFun := measurable_fst.prodMk (measurable_snd.add
          (measurable_pi_iff.mpr fun j => Complex.continuous_im.measurable.comp
            ((measurable_pi_apply j).comp ((HeisenbergGroup.measurable_z n).comp measurable_fst))))
        measurable_invFun := measurable_fst.prodMk (measurable_snd.sub
          (measurable_pi_iff.mpr fun j => Complex.continuous_im.measurable.comp
            ((measurable_pi_apply j).comp
              ((HeisenbergGroup.measurable_z n).comp measurable_fst)))) }
    have hmp_shift : MeasurePreserving emb_shift (volume.prod volume) (volume.prod volume) := by
      refine ⟨emb_shift.measurable, ?_⟩
      ext S hS
      rw [Measure.map_apply emb_shift.measurable hS,
        ← lintegral_indicator_one (hS.preimage emb_shift.measurable), ← lintegral_indicator_one hS]
      change (∫⁻ qξ, (emb_shift ⁻¹' S).indicator (fun _ => (1 : ℝ≥0∞)) qξ ∂(volume.prod volume)) =
        ∫⁻ xy, S.indicator (fun _ => (1 : ℝ≥0∞)) xy ∂(volume.prod volume)
      have := (HeisenbergGroup.measurePreserving_equivProd n).sigmaFinite
      have hm_pre : AEMeasurable ((emb_shift ⁻¹' S).indicator (fun _ => (1 : ℝ≥0∞)))
          (volume.prod volume) :=
        ((measurable_const : Measurable (fun _ : HeisenbergGroup n × (Fin n → ℝ) =>
          (1 : ℝ≥0∞))).indicator (hS.preimage emb_shift.measurable)).aemeasurable
      have hm_S : AEMeasurable (S.indicator (fun _ => (1 : ℝ≥0∞))) (volume.prod volume) :=
        ((measurable_const : Measurable (fun _ : HeisenbergGroup n × (Fin n → ℝ) =>
          (1 : ℝ≥0∞))).indicator hS).aemeasurable
      rw [lintegral_prod _ hm_pre, lintegral_prod _ hm_S]
      refine lintegral_congr fun q => ?_
      have hadd := lintegral_add_right_eq_self (μ := (volume : Measure (Fin n → ℝ)))
        (fun x => S.indicator (fun _ => (1 : ℝ≥0∞)) (q, x)) (fun j => (q.z j).im)
      rw [← hadd]
      refine lintegral_congr fun ξ => ?_
      have hmem : (q, ξ) ∈ emb_shift ⁻¹' S ↔ (q, ξ + fun j => (q.z j).im) ∈ S := Set.mem_preimage
      let _ := Classical.propDecidable
      simp only [Set.indicator_apply, hmem]
    have hint_joint : Integrable (fun qξ : HeisenbergGroup n × (Fin n → ℝ) =>
        starRingEnd ℂ (ψ qξ.2) * (p qξ.1 * schrodingerApply 1 qξ.1 (fun y => φ y) qξ.2))
        (volume.prod volume) := by
      have hm_φ : AEStronglyMeasurable
          (fun qξ : HeisenbergGroup n × (Fin n → ℝ) =>
            φ (qξ.2 + fun j => (qξ.1.z j).im)) (volume.prod volume) :=
        (Lp.aestronglyMeasurable φ).comp_snd.comp_measurePreserving hmp_shift
      have hm_phase : Measurable
          (fun qξ : HeisenbergGroup n × (Fin n → ℝ) =>
            p qξ.1 * Complex.exp (Complex.I * ((1 : ℝ) : ℂ) *
              ((qξ.1.s + (∑ j : Fin n, (qξ.1.z j).re * qξ.2 j) +
                (∑ j : Fin n, (qξ.1.z j).re * (qξ.1.z j).im) / 2 : ℝ) : ℂ))) := by
        have hm_p : Measurable (fun qξ : HeisenbergGroup n × (Fin n → ℝ) => p qξ.1) :=
          hp_meas.comp measurable_fst
        have hm_z : Measurable (fun qξ : HeisenbergGroup n × (Fin n → ℝ) => qξ.1.z) :=
          (HeisenbergGroup.measurable_z n).comp measurable_fst
        have hm_s : Measurable (fun qξ : HeisenbergGroup n × (Fin n → ℝ) => qξ.1.s) :=
          (HeisenbergGroup.measurable_s n).comp measurable_fst
        have hm_re : ∀ j : Fin n,
            Measurable (fun qξ : HeisenbergGroup n × (Fin n → ℝ) => (qξ.1.z j).re) := fun j =>
          Complex.continuous_re.measurable.comp ((measurable_pi_apply j).comp hm_z)
        have hm_im : ∀ j : Fin n,
            Measurable (fun qξ : HeisenbergGroup n × (Fin n → ℝ) => (qξ.1.z j).im) := fun j =>
          Complex.continuous_im.measurable.comp ((measurable_pi_apply j).comp hm_z)
        have hm_arg : Measurable (fun qξ : HeisenbergGroup n × (Fin n → ℝ) =>
            qξ.1.s + (∑ j : Fin n, (qξ.1.z j).re * qξ.2 j) +
              (∑ j : Fin n, (qξ.1.z j).re * (qξ.1.z j).im) / 2) := by
          refine (hm_s.add (Finset.measurable_sum Finset.univ fun j _ =>
            (hm_re j).mul ((measurable_pi_apply j).comp measurable_snd))).add ?_
          exact (Finset.measurable_sum Finset.univ fun j _ =>
            (hm_re j).mul (hm_im j)).div_const 2
        exact hm_p.mul (Complex.continuous_exp.measurable.comp
          (measurable_const.mul (Complex.continuous_ofReal.measurable.comp hm_arg)))
      have hm_ψ : AEStronglyMeasurable
          (fun qξ : HeisenbergGroup n × (Fin n → ℝ) => starRingEnd ℂ (ψ qξ.2))
          (volume.prod volume) :=
        Complex.continuous_conj.comp_aestronglyMeasurable
          (Lp.aestronglyMeasurable ψ).comp_snd
      have hmeas : AEStronglyMeasurable
          (fun qξ : HeisenbergGroup n × (Fin n → ℝ) =>
            starRingEnd ℂ (ψ qξ.2) * (p qξ.1 * schrodingerApply 1 qξ.1 (fun y => φ y) qξ.2))
          (volume.prod volume) := by
        refine (hm_ψ.mul (hm_phase.aestronglyMeasurable.mul hm_φ)).congr
          (.of_forall fun qξ => ?_)
        simp only [schrodingerApply_def, Pi.mul_apply]
        ring
      have hdom1 : Integrable (fun qξ : HeisenbergGroup n × (Fin n → ℝ) =>
          (1 / 2 : ℝ) * (‖p qξ.1‖ * ‖ψ qξ.2‖ ^ 2)) (volume.prod volume) := by
        have hψ2 : Integrable (fun ξ : Fin n → ℝ => ‖ψ ξ‖ ^ 2) volume :=
          (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable ψ)).mp (Lp.memLp ψ)
        exact (hp_int.norm.mul_prod hψ2).const_mul (1 / 2 : ℝ)
      have hdom2 : Integrable (fun qξ : HeisenbergGroup n × (Fin n → ℝ) =>
          (1 / 2 : ℝ) * (‖p qξ.1‖ * ‖φ (qξ.2 + fun j => (qξ.1.z j).im)‖ ^ 2))
          (volume.prod volume) := by
        have hφ2 : Integrable (fun y : Fin n → ℝ => ‖φ y‖ ^ 2) volume :=
          (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable φ)).mp (Lp.memLp φ)
        have hbase : Integrable (fun qy : HeisenbergGroup n × (Fin n → ℝ) =>
            (1 / 2 : ℝ) * (‖p qy.1‖ * ‖φ qy.2‖ ^ 2)) (volume.prod volume) :=
          (hp_int.norm.mul_prod hφ2).const_mul (1 / 2 : ℝ)
        exact (hmp_shift.integrable_comp_emb emb_shift.measurableEmbedding).mpr hbase
      refine (hdom1.add hdom2).mono' hmeas (.of_forall fun qξ => ?_)
      rw [norm_mul, norm_mul, Complex.norm_conj]
      have hsch : ‖schrodingerApply 1 qξ.1 (fun y => φ y) qξ.2‖ =
          ‖φ (qξ.2 + fun j => (qξ.1.z j).im)‖ := by
        rw [schrodingerApply_def]
        have harg : Complex.I * (1 : ℂ) *
            ((qξ.1.s + (∑ j : Fin n, (qξ.1.z j).re * qξ.2 j) +
              (∑ j : Fin n, (qξ.1.z j).re * (qξ.1.z j).im) / 2 : ℝ) : ℂ) =
            ((qξ.1.s + (∑ j : Fin n, (qξ.1.z j).re * qξ.2 j) +
              (∑ j : Fin n, (qξ.1.z j).re * (qξ.1.z j).im) / 2 : ℝ) : ℂ) * Complex.I := by
          ring
        rw [norm_mul]
        simpa only [Complex.ofReal_one] using congrArg
          (fun z : ℂ => ‖Complex.exp z‖ * ‖φ (qξ.2 + fun j => (qξ.1.z j).im)‖) harg |>.trans
          (by rw [Complex.norm_exp_ofReal_mul_I, one_mul])
      rw [hsch]
      have ham : ‖ψ qξ.2‖ * ‖φ (qξ.2 + fun j => (qξ.1.z j).im)‖ ≤
          (1 / 2 : ℝ) * (‖ψ qξ.2‖ ^ 2 + ‖φ (qξ.2 + fun j => (qξ.1.z j).im)‖ ^ 2) := by
        have hsq := sq_nonneg (‖ψ qξ.2‖ - ‖φ (qξ.2 + fun j => (qξ.1.z j).im)‖)
        linarith [hsq]
      calc ‖ψ qξ.2‖ * (‖p qξ.1‖ * ‖φ (qξ.2 + fun j => (qξ.1.z j).im)‖)
          = ‖p qξ.1‖ * (‖ψ qξ.2‖ * ‖φ (qξ.2 + fun j => (qξ.1.z j).im)‖) := by ring
        _ ≤ ‖p qξ.1‖ * ((1 / 2 : ℝ) *
              (‖ψ qξ.2‖ ^ 2 + ‖φ (qξ.2 + fun j => (qξ.1.z j).im)‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left ham (norm_nonneg _)
        _ = (1 / 2 : ℝ) * (‖p qξ.1‖ * ‖ψ qξ.2‖ ^ 2) +
              (1 / 2 : ℝ) * (‖p qξ.1‖ * ‖φ (qξ.2 + fun j => (qξ.1.z j).im)‖ ^ 2) := by ring
    have := (HeisenbergGroup.measurePreserving_equivProd n).sigmaFinite
    rw [hlhs, hrhs, ← integral_prod _ hint_joint]
    exact integral_prod_symm _ hint_joint
  have heq : groupFourierTransform n p 1 φ = gLp := by
    have h0 := hinner_eq (groupFourierTransform n p 1 φ - gLp)
    have hsub : ⟪groupFourierTransform n p 1 φ - gLp, groupFourierTransform n p 1 φ - gLp⟫_ℂ = 0 :=
      by rw [inner_sub_right, h0, sub_self]
    exact sub_eq_zero.mp (inner_self_eq_zero.mp hsub)
  rw [heq]
  exact hG_mem.coeFn_toLp

end Papers.thangavelu_hardys_theorem_heisenberg_group_2001

end
