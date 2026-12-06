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
public import Papers.thangavelu_hardys_theorem_heisenberg_group_2001.RocklandElliptic
public import Papers.thangavelu_hardys_theorem_heisenberg_group_2001.Section3Examples

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linter.Style
import Papers.thangavelu_hardys_theorem_heisenberg_group_2001.HeatKernel
import Papers.thangavelu_hardys_theorem_heisenberg_group_2001.HeatKernelWeyl
import Papers.thangavelu_hardys_theorem_heisenberg_group_2001.HeisenbergConv
import Papers.thangavelu_hardys_theorem_heisenberg_group_2001.HeisenbergHardy
import Papers.thangavelu_hardys_theorem_heisenberg_group_2001.HermiteFunctions
import Papers.thangavelu_hardys_theorem_heisenberg_group_2001.OperatorAction

/-!
# Unconditional Non-Vacuity Witnesses for Theorems 1.1–1.4 and Section 3

This module constructs concrete, unconditional witnesses demonstrating the non-vacuity of the
main theorems in Thangavelu (2001):

* `sublaplacianRocklandSystem` and `nonvacuity_theorem_1_3`: the sublaplacian $\mathcal{L}$ and
  its Gaveau–Hulanicki heat kernel $p_t$ unconditionally inhabit `RocklandHeatSystem n`, with
  non-zero $L^2$ witness `fun p => (heatKernel n 1 p : ℂ)`.
* `nonvacuity_follandStein_theorem_1_3` and
  `nonvacuity_linearCombPartialSublaplacianOp_theorem_1_3`: unconditional `RocklandHeatKernelData`
  witnesses for Section 3 (`follandStein_theorem_1_3` at $\gamma = 0$ and
  `linearCombPartialSublaplacianOp_theorem_1_3` at $c \equiv 1$).
* `hermiteEllipticSystem` and `nonvacuity_theorem_1_4`: the harmonic oscillator
  $H = -\Delta + |x|^2$ and the transferred kernel $K_t = \pi_1(p_t)$ unconditionally inhabit
  `EllipticHermiteSystem n`, with non-zero $L^2(\mathbb{R}^n)$ witness `hermiteFunLp n 1 0`.
* `nonvacuity_theorem_1_1` and `nonvacuity_theorem_1_2`: concrete non-zero heat-kernel witnesses
  verifying all standing regularity, exponential decay, and Hilbert–Schmidt hypotheses.
-/

public section

noncomputable section

open MeasureTheory Complex Real Set Filter Topology
open scoped ENNReal InnerProductSpace ComplexInnerProductSpace

namespace Papers.thangavelu_hardys_theorem_heisenberg_group_2001

private lemma heatKernel_not_ae_zero {n : ℕ} (hn : 0 < n) {t : ℝ} (ht : 0 < t) :
    ¬ ((fun p : HeisenbergGroup n => (heatKernel n t p : ℂ)) =ᵐ[volume] 0) := by
  intro hae
  have hpos : 0 < heatKernel n t 1 := heatKernel_one_pos hn ht
  have hcont : Continuous
      (fun zs : (Fin n → ℂ) × ℝ => heatKernel n t ((HeisenbergGroup.homeomorphProd n).symm zs)) :=
    (continuous_heatKernel hn ht).comp (HeisenbergGroup.homeomorphProd n).symm.continuous
  have hopen : IsOpen
      {zs : (Fin n → ℂ) × ℝ | heatKernel n t ((HeisenbergGroup.homeomorphProd n).symm zs) ≠ 0} :=
    isOpen_ne.preimage hcont
  have h1_eq : (HeisenbergGroup.homeomorphProd n).symm (0, 0) = (1 : HeisenbergGroup n) := by
    rw [HeisenbergGroup.homeomorphProd_symm_apply]
    ext <;> simp
  have hne : ({zs : (Fin n → ℂ) × ℝ |
      heatKernel n t ((HeisenbergGroup.homeomorphProd n).symm zs) ≠ 0}).Nonempty := by
    refine ⟨(0, 0), ?_⟩
    change heatKernel n t ((HeisenbergGroup.homeomorphProd n).symm (0, 0)) ≠ 0
    rw [h1_eq]
    exact hpos.ne'
  have hm_pos : 0 < (volume : Measure ((Fin n → ℂ) × ℝ))
      {zs : (Fin n → ℂ) × ℝ | heatKernel n t ((HeisenbergGroup.homeomorphProd n).symm zs) ≠ 0} :=
    hopen.measure_pos volume hne
  have hae' : (fun zs : (Fin n → ℂ) × ℝ =>
      (heatKernel n t ((HeisenbergGroup.measurableEquivProd n).symm zs) : ℂ)) =ᵐ[volume] 0 :=
    (HeisenbergGroup.measurePreserving_equivProd_symm n).quasiMeasurePreserving.ae_eq_comp hae
  have hnull : (volume : Measure ((Fin n → ℂ) × ℝ))
      {zs : (Fin n → ℂ) × ℝ | heatKernel n t ((HeisenbergGroup.homeomorphProd n).symm zs) ≠ 0} =
      0 := by
    dsimp only [Filter.EventuallyEq] at hae'
    rw [ae_iff] at hae'
    convert hae' using 2
    ext zs
    simp [HeisenbergGroup.homeomorphProd_symm_apply, HeisenbergGroup.measurableEquivProd_symm_apply]
  exact hm_pos.ne' hnull

private lemma expNegTHarmite_eigenspace_eq {n : ℕ} {lam : ℝ} (hlam : lam ≠ 0) (m : ℕ)
    {t : ℝ} (ht : 0 ≤ t) (φ : hermiteEigenspace n lam m) :
    expNegTHarmite n lam t (φ : L2Rn n) =
      (Real.exp (-t * ((2 * m + n : ℕ) : ℝ) * |lam|) : ℂ) • (φ : L2Rn n) := by
  obtain ⟨u, hu_mem, hu_eq⟩ := coeffEval_surjective_eigenspace hlam m φ.1 φ.2
  rw [← hu_eq, coeffEval_apply]
  dsimp only [Finsupp.sum]
  rw [map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun α hα => ?_
  rw [map_smul, expNegTHarmite_hermiteFunLp hlam ht α,
    multiIndexLen_eq_of_mem_hermiteCoeffEigenspace hu_mem hα, smul_comm]

private lemma hermiteEigenspaceEndo_sublaplacian_eq {n : ℕ} {lam : ℝ} (hlam : lam ≠ 0) (m : ℕ)
    (hcomm : Commute (dPiOp n lam (sublaplacianOp n)) (dPiOp n lam (sublaplacianOp n)))
    (φ : hermiteEigenspace n lam m) :
    hermiteEigenspaceEndo (dPiOp n lam (sublaplacianOp n)) hlam m hcomm φ =
      ((((2 * m + n : ℕ) : ℝ) * |lam| : ℝ) : ℂ) • φ := by
  ext1
  obtain ⟨u, hu_mem, hu_eq⟩ := coeffEval_surjective_eigenspace hlam m φ.1 φ.2
  rw [hermiteEigenspaceEndo_apply_of_eq hlam m hcomm hu_eq,
    (mem_hermiteCoeffEigenspace_iff hlam m u).mp hu_mem, map_smul, hu_eq]
  rfl

private lemma opOnEigenspace_sublaplacian_eq {n : ℕ} {lam : ℝ} (hlam : lam ≠ 0) (m : ℕ)
    (hcomm : CommutesSublaplacian (sublaplacianOp n)) (φ : hermiteEigenspace n lam m) :
    opOnEigenspace (sublaplacianOp n) hcomm hlam m φ =
      ((((2 * m + n : ℕ) : ℝ) * |lam| : ℝ) : ℂ) • φ := by
  rw [opOnEigenspace_def]
  exact hermiteEigenspaceEndo_sublaplacian_eq hlam m (hcomm lam hlam) φ

private lemma hasDerivAt_rexp_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (μ : ℝ) (φ : E) (s : ℝ) :
    HasDerivAt (fun t : ℝ => (Real.exp (-t * μ) : ℂ) • φ)
      (-((μ : ℂ) • ((Real.exp (-s * μ) : ℂ) • φ))) s := by
  have hd_real : HasDerivAt (fun t : ℝ => Real.exp (-t * μ)) (-μ * Real.exp (-s * μ)) s := by
    have hlin : HasDerivAt (fun t : ℝ => -t * μ) (-μ) s := by
      have := (hasDerivAt_id s).neg.mul_const μ
      simpa using this
    simpa [mul_comm] using hlin.exp
  have hd_c : HasDerivAt (fun t : ℝ => (Real.exp (-t * μ) : ℂ))
      ((-μ * Real.exp (-s * μ) : ℝ) : ℂ) s := by
    have hcomp := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s hd_real
    refine hcomp.congr_deriv ?_
    simp [Complex.ofRealCLM_apply]
  have hd_smul := hd_c.smul_const φ
  refine hd_smul.congr_deriv ?_
  rw [smul_smul]
  push_cast
  ring_nf
  rw [neg_smul]

private lemma sublaplacian_commutes (n : ℕ) : CommutesSublaplacian (sublaplacianOp n) :=
  fun _ _ => Commute.refl _

/-- Unconditional canonical `RocklandHeatSystem n` inhabited by the sublaplacian
$\mathcal{L}$ and its Gaveau–Hulanicki heat kernel $p_t$ (`theorem_1_3` non-vacuity). -/
@[nolint defsWithUnderscore]
def sublaplacianRocklandSystem {n : ℕ} (hn : 0 < n) : RocklandHeatSystem n :=
  let C_hk := Classical.choose (heatKernel_bound n hn)
  let hC_hk := Classical.choose_spec (heatKernel_bound n hn)
  { op := sublaplacianOp n
    rockland := by
      have hadm : ∀ k : ℕ, |(0 : ℝ)| ≠ ((2 * k + n : ℕ) : ℝ) := by
        intro k
        rw [abs_zero]
        have : (0 : ℝ) < ((2 * k + n : ℕ) : ℝ) := by exact_mod_cast Nat.add_pos_right _ hn
        exact this.ne
      exact follandSteinOp_isRocklandOp hn hadm
    commutes := sublaplacian_commutes n
    c := 1
    hc_pos := zero_lt_one
    coercive := fun _ _ => by rw [one_mul]
    q := fun t p => (heatKernel n t p : ℂ)
    q_integrable := fun ht => heatKernel_integrable hn ht
    C₀ := C_hk
    hC₀ := hC_hk.1
    A := Real.pi / 96
    hA := by positivity
    q_bound := fun ht p => by
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact hC_hk.2 ht p
    eigenspaceSemigroup := fun {lam} _ m t =>
      (Real.exp (-t * ((2 * m + n : ℕ) : ℝ) * |lam|) : ℂ) • LinearMap.id
    semigroup_zero := fun _ _ => by
      ext φ
      simp
    semigroup_eq_fourier := fun {lam} hlam m {t} ht φ => by
      have hgf : groupFourierTransform n (fun p => (heatKernel n t p : ℂ)) lam =
          expNegTHarmite n lam t := by
        rw [groupFourierTransform_eq_weylTransform_centralFourier (heatKernel_integrable hn ht) lam]
        have hcf : centralFourier (fun p => (heatKernel n t p : ℂ)) (lam : ℂ) =
            heatKernelCentral n t lam := by
          ext1 z; exact centralFourier_heatKernel hn ht lam z
        rw [hcf, weylTransform_heatKernelCentral ht hlam]
      rw [hgf, expNegTHarmite_eigenspace_eq hlam m ht.le φ]
      rfl
    semigroup_continuousOn := fun {lam} _ m φ => by
      refine Continuous.continuousOn ?_
      exact (Complex.continuous_ofReal.comp (Real.continuous_exp.comp (by fun_prop))).smul
        continuous_const
    semigroup_hasDerivAt := fun {lam} hlam m φ s _ => by
      change HasDerivAt
        (fun t => (Real.exp (-t * ((2 * m + n : ℕ) : ℝ) * |lam|) : ℂ) • φ)
        (-(opOnEigenspace (sublaplacianOp n) (sublaplacian_commutes n) hlam m
          ((Real.exp (-s * ((2 * m + n : ℕ) : ℝ) * |lam|) : ℂ) • φ))) s
      rw [map_smul, opOnEigenspace_sublaplacian_eq hlam m (sublaplacian_commutes n) φ, smul_comm]
      have h := hasDerivAt_rexp_smul (((2 * m + n : ℕ) : ℝ) * |lam|) φ s
      refine (h.congr_of_eventuallyEq (.of_forall fun t => ?_)).congr_deriv ?_
      · congr 3; ring
      · push_cast
        congr 1; congr 3; ring }

/-- Joint non-vacuity witness for **Theorem 1.3** (`theorem_1_3`): for every $n \ge 1$,
`sublaplacianRocklandSystem hn` and `f := fun p => (heatKernel n 1 p : ℂ)` unconditionally
satisfy `MemLp f 2 volume` and `¬ (f =ᵐ[volume] 0)`, yielding the impossibility of
$|f * p_t| \le C_t p_{t'}$ for $0 < t' < B t$. -/
theorem nonvacuity_theorem_1_3 {n : ℕ} (hn : 0 < n) :
    let sys := sublaplacianRocklandSystem hn
    let f : HeisenbergGroup n → ℂ := fun p => (heatKernel n 1 p : ℂ)
    MemLp f 2 volume ∧ ¬ (f =ᵐ[volume] 0) ∧
      ∃ B > 0, ∀ {t t' C_t : ℝ}, 0 < t → 0 < t' → t' < B * t →
        ¬ (∀ p : HeisenbergGroup n, ‖heisenbergConv f (sys.q t) p‖ ≤ C_t * ‖sys.q t' p‖) := by
  intro sys f
  refine ⟨heatKernel_memLp hn one_pos, heatKernel_not_ae_zero hn one_pos, ?_⟩
  obtain ⟨B, hB, himp⟩ := theorem_1_3 hn sys
  exact ⟨B, hB, fun ht ht' htt' =>
    himp (heatKernel_memLp hn one_pos) (heatKernel_not_ae_zero hn one_pos) ht ht' htt'⟩

/-- Transport `sublaplacianRocklandSystem` heat-kernel and semigroup data to any operator
definitionally or propositionally equal to `sublaplacianOp n`. -/
def heatKernelDataOfEqSublaplacian {n : ℕ} (hn : 0 < n)
    {L : LeftInvariantHomog2Op n} (hL : L = sublaplacianOp n)
    (hcomm : CommutesSublaplacian L) :
    RocklandHeatKernelData L hcomm :=
  let sys := sublaplacianRocklandSystem hn
  { q := sys.q
    q_integrable := sys.q_integrable
    C₀ := sys.C₀
    hC₀ := sys.hC₀
    A := sys.A
    hA := sys.hA
    q_bound := sys.q_bound
    eigenspaceSemigroup := sys.eigenspaceSemigroup
    semigroup_zero := sys.semigroup_zero
    semigroup_eq_fourier := sys.semigroup_eq_fourier
    semigroup_continuousOn := sys.semigroup_continuousOn
    semigroup_hasDerivAt := fun hlam m φ s hs => by
      subst hL
      exact sys.semigroup_hasDerivAt hlam m φ hs }

/-- Unconditional joint non-vacuity witness for `follandStein_theorem_1_3`: instantiates
$\gamma = 0$ using the Gaveau–Hulanicki heat kernel data for $\mathcal{L}_0 = \mathcal{L}$ and
the non-zero $L^2$ witness `fun p => (heatKernel n 1 p : ℂ)`. -/
theorem nonvacuity_follandStein_theorem_1_3 {n : ℕ} (hn : 0 < n) :
    let hk := heatKernelDataOfEqSublaplacian hn (follandSteinOp_zero_eq n)
      (follandSteinOp_commutesSublaplacian n 0)
    let f : HeisenbergGroup n → ℂ := fun p => (heatKernel n 1 p : ℂ)
    |(0 : ℝ)| < (n : ℝ) ∧ MemLp f 2 volume ∧ ¬ (f =ᵐ[volume] 0) ∧
      ∀ {t t' C_t : ℝ}, 0 < t → 0 < t' →
        t' < 2 * hk.A * (1 - |(0 : ℝ)| / (n : ℝ)) * t →
        ¬ (∀ p : HeisenbergGroup n, ‖heisenbergConv f (hk.q t) p‖ ≤ C_t * ‖hk.q t' p‖) := by
  intro hk f
  have hγ : |(0 : ℝ)| < (n : ℝ) := by
    rw [abs_zero]
    exact Nat.cast_pos.mpr hn
  exact ⟨hγ, heatKernel_memLp hn one_pos, heatKernel_not_ae_zero hn one_pos, fun ht ht' htt' =>
    follandStein_theorem_1_3 hn hγ hk
      (heatKernel_memLp hn one_pos) (heatKernel_not_ae_zero hn one_pos) ht ht' htt'⟩

/-- Unconditional joint non-vacuity witness for `linearCombPartialSublaplacianOp_theorem_1_3`:
instantiates $c \equiv 1$ using the Gaveau–Hulanicki heat kernel data for
$\sum_{j=1}^n \mathcal{L}_j = \mathcal{L}$ and `fun p => (heatKernel n 1 p : ℂ)`. -/
theorem nonvacuity_linearCombPartialSublaplacianOp_theorem_1_3 {n : ℕ} (hn : 0 < n) :
    let c : Fin n → ℝ := fun _ => 1
    let hk := heatKernelDataOfEqSublaplacian hn (linearCombPartialSublaplacianOp_ones_eq n)
      (linearCombPartialSublaplacianOp_commutesSublaplacian c)
    let j0 : Fin n := ⟨0, hn⟩
    let cMin : ℝ := Finset.univ.inf' ⟨j0, Finset.mem_univ j0⟩ c
    let f : HeisenbergGroup n → ℂ := fun p => (heatKernel n 1 p : ℂ)
    (∀ j : Fin n, 0 < c j) ∧ MemLp f 2 volume ∧ ¬ (f =ᵐ[volume] 0) ∧
      ∀ {t t' C_t : ℝ}, 0 < t → 0 < t' → t' < 2 * hk.A * cMin * t →
        ¬ (∀ p : HeisenbergGroup n, ‖heisenbergConv f (hk.q t) p‖ ≤ C_t * ‖hk.q t' p‖) := by
  intro c hk j0 cMin f
  have hc : ∀ j : Fin n, 0 < c j := fun _ => zero_lt_one
  exact ⟨hc, heatKernel_memLp hn one_pos, heatKernel_not_ae_zero hn one_pos, fun ht ht' htt' =>
    linearCombPartialSublaplacianOp_theorem_1_3 hn hc hk
      (heatKernel_memLp hn one_pos) (heatKernel_not_ae_zero hn one_pos) ht ht' htt'⟩

/-- Unconditional canonical `EllipticHermiteSystem n` inhabited by the harmonic oscillator
$H = -\Delta + |x|^2$ and the transferred kernel $K_t = \pi_1(p_t)$ (`theorem_1_4` non-vacuity). -/
@[nolint defsWithUnderscore]
def hermiteEllipticSystem {n : ℕ} (hn : 0 < n) : EllipticHermiteSystem n :=
  let C_hk := Classical.choose (heatKernel_bound n hn)
  let hC_hk := Classical.choose_spec (heatKernel_bound n hn)
  { op :=
      { principal := fun _ => 1
        principal_symm := fun _ => Matrix.isSymm_one
        firstOrder := fun _ => 0
        zeroOrder := fun x => ((∑ j : Fin n, (x j) ^ 2 : ℝ) : ℂ)
        ellipticConst := 1
        helliptic := zero_lt_one
        uniformlyElliptic := fun _ v => by
          rw [one_mul]
          refine le_of_eq ?_
          simp [Matrix.one_apply, sq]
        onHermiteSpan := dPiOp n 1 (sublaplacianOp n)
        onHermiteSpan_eq := fun α x => by
          rw [dPiOp_sublaplacian_single, Finsupp.smul_single, smul_eq_mul, mul_one,
            Finsupp.sum_single_index (zero_mul _)]
          simp only [abs_one, mul_one, Complex.ofReal_natCast]
          exact (hermiteFun_harmonic_eq α x).symm }
    commutes_hermite := Commute.refl _
    c := 1
    hc_pos := zero_lt_one
    coercive := fun _ => by rw [one_mul]
    K := fun t => transferredKernel (fun p => (heatKernel n t p : ℂ))
    C₀ := C_hk * (2 * 96 / Real.pi) * (Real.sqrt 96) ^ n
    hC₀ := by have := hC_hk.1; positivity
    A := Real.pi / 96
    hA := by positivity
    K_bound := fun {t} ht x y => by
      let a : ℝ := (Real.pi / 96) / t
      let C_t : ℝ := C_hk * t ^ (-(n + 1 : ℤ))
      have ha : 0 < a := by positivity
      have hp : ∀ q : HeisenbergGroup n,
          ‖(heatKernel n t q : ℂ)‖ ≤
            C_t * Real.exp (-a * (heisenbergNormSq q.z + |q.s|)) := by
        intro q
        rw [Complex.norm_real, Real.norm_eq_abs]
        refine (hC_hk.2 ht q).trans_eq ?_
        dsimp only [C_t, a]
        congr 1; congr 1; ring
      have hd := transferredKernel_gaussian_decay ha hp x y
      refine hd.trans_eq ?_
      have h2a : 2 / a = (2 * 96 / Real.pi) * t := by
        dsimp only [a]; field_simp [Real.pi_ne_zero]
      have hsq : Real.sqrt (Real.pi / a) = Real.sqrt 96 * t ^ (1 / 2 : ℝ) := by
        have hpa : Real.pi / a = 96 * t := by
          dsimp only [a]; field_simp [Real.pi_ne_zero]
        rw [hpa, Real.sqrt_mul (by norm_num), ← Real.sqrt_eq_rpow]
      have hpow : (Real.sqrt (Real.pi / a)) ^ n =
          (Real.sqrt 96) ^ n * t ^ ((n : ℝ) / 2) := by
        rw [hsq, mul_pow, ← Real.rpow_natCast (t ^ (1 / 2 : ℝ)) n, ← Real.rpow_mul ht.le]
        congr 2; ring
      have ht_pow : t ^ (-(n + 1 : ℤ)) * t * t ^ ((n : ℝ) / 2) = t ^ (-(n : ℝ) / 2) := by
        have ht1 : t = t ^ (1 : ℝ) := (Real.rpow_one t).symm
        rw [← Real.rpow_intCast t (-(n + 1 : ℤ))]
        conv_lhs => lhs; rhs; rw [ht1]
        rw [← Real.rpow_add ht, ← Real.rpow_add ht]
        congr 1
        push_cast
        ring
      have hxy : ∑ j : Fin n, (y j - x j) ^ 2 = ∑ j : Fin n, (x j - y j) ^ 2 :=
        Finset.sum_congr rfl fun j _ => by ring
      have hexp : -a * ∑ j : Fin n, (y j - x j) ^ 2 =
          -(Real.pi / 96) * (∑ j : Fin n, (x j - y j) ^ 2) / t := by
        dsimp only [a]; rw [hxy]; ring
      rw [h2a, hpow, hexp]
      calc C_t * ((2 * 96 / Real.pi) * t) * ((Real.sqrt 96) ^ n * t ^ ((n : ℝ) / 2)) *
              Real.exp (-(Real.pi / 96) * (∑ j : Fin n, (x j - y j) ^ 2) / t)
          = (C_hk * (2 * 96 / Real.pi) * (Real.sqrt 96) ^ n) *
              (t ^ (-(n + 1 : ℤ)) * t * t ^ ((n : ℝ) / 2)) *
              Real.exp (-(Real.pi / 96) * (∑ j : Fin n, (x j - y j) ^ 2) / t) := by
            dsimp only [C_t]; ring
        _ = (C_hk * (2 * 96 / Real.pi) * (Real.sqrt 96) ^ n) * t ^ (-(n : ℝ) / 2) *
              Real.exp (-(Real.pi / 96) * (∑ j : Fin n, (x j - y j) ^ 2) / t) := by
            rw [ht_pow]
    semigroup := expNegTHarmite n 1
    semigroup_zero := by
      ext1 φ
      have h1 : (|1| : ℝ) ≠ 0 := by norm_num
      let b := hermiteBasis n |1| h1
      apply b.repr.injective
      ext α
      have hrepr := b.repr_apply_apply (expNegTHarmite n 1 0 φ) α
      rw [coe_hermiteBasis] at hrepr
      have hself : ⟪hermiteFunLp n |1| α, expNegTHarmite n 1 0 φ⟫_ℂ =
          ⟪hermiteFunLp n |1| α, φ⟫_ℂ := by
        rw [expNegTHarmite_inner one_ne_zero le_rfl]
        have hsum : (∑' β : Fin n → ℕ,
            (Real.exp (-0 * ((2 * multiIndexLen β + n : ℕ) : ℝ) * |1|) : ℂ) *
              ⟪hermiteFunLp n |1| α, hermiteFunLp n |1| β⟫_ℂ *
              ⟪hermiteFunLp n |1| β, φ⟫_ℂ) = ⟪hermiteFunLp n |1| α, φ⟫_ℂ := by
          rw [tsum_eq_single α]
          · rw [inner_hermiteFunLp h1 α α]
            simp
          · intro β hβα
            have horth : ⟪hermiteFunLp n |1| α, hermiteFunLp n |1| β⟫_ℂ = 0 := by
              rw [inner_hermiteFunLp h1 α β]
              exact ite_eq_right_iff.mpr fun h => absurd h.symm hβα
            rw [horth, mul_zero, zero_mul]
        exact hsum
      have hrepr2 := b.repr_apply_apply φ α
      rw [coe_hermiteBasis] at hrepr2
      rw [hrepr, hself, ← hrepr2]
      rfl
    semigroup_kernel_rep := fun {t} ht f => by
      have hp_meas : Measurable (fun q : HeisenbergGroup n => (heatKernel n t q : ℂ)) :=
        (Complex.continuous_ofReal.comp (continuous_heatKernel hn ht)).measurable
      let a : ℝ := (Real.pi / 96) / t
      let C_t : ℝ := C_hk * t ^ (-(n + 1 : ℤ))
      have ha : 0 < a := by positivity
      have hp : ∀ q : HeisenbergGroup n,
          ‖(heatKernel n t q : ℂ)‖ ≤
            C_t * Real.exp (-a * (heisenbergNormSq q.z + |q.s|)) := by
        intro q
        rw [Complex.norm_real, Real.norm_eq_abs]
        refine (hC_hk.2 ht q).trans_eq ?_
        dsimp only [C_t, a]; congr 1; congr 1; ring
      have hgf : groupFourierTransform n (fun q => (heatKernel n t q : ℂ)) 1 =
          expNegTHarmite n 1 t := by
        rw [groupFourierTransform_eq_weylTransform_centralFourier (heatKernel_integrable hn ht) 1]
        have hcf : centralFourier (fun q => (heatKernel n t q : ℂ)) ((1 : ℝ) : ℂ) =
            heatKernelCentral n t 1 := by
          ext1 z; exact centralFourier_heatKernel hn ht 1 z
        rw [hcf, weylTransform_heatKernelCentral ht one_ne_zero]
      rw [← hgf]
      exact pi1_kernel_transfer hp_meas ha hp f
    semigroup_selfAdjoint_hermite := fun {t} ht f α => by
      have h1 : (|1| : ℝ) ≠ 0 := by norm_num
      have h_lhs : ⟪expNegTHarmite n 1 t f, hermiteFunLp n 1 α⟫_ℂ =
          starRingEnd ℂ ⟪hermiteFunLp n 1 α, expNegTHarmite n 1 t f⟫_ℂ :=
        (inner_conj_symm _ _).symm
      have h_ev : expNegTHarmite n 1 t (hermiteFunLp n 1 α) =
          (Real.exp (-t * ((2 * multiIndexLen α + n : ℕ) : ℝ) * |1|) : ℂ) •
            hermiteFunLp n 1 α := by
        simpa only [abs_one] using expNegTHarmite_hermiteFunLp one_ne_zero ht.le α
      rw [h_ev, inner_smul_right, h_lhs, expNegTHarmite_inner one_ne_zero ht.le]
      simp only [abs_one]
      rw [tsum_eq_single α]
      · have hdiag : ⟪hermiteFunLp n 1 α, hermiteFunLp n 1 α⟫_ℂ = 1 := by
          simpa only [abs_one] using (by rw [inner_hermiteFunLp h1 α α]; simp :
            ⟪hermiteFunLp n |1| α, hermiteFunLp n |1| α⟫_ℂ = 1)
        rw [hdiag, mul_one, map_mul, Complex.conj_ofReal,
          ← inner_conj_symm f (hermiteFunLp n 1 α)]
      · intro β hβα
        have horth : ⟪hermiteFunLp n 1 α, hermiteFunLp n 1 β⟫_ℂ = 0 := by
          have ho : ⟪hermiteFunLp n |1| α, hermiteFunLp n |1| β⟫_ℂ = 0 := by
            rw [inner_hermiteFunLp h1 α β]
            exact ite_eq_right_iff.mpr fun h => absurd h.symm hβα
          simpa only [abs_one] using ho
        rw [horth, mul_zero, zero_mul]
    semigroupEigenspace := fun m t =>
      (Real.exp (-t * ((2 * m + n : ℕ) : ℝ)) : ℂ) • LinearMap.id
    eigenspace_zero := fun _ => by ext φ; simp
    eigenspace_eq_semigroup := fun m {t} ht φ => by
      rw [expNegTHarmite_eigenspace_eq one_ne_zero m ht φ, abs_one, mul_one]
      rfl
    eigenspace_continuousOn := fun m φ => by
      refine Continuous.continuousOn ?_
      exact (Complex.continuous_ofReal.comp (Real.continuous_exp.comp (by fun_prop))).smul
        continuous_const
    eigenspace_hasDerivAt := fun m φ s _ => by
      have hendo : hermiteEigenspaceEndo (dPiOp n 1 (sublaplacianOp n)) one_ne_zero m
          (Commute.refl _) φ = (((2 * m + n : ℕ) : ℝ) : ℂ) • φ := by
        simpa only [abs_one, mul_one] using
          hermiteEigenspaceEndo_sublaplacian_eq one_ne_zero m (Commute.refl _) φ
      change HasDerivAt
        (fun t => (Real.exp (-t * ((2 * m + n : ℕ) : ℝ)) : ℂ) • φ)
        (-(hermiteEigenspaceEndo (dPiOp n 1 (sublaplacianOp n)) one_ne_zero m
          (Commute.refl _) ((Real.exp (-s * ((2 * m + n : ℕ) : ℝ)) : ℂ) • φ))) s
      rw [map_smul, hendo, smul_comm]
      exact hasDerivAt_rexp_smul ((2 * m + n : ℕ) : ℝ) φ s }

/-- Joint non-vacuity witness for **Theorem 1.4** (`theorem_1_4`): for every $n \ge 1$,
`hermiteEllipticSystem hn` and `f := hermiteFunLp n 1 0` unconditionally witness $f \ne 0$
and the impossibility of $|u(x, t)| \le C |K_{t'}(x, 0)|$ for $0 < t' < B \tanh t$. -/
theorem nonvacuity_theorem_1_4 {n : ℕ} (hn : 0 < n) :
    let sys := hermiteEllipticSystem hn
    let f : L2Rn n := hermiteFunLp n 1 0
    f ≠ 0 ∧ ∃ B > 0, ∀ {t t' C : ℝ}, 0 < t → 0 < t' → t' < B * Real.tanh (sys.c * t) →
      ¬ (∀ x : Fin n → ℝ, ‖∫ y : Fin n → ℝ, sys.K t x y * f y‖ ≤ C * ‖sys.K t' x 0‖) := by
  intro sys f
  have hf_ne : f ≠ 0 := by
    intro h0
    have hnorm : ⟪hermiteFunLp n 1 0, hermiteFunLp n 1 0⟫_ℂ = 1 := by
      rw [inner_hermiteFunLp one_ne_zero 0 0]
      simp
    change ⟪f, f⟫_ℂ = 1 at hnorm
    rw [h0, inner_zero_left] at hnorm
    exact zero_ne_one hnorm
  obtain ⟨B, hB, himp⟩ := theorem_1_4 hn sys
  exact ⟨hf_ne, B, hB, fun ht ht' htt' => himp hf_ne ht ht' htt'⟩

/-- Non-vacuity witness for **Theorem 1.1** (`theorem_1_1`): `f := fun p => (heatKernel 1 1 p : ℂ)`
unconditionally satisfies `MemLp f 2 volume` and `¬ (f =ᵐ[volume] 0)`, so `theorem_1_1` forces
no estimate $\|(f * p_t)(p)\| \le C_t p_{t'}(p)$ whenever $0 < t' < t / 2$. -/
theorem nonvacuity_theorem_1_1 :
    let f : HeisenbergGroup 1 → ℂ := fun p => (heatKernel 1 1 p : ℂ)
    MemLp f 2 volume ∧ ¬ (f =ᵐ[volume] 0) ∧
      ∀ {t t' C_t : ℝ}, 0 < t → 0 < t' → t' < t / 2 →
        ¬ (∀ p : HeisenbergGroup 1,
          ‖heisenbergConv f (fun q => (heatKernel 1 t q : ℂ)) p‖ ≤ C_t * heatKernel 1 t' p) := by
  intro f
  refine ⟨heatKernel_memLp one_pos one_pos, heatKernel_not_ae_zero one_pos one_pos, ?_⟩
  intro t t' C_t ht ht' htt' hbound
  have _ := ht
  exact heatKernel_not_ae_zero one_pos one_pos
    (theorem_1_1 one_pos ht' htt' (heatKernel_memLp one_pos one_pos) hbound)

/-- Non-vacuity witness for **Theorem 1.2** (`theorem_1_2`): `f := fun p => (heatKernel 1 1 p : ℂ)`
is measurable, `¬ (f =ᵐ[volume] 0)`, satisfies the exponential decay bound with $a = \pi/96 > 0$,
and has $\widehat{f}(\lambda) e^{(1/2) H(\lambda)}$ Hilbert–Schmidt for all $\lambda \ne 0$,
while `theorem_1_2` shows that no spectral weight $b > 1 / (2a)$ is possible. -/
theorem nonvacuity_theorem_1_2 :
    let f : HeisenbergGroup 1 → ℂ := fun p => (heatKernel 1 1 p : ℂ)
    AEStronglyMeasurable f volume ∧ ¬ (f =ᵐ[volume] 0) ∧
      (∃ C > 0, ∀ p : HeisenbergGroup 1,
        ‖f p‖ ≤ C * Real.exp (-(Real.pi / 96) * (heisenbergNormSq p.z + |p.s|))) ∧
      (∀ lam : ℝ, lam ≠ 0 →
        IsHilbertSchmidtExpWeighted 1 lam (1 / 2) (groupFourierTransform 1 f lam)) ∧
      (∀ b : ℝ, 0 < b → 1 / 2 < (Real.pi / 96) * b →
        ¬ ∀ lam : ℝ, lam ≠ 0 →
          IsHilbertSchmidtExpWeighted 1 lam b (groupFourierTransform 1 f lam)) := by
  intro f
  obtain ⟨C, hC, hbd⟩ := heatKernel_bound 1 one_pos
  have hf_meas : AEStronglyMeasurable f volume :=
    (Complex.continuous_ofReal.comp (continuous_heatKernel one_pos one_pos)).aestronglyMeasurable
  have hf_bd : ∀ p : HeisenbergGroup 1,
      ‖f p‖ ≤ C * Real.exp (-(Real.pi / 96) * (heisenbergNormSq p.z + |p.s|)) := by
    intro p
    rw [Complex.norm_real, Real.norm_eq_abs]
    have h1 := hbd one_pos p
    simpa only [div_one, one_zpow, mul_one] using h1
  refine ⟨hf_meas, heatKernel_not_ae_zero one_pos one_pos, ⟨C, hC, hf_bd⟩, ?_, ?_⟩
  · intro lam hlam
    have hgf : groupFourierTransform 1 f lam = expNegTHarmite 1 lam 1 := by
      rw [groupFourierTransform_eq_weylTransform_centralFourier
        (heatKernel_integrable one_pos one_pos) lam]
      have hcf : centralFourier f (lam : ℂ) = heatKernelCentral 1 1 lam := by
        ext1 z; exact centralFourier_heatKernel one_pos one_pos lam z
      rw [hcf, weylTransform_heatKernelCentral one_pos hlam]
    let v : (Fin 1 → ℕ) → L2Rn 1 := fun α =>
      (Real.exp (-(1 / 2 : ℝ) * ((2 * multiIndexLen α + 1 : ℕ) : ℝ) * |lam|) : ℂ) •
        hermiteFunLp 1 |lam| α
    have hlam_pos : 0 < |lam| := abs_pos.mpr hlam
    have hv_sum : Summable (fun α : Fin 1 → ℕ => ‖v α‖ ^ 2) := by
      let r : ℝ := Real.exp (-2 * |lam|)
      have hr0 : 0 ≤ r := (Real.exp_pos _).le
      have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (by linarith)
      have hgeom : Summable (fun k : ℕ => Real.exp (-|lam|) * r ^ k) :=
        (summable_geometric_of_lt_one hr0 hr1).mul_left _
      have heq_sum : (fun α : Fin 1 → ℕ => ‖v α‖ ^ 2) =
          (fun k : ℕ => Real.exp (-|lam|) * r ^ k) ∘ (fun α : Fin 1 → ℕ => α 0) := by
        ext α
        dsimp only [v, Function.comp_apply]
        have hnorm1 : ‖hermiteFunLp 1 |lam| α‖ = 1 :=
          (orthonormal_hermiteFunLp (abs_ne_zero.mpr hlam)).norm_eq_one α
        rw [norm_smul, hnorm1, mul_one, Complex.norm_real,
          Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_nat_mul]
        have hlen : multiIndexLen α = α 0 := by rw [multiIndexLen_def]; simp
        rw [hlen]
        dsimp only [r]
        rw [← Real.exp_nat_mul, ← Real.exp_add]
        congr 1
        push_cast
        ring
      rw [heq_sum]
      exact hgeom.comp_injective (fun α β (h : α 0 = β 0) => by ext i; fin_cases i; exact h)
    obtain ⟨T, hT_hs, hT_ev⟩ := isHilbertSchmidt_of_basis_summable hlam v hv_sum
    refine ⟨T, hT_hs, fun α => ?_⟩
    rw [hT_ev α, hgf, expNegTHarmite_hermiteFunLp hlam zero_le_one α, smul_smul,
      ← Complex.ofReal_mul, ← Real.exp_add]
    dsimp only [v]
    congr 3
    ring
  · intro b hb hab hs
    exact heatKernel_not_ae_zero one_pos one_pos (theorem_1_2 one_pos hf_meas (by positivity)
      hb hab hf_bd hs)

end Papers.thangavelu_hardys_theorem_heisenberg_group_2001

end
