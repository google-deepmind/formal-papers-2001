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

public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.Data.Matrix.Basic
public import Papers.thangavelu_hardys_theorem_heisenberg_group_2001.Defs

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linter.Style
import Papers.thangavelu_hardys_theorem_heisenberg_group_2001.HermiteFunctions

/-!
# Differential Operator Actions on $\mathbb{R}^n$ and Schwartz Integration by Parts

This module defines the genuine differential-operator actions used in Theorems 1.3 and 1.4:

* `LeftInvariantHomog2Op`: normal-form left-invariant homogeneous degree-2 differential operators
  $L = -\sum_{j,k=1}^{2n} a_{jk} Z_j Z_k + i \beta T$ on $H^n$.
* `dPiFunX`, `dPiFunY`, `dPiFunZ`, `dPiFunT`, `dPiFun`: the genuine infinitesimal Schrödinger
  action $d\pi_\lambda(L)$ on functions $\mathbb{R}^n \to \mathbb{C}$ (in particular on
  `SchwartzMap (Fin n → ℝ) ℂ`, the space of $C^\infty$ vectors of $\pi_\lambda$).
* `euclideanSecondOrderApply`: the genuine second-order differential operator
  $P(x, D)\varphi(x) = -\sum_{j,k} a_{jk}(x)\partial_{x_j}\partial_{x_k}\varphi(x) +
  \sum_j b_j(x)\partial_{x_j}\varphi(x) + c(x)\varphi(x)$ on $\mathbb{R}^n$.
* `hermiteFun1D_lowering`, `hermiteFun1D_ode`, `hermiteFun_harmonic_eq`: Hermite differential
  identities and Schwartz integration-by-parts lemmas for `follandSteinOp` and
  `linearCombPartialSublaplacianOp`.
-/

public section

noncomputable section

open MeasureTheory Complex Real Set Filter Topology
open scoped ENNReal InnerProductSpace ComplexInnerProductSpace

namespace Papers.thangavelu_hardys_theorem_heisenberg_group_2001

/-! ### 1. Left-Invariant Homogeneous Degree-2 Operators and $d\pi_\lambda$ on Functions -/

/-- A left-invariant differential operator on $H^n$ homogeneous of degree 2 with respect to the
non-isotropic dilations $\delta_r(z, s) = (rz, r^2 s)$, written in normal form
$$L = -\sum_{j, k = 1}^{2n} a_{jk} Z_j Z_k + i \beta T$$
where $Z_j = X_j$ ($1 \le j \le n$) and $Z_{n+j} = Y_j$ (`main.tex:151-165`, `main.tex:371-373`). -/
structure LeftInvariantHomog2Op (n : ℕ) where
  /-- Matrix of quadratic horizontal coefficients $(a_{jk})$. -/
  coeff : Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ
  /-- Central derivative coefficient $\beta$ for the $i \beta T$ term. -/
  centralCoeff : ℂ

/-- Pointwise differential action $d\pi_\lambda(X_j)\varphi(x) = i \lambda x_j \varphi(x)$. -/
@[expose]
def dPiFunX {n : ℕ} (lam : ℝ) (j : Fin n) (φ : (Fin n → ℝ) → ℂ) (x : Fin n → ℝ) : ℂ :=
  Complex.I * (lam : ℂ) * (x j : ℂ) * φ x

/-- Pointwise differential action $d\pi_\lambda(Y_j)\varphi(x) = \partial_{x_j} \varphi(x)$. -/
@[expose]
def dPiFunY {n : ℕ} (j : Fin n) (φ : (Fin n → ℝ) → ℂ) (x : Fin n → ℝ) : ℂ :=
  fderiv ℝ φ x (Pi.single j 1)

/-- Combined pointwise vector field $d\pi_\lambda(Z_k)$ ($Z_j = X_j$, $Z_{n+j} = Y_j$). -/
@[expose]
def dPiFunZ {n : ℕ} (lam : ℝ) (k : Fin (2 * n)) (φ : (Fin n → ℝ) → ℂ) (x : Fin n → ℝ) : ℂ :=
  if h : k.1 < n then dPiFunX lam ⟨k.1, h⟩ φ x
  else dPiFunY ⟨k.1 - n, by omega⟩ φ x

/-- Pointwise central derivative action $d\pi_\lambda(T)\varphi(x) = i \lambda \varphi(x)$. -/
@[expose]
def dPiFunT {n : ℕ} (lam : ℝ) (φ : (Fin n → ℝ) → ℂ) (x : Fin n → ℝ) : ℂ :=
  Complex.I * (lam : ℂ) * φ x

/-- Genuine differential action $d\pi_\lambda(L)\varphi$ on functions
$\varphi : \mathbb{R}^n \to \mathbb{C}$, defined by
$$d\pi_\lambda(L)\varphi = -\sum_{j,k=1}^{2n} a_{jk}\, d\pi_\lambda(Z_j)(d\pi_\lambda(Z_k)\varphi)
  + i\beta\, d\pi_\lambda(T)\varphi.$$ -/
@[expose]
def dPiFun {n : ℕ} (lam : ℝ) (L : LeftInvariantHomog2Op n) (φ : (Fin n → ℝ) → ℂ)
    (x : Fin n → ℝ) : ℂ :=
  -(∑ j : Fin (2 * n), ∑ k : Fin (2 * n),
      L.coeff j k * dPiFunZ lam j (dPiFunZ lam k φ) x) +
    Complex.I * L.centralCoeff * dPiFunT lam φ x

/-- Genuine second-order differential operator on $\mathbb{R}^n$:
$$P(x, D)\varphi(x) = -\sum_{j,k=1}^n a_{jk}(x) \partial_{x_j}\partial_{x_k}\varphi(x)
  + \sum_{j=1}^n b_j(x) \partial_{x_j}\varphi(x) + c(x)\varphi(x).$$ -/
@[expose]
def euclideanSecondOrderApply {n : ℕ}
    (principal : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (firstOrder : (Fin n → ℝ) → (Fin n → ℂ))
    (zeroOrder : (Fin n → ℝ) → ℂ)
    (φ : (Fin n → ℝ) → ℂ) (x : Fin n → ℝ) : ℂ :=
  -(∑ j : Fin n, ∑ k : Fin n,
      (principal x j k : ℂ) *
        fderiv ℝ (fun y => fderiv ℝ φ y (Pi.single k 1)) x (Pi.single j 1)) +
    (∑ j : Fin n, firstOrder x j * fderiv ℝ φ x (Pi.single j 1)) +
    zeroOrder x * φ x

/-! ### 2. Hermite Differential Identities -/

private lemma polynomial_derivative_hermite :
    ∀ k : ℕ, Polynomial.derivative (Polynomial.hermite (k + 1)) =
      ((k + 1 : ℕ) : ℤ) • Polynomial.hermite k
  | 0 => by simp [Polynomial.hermite_zero]
  | k + 1 => by
      have ih := polynomial_derivative_hermite k
      rw [Polynomial.hermite_succ (k + 1)]
      simp only [Polynomial.derivative_sub, Polynomial.derivative_mul, Polynomial.derivative_X,
        one_mul, ih, zsmul_eq_mul, Polynomial.derivative_intCast, zero_mul, zero_add]
      rw [Polynomial.hermite_succ k]
      push_cast
      ring

private lemma hermiteFun1D_hasDerivAt (k : ℕ) (x : ℝ) :
    HasDerivAt (hermiteFun1D k)
      ((Real.sqrt ((k.factorial : ℝ) * Real.sqrt Real.pi))⁻¹ *
        (Real.sqrt 2 * Polynomial.aeval (Real.sqrt 2 * x)
          (Polynomial.derivative (Polynomial.hermite k)) -
          x * Polynomial.aeval (Real.sqrt 2 * x) (Polynomial.hermite k)) *
        Real.exp (-(x ^ 2 / 2))) x := by
  let c : ℝ := (Real.sqrt ((k.factorial : ℝ) * Real.sqrt Real.pi))⁻¹
  let H : ℝ → ℝ := fun y => Polynomial.aeval (Real.sqrt 2 * y) (Polynomial.hermite k)
  have hd1 : HasDerivAt (fun y : ℝ => Real.sqrt 2 * y) (Real.sqrt 2) x := by
    simpa using (hasDerivAt_id x).const_mul (Real.sqrt 2)
  have hd2 : HasDerivAt (fun u : ℝ => Polynomial.aeval u (Polynomial.hermite k))
      (Polynomial.aeval (Real.sqrt 2 * x) (Polynomial.derivative (Polynomial.hermite k)))
      (Real.sqrt 2 * x) :=
    (Polynomial.hermite k).hasDerivAt_aeval (Real.sqrt 2 * x)
  have hH : HasDerivAt H
      (Real.sqrt 2 * Polynomial.aeval (Real.sqrt 2 * x)
        (Polynomial.derivative (Polynomial.hermite k))) x :=
    (hd2.comp x hd1).congr_deriv (mul_comm _ _)
  have hexp : HasDerivAt (fun y : ℝ => Real.exp (-(y ^ 2 / 2)))
      (-x * Real.exp (-(x ^ 2 / 2))) x := by
    have hpoly : HasDerivAt (fun y : ℝ => -(y ^ 2 / 2)) (-x) x := by
      have h1 := ((hasDerivAt_pow 2 x).div_const 2).neg
      exact h1.congr_deriv (by ring)
    exact hpoly.exp.congr_deriv (by ring)
  have hf : hermiteFun1D k = fun y => c * (H y * Real.exp (-(y ^ 2 / 2))) := by
    ext y; rw [hermiteFun1D_def]; ring
  rw [hf]
  exact ((hH.mul hexp).const_mul c).congr_deriv (by dsimp only [c, H]; ring)

lemma hermiteFun1D_differentiable (k : ℕ) : Differentiable ℝ (hermiteFun1D k) :=
  fun x => (hermiteFun1D_hasDerivAt k x).differentiableAt

/-- Lowering identity for 1D normalized Hermite functions:
$x \Phi_k(x) + \Phi_k'(x) = \sqrt{2k}\,\Phi_{k-1}(x)$. -/
lemma hermiteFun1D_lowering (k : ℕ) (x : ℝ) :
    x * hermiteFun1D k x + deriv (hermiteFun1D k) x =
      Real.sqrt (2 * (k : ℝ)) * hermiteFun1D (k - 1) x := by
  cases k with
  | zero =>
    rw [(hermiteFun1D_hasDerivAt 0 x).deriv]
    simp only [Nat.cast_zero, mul_zero, Real.sqrt_zero, zero_mul, Polynomial.hermite_zero,
      Polynomial.derivative_one, map_zero, zero_sub, map_one, mul_one, hermiteFun1D_def,
      Nat.factorial_zero, Nat.cast_one, one_mul]
    ring
  | succ k =>
    rw [(hermiteFun1D_hasDerivAt (k + 1) x).deriv, polynomial_derivative_hermite k]
    simp only [Nat.add_sub_cancel, hermiteFun1D_def, zsmul_eq_mul, map_mul]
    have hae_nat : Polynomial.aeval (Real.sqrt 2 * x)
        ((((k + 1 : ℕ) : ℤ) : Polynomial ℤ)) = (k : ℝ) + 1 := by
      simp
    rw [hae_nat]
    have hfac : ((k + 1).factorial : ℝ) * Real.sqrt Real.pi =
        (k + 1 : ℝ) * ((k.factorial : ℝ) * Real.sqrt Real.pi) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hsq : Real.sqrt (((k + 1).factorial : ℝ) * Real.sqrt Real.pi) =
        Real.sqrt (k + 1 : ℝ) * Real.sqrt ((k.factorial : ℝ) * Real.sqrt Real.pi) := by
      rw [hfac, Real.sqrt_mul (by positivity)]
    have hk1 : (0 : ℝ) < Real.sqrt (k + 1 : ℝ) := Real.sqrt_pos.mpr (by positivity)
    rw [hsq]
    have hinv : (Real.sqrt (k + 1 : ℝ) * Real.sqrt ((k.factorial : ℝ) * Real.sqrt Real.pi))⁻¹ *
        ((k : ℝ) + 1) =
        Real.sqrt (k + 1 : ℝ) * (Real.sqrt ((k.factorial : ℝ) * Real.sqrt Real.pi))⁻¹ := by
      have hsq1 : Real.sqrt (k + 1 : ℝ) * Real.sqrt (k + 1 : ℝ) = (k : ℝ) + 1 :=
        Real.mul_self_sqrt (by positivity)
      calc (Real.sqrt (k + 1 : ℝ) * Real.sqrt ((k.factorial : ℝ) * Real.sqrt Real.pi))⁻¹ *
            ((k : ℝ) + 1)
          = (Real.sqrt (k + 1 : ℝ))⁻¹ * (Real.sqrt ((k.factorial : ℝ) * Real.sqrt Real.pi))⁻¹ *
              (Real.sqrt (k + 1 : ℝ) * Real.sqrt (k + 1 : ℝ)) := by rw [mul_inv, hsq1]
        _ = (Real.sqrt (k + 1 : ℝ) * (Real.sqrt (k + 1 : ℝ))⁻¹) *
              Real.sqrt (k + 1 : ℝ) * (Real.sqrt ((k.factorial : ℝ) * Real.sqrt Real.pi))⁻¹ := by
            ring
        _ = _ := by rw [mul_inv_cancel₀ hk1.ne', one_mul]
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    calc x * ((Real.sqrt (k + 1 : ℝ) * Real.sqrt ((k.factorial : ℝ) * Real.sqrt Real.pi))⁻¹ *
            Polynomial.aeval (Real.sqrt 2 * x) (Polynomial.hermite (k + 1)) *
            Real.exp (-(x ^ 2 / 2))) +
          (Real.sqrt (k + 1 : ℝ) * Real.sqrt ((k.factorial : ℝ) * Real.sqrt Real.pi))⁻¹ *
            (Real.sqrt 2 * (((k : ℝ) + 1) *
              Polynomial.aeval (Real.sqrt 2 * x) (Polynomial.hermite k)) -
              x * Polynomial.aeval (Real.sqrt 2 * x) (Polynomial.hermite (k + 1))) *
            Real.exp (-(x ^ 2 / 2))
        = Real.sqrt 2 *
            ((Real.sqrt (k + 1 : ℝ) * Real.sqrt ((k.factorial : ℝ) * Real.sqrt Real.pi))⁻¹ *
              ((k : ℝ) + 1)) *
            Polynomial.aeval (Real.sqrt 2 * x) (Polynomial.hermite k) *
            Real.exp (-(x ^ 2 / 2)) := by ring
      _ = Real.sqrt 2 * Real.sqrt ((k : ℝ) + 1) *
            ((Real.sqrt ((k.factorial : ℝ) * Real.sqrt Real.pi))⁻¹ *
              Polynomial.aeval (Real.sqrt 2 * x) (Polynomial.hermite k) *
              Real.exp (-(x ^ 2 / 2))) := by rw [hinv]; ring
      _ = Real.sqrt 2 * Real.sqrt ((k + 1 : ℕ) : ℝ) *
            ((Real.sqrt ((k.factorial : ℝ) * Real.sqrt Real.pi))⁻¹ *
              Polynomial.aeval (Real.sqrt 2 * x) (Polynomial.hermite k) *
              Real.exp (-(x ^ 2 / 2))) := by push_cast; rfl

lemma hermiteFun1D_deriv_eq (k : ℕ) (x : ℝ) :
    deriv (hermiteFun1D k) x =
      (Real.sqrt (2 * (k : ℝ)) * hermiteFun1D (k - 1) x -
        Real.sqrt (2 * (k + 1 : ℝ)) * hermiteFun1D (k + 1) x) / 2 := by
  have h1 := hermiteFun1D_raising k x
  have h2 := hermiteFun1D_lowering k x
  linarith

lemma hermiteFun1D_mul_x_eq (k : ℕ) (x : ℝ) :
    x * hermiteFun1D k x =
      (Real.sqrt (2 * (k : ℝ)) * hermiteFun1D (k - 1) x +
        Real.sqrt (2 * (k + 1 : ℝ)) * hermiteFun1D (k + 1) x) / 2 := by
  have h1 := hermiteFun1D_raising k x
  have h2 := hermiteFun1D_lowering k x
  linarith

lemma hermiteFun1D_deriv_differentiable (k : ℕ) :
    Differentiable ℝ (deriv (hermiteFun1D k)) := by
  have heq : deriv (hermiteFun1D k) = fun x =>
      (Real.sqrt (2 * (k : ℝ)) * hermiteFun1D (k - 1) x -
        Real.sqrt (2 * (k + 1 : ℝ)) * hermiteFun1D (k + 1) x) / 2 :=
    funext (hermiteFun1D_deriv_eq k)
  rw [heq]
  exact (((hermiteFun1D_differentiable (k - 1)).const_mul _).sub
    ((hermiteFun1D_differentiable (k + 1)).const_mul _)).div_const 2

/-- One-dimensional Hermite harmonic oscillator differential equation:
$-\Phi_k''(x) + x^2 \Phi_k(x) = (2k + 1)\Phi_k(x)$. -/
lemma hermiteFun1D_ode (k : ℕ) (x : ℝ) :
    -(deriv (deriv (hermiteFun1D k)) x) + x ^ 2 * hermiteFun1D k x =
      ((2 * k + 1 : ℕ) : ℝ) * hermiteFun1D k x := by
  have hderiv_diff : deriv (fun y => y * hermiteFun1D k y - deriv (hermiteFun1D k) y) x =
      hermiteFun1D k x + x * deriv (hermiteFun1D k) x - deriv (deriv (hermiteFun1D k)) x := by
    have h1 : HasDerivAt (fun y : ℝ => y * hermiteFun1D k y)
        (1 * hermiteFun1D k x + x * deriv (hermiteFun1D k) x) x :=
      (hasDerivAt_id x).mul (hermiteFun1D_differentiable k x).hasDerivAt
    have h2 : HasDerivAt (deriv (hermiteFun1D k)) (deriv (deriv (hermiteFun1D k)) x) x :=
      (hermiteFun1D_deriv_differentiable k x).hasDerivAt
    exact (h1.sub h2).deriv.trans (by ring)
  have hderiv_raise : deriv (fun y => y * hermiteFun1D k y - deriv (hermiteFun1D k) y) x =
      Real.sqrt (2 * (k + 1 : ℝ)) * deriv (hermiteFun1D (k + 1)) x := by
    have heq : (fun y => y * hermiteFun1D k y - deriv (hermiteFun1D k) y) =
        fun y => Real.sqrt (2 * (k + 1 : ℝ)) * hermiteFun1D (k + 1) y :=
      funext (hermiteFun1D_raising k)
    rw [heq, deriv_const_mul _ (hermiteFun1D_differentiable (k + 1) x)]
  have hlow := hermiteFun1D_lowering (k + 1) x
  simp only [Nat.add_sub_cancel] at hlow
  have hraise := hermiteFun1D_raising k x
  have hxraise : x ^ 2 * hermiteFun1D k x - x * deriv (hermiteFun1D k) x =
      Real.sqrt (2 * (k + 1 : ℝ)) * (x * hermiteFun1D (k + 1) x) := by
    calc x ^ 2 * hermiteFun1D k x - x * deriv (hermiteFun1D k) x
        = x * (x * hermiteFun1D k x - deriv (hermiteFun1D k) x) := by ring
      _ = x * (Real.sqrt (2 * (k + 1 : ℝ)) * hermiteFun1D (k + 1) x) := by rw [hraise]
      _ = _ := by ring
  have hsq : Real.sqrt (2 * (k + 1 : ℝ)) * Real.sqrt (2 * ((k + 1 : ℕ) : ℝ)) =
      2 * ((k : ℝ) + 1) := by
    push_cast
    exact Real.mul_self_sqrt (by positivity)
  have hcalc : -(deriv (deriv (hermiteFun1D k)) x) + x ^ 2 * hermiteFun1D k x =
      (Real.sqrt (2 * (k + 1 : ℝ)) *
        (x * hermiteFun1D (k + 1) x + deriv (hermiteFun1D (k + 1)) x)) -
        hermiteFun1D k x := by
    linarith [hxraise, hderiv_diff, hderiv_raise]
  rw [hcalc, hlow, ← mul_assoc, hsq]
  push_cast
  ring

private lemma hermiteFunScaled_update_eq {n : ℕ} (lam : ℝ) (α : Fin n → ℕ) (x : Fin n → ℝ)
    (j : Fin n) (t : ℝ) :
    hermiteFunScaled n lam α (Function.update x j t) =
      ((Real.sqrt (Real.sqrt |lam|)) ^ n *
        ∏ i ∈ Finset.univ.erase j, hermiteFun1D (α i) (Real.sqrt |lam| * x i)) *
        hermiteFun1D (α j) (Real.sqrt |lam| * t) := by
  rw [hermiteFunScaled_def, hermiteFun_def,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
  simp only [Function.update_self]
  have hprod : (∏ i ∈ Finset.univ.erase j,
      hermiteFun1D (α i) (Real.sqrt |lam| * Function.update x j t i)) =
      ∏ i ∈ Finset.univ.erase j, hermiteFun1D (α i) (Real.sqrt |lam| * x i) := by
    refine Finset.prod_congr rfl fun i hi => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  rw [hprod]
  ring

private lemma differentiable_finset_prod {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} (s : Finset ι) {f : ι → E → ℝ} (hf : ∀ i ∈ s, Differentiable ℝ (f i)) :
    Differentiable ℝ (fun x => ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [differentiable_const]
  | insert a s ha ih =>
    have heq : (fun x => ∏ i ∈ insert a s, f i x) =
        fun x => f a x * ∏ i ∈ s, f i x := by
      ext x; rw [Finset.prod_insert ha]
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma differentiable_hermiteFunScaled_ofReal {n : ℕ} (lam : ℝ) (α : Fin n → ℕ) :
    Differentiable ℝ (fun x : Fin n → ℝ => (hermiteFunScaled n lam α x : ℂ)) := by
  refine Complex.ofRealCLM.differentiable.comp ?_
  have heq : hermiteFunScaled n lam α = fun x =>
      (Real.sqrt (Real.sqrt |lam|)) ^ n *
        ∏ j : Fin n, hermiteFun1D (α j) (Real.sqrt |lam| * x j) := by
    ext x
    rw [hermiteFunScaled_def, hermiteFun_def]
  change Differentiable ℝ (hermiteFunScaled n lam α)
  rw [heq]
  refine Differentiable.const_mul ?_ _
  refine differentiable_finset_prod Finset.univ fun j _ => ?_
  exact (hermiteFun1D_differentiable (α j)).comp
    ((differentiable_apply j).const_mul (Real.sqrt |lam|))

private lemma fderiv_apply_pi_single_eq_deriv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {n : ℕ} (f : (Fin n → ℝ) → F) (j : Fin n) (x : Fin n → ℝ)
    (hf : DifferentiableAt ℝ f x) :
    fderiv ℝ f x (Pi.single j 1) = deriv (fun t : ℝ => f (Function.update x j t)) (x j) := by
  have hupd : (fun t : ℝ => Function.update x j t) =
      fun t : ℝ => x + (t - x j) • (Pi.single j (1 : ℝ) : Fin n → ℝ) := by
    ext t i
    by_cases hi : i = j
    · subst hi; simp
    · simp [hi]
  have hg : HasDerivAt (fun t : ℝ => Function.update x j t)
      (Pi.single j (1 : ℝ) : Fin n → ℝ) (x j) := by
    rw [hupd]
    have h1 : HasDerivAt (fun t : ℝ => t - x j) 1 (x j) := (hasDerivAt_id (x j)).sub_const (x j)
    have h2 : HasDerivAt (fun t : ℝ => (t - x j) • (Pi.single j (1 : ℝ) : Fin n → ℝ))
        ((1 : ℝ) • (Pi.single j (1 : ℝ) : Fin n → ℝ)) (x j) :=
      h1.smul_const (Pi.single j (1 : ℝ) : Fin n → ℝ)
    simpa only [one_smul] using h2.const_add x
  have hf' : HasFDerivAt f (fderiv ℝ f x) (Function.update x j (x j)) := by
    rw [Function.update_eq_self]
    exact hf.hasFDerivAt
  have hc : HasDerivAt (fun t : ℝ => f (Function.update x j t))
      (fderiv ℝ f x (Pi.single j 1)) (x j) :=
    hf'.comp_hasDerivAt (x j) hg
  exact hc.deriv.symm

private lemma deriv_hermiteFun1D_scaled (c : ℂ) (a : ℝ) (k : ℕ) (t : ℝ) :
    deriv (fun y : ℝ => c * (hermiteFun1D k (a * y) : ℂ)) t =
      c * ((a * deriv (hermiteFun1D k) (a * t) : ℝ) : ℂ) := by
  have hd : HasDerivAt (fun y : ℝ => hermiteFun1D k (a * y))
      (deriv (hermiteFun1D k) (a * t) * a) t := by
    have h1 : HasDerivAt (fun y : ℝ => a * y) a t := by
      simpa using (hasDerivAt_id t).const_mul a
    exact (hermiteFun1D_differentiable k (a * t)).hasDerivAt.comp t h1
  have hdc : HasDerivAt (fun y : ℝ => c * (hermiteFun1D k (a * y) : ℂ))
      (c * ((deriv (hermiteFun1D k) (a * t) * a : ℝ) : ℂ)) t :=
    (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hd).const_mul c
  rw [hdc.deriv]
  ring_nf

private lemma fderiv_hermiteFunScaled_eq {n : ℕ} (lam : ℝ) (α : Fin n → ℕ) (j : Fin n)
    (x : Fin n → ℝ) :
    fderiv ℝ (fun y : Fin n → ℝ => (hermiteFunScaled n lam α y : ℂ)) x (Pi.single j 1) =
      (((Real.sqrt (Real.sqrt |lam|)) ^ n *
          (∏ i ∈ Finset.univ.erase j, hermiteFun1D (α i) (Real.sqrt |lam| * x i)) *
          (Real.sqrt |lam| * deriv (hermiteFun1D (α j)) (Real.sqrt |lam| * x j)) : ℝ) : ℂ) := by
  rw [fderiv_apply_pi_single_eq_deriv _ j x (differentiable_hermiteFunScaled_ofReal lam α x)]
  have heq : (fun t : ℝ => (hermiteFunScaled n lam α (Function.update x j t) : ℂ)) =
      fun t : ℝ =>
        ((((Real.sqrt (Real.sqrt |lam|)) ^ n *
            ∏ i ∈ Finset.univ.erase j, hermiteFun1D (α i) (Real.sqrt |lam| * x i) : ℝ) : ℂ) *
          (hermiteFun1D (α j) (Real.sqrt |lam| * t) : ℂ)) := by
    ext t
    rw [hermiteFunScaled_update_eq]
    push_cast
    rfl
  rw [heq, deriv_hermiteFun1D_scaled]
  push_cast
  ring

private lemma differentiable_fderiv_hermiteFunScaled {n : ℕ} (lam : ℝ) (α : Fin n → ℕ)
    (j : Fin n) :
    Differentiable ℝ (fun y : Fin n → ℝ =>
      fderiv ℝ (fun z : Fin n → ℝ => (hermiteFunScaled n lam α z : ℂ)) y (Pi.single j 1)) := by
  have heq : (fun y : Fin n → ℝ =>
      fderiv ℝ (fun z : Fin n → ℝ => (hermiteFunScaled n lam α z : ℂ)) y (Pi.single j 1)) =
      fun y : Fin n → ℝ =>
        (((Real.sqrt (Real.sqrt |lam|)) ^ n * Real.sqrt |lam| : ℝ) : ℂ) *
          (((∏ i ∈ Finset.univ.erase j, hermiteFun1D (α i) (Real.sqrt |lam| * y i)) *
            deriv (hermiteFun1D (α j)) (Real.sqrt |lam| * y j) : ℝ) : ℂ) := by
    ext y
    rw [fderiv_hermiteFunScaled_eq]
    push_cast
    ring
  rw [heq]
  refine (Complex.ofRealCLM.differentiable.comp ?_).const_mul _
  refine (differentiable_finset_prod _ fun i _ => ?_).mul ?_
  · exact (hermiteFun1D_differentiable (α i)).comp
      ((differentiable_apply i).const_mul (Real.sqrt |lam|))
  · exact (hermiteFun1D_deriv_differentiable (α j)).comp
      ((differentiable_apply j).const_mul (Real.sqrt |lam|))

private lemma second_fderiv_diag_hermiteFunScaled {n : ℕ} (lam : ℝ) (α : Fin n → ℕ)
    (j : Fin n) (x : Fin n → ℝ) :
    fderiv ℝ (fun y => fderiv ℝ (fun z => (hermiteFunScaled n lam α z : ℂ)) y (Pi.single j 1))
        x (Pi.single j 1) =
      (((Real.sqrt (Real.sqrt |lam|)) ^ n *
          (∏ i ∈ Finset.univ.erase j, hermiteFun1D (α i) (Real.sqrt |lam| * x i)) *
          (|lam| * deriv (deriv (hermiteFun1D (α j))) (Real.sqrt |lam| * x j)) : ℝ) : ℂ) := by
  rw [fderiv_apply_pi_single_eq_deriv _ j x (differentiable_fderiv_hermiteFunScaled lam α j x)]
  let C : ℝ := (Real.sqrt (Real.sqrt |lam|)) ^ n *
    ∏ i ∈ Finset.univ.erase j, hermiteFun1D (α i) (Real.sqrt |lam| * x i)
  have heq : (fun t : ℝ =>
      fderiv ℝ (fun z => (hermiteFunScaled n lam α z : ℂ))
        (Function.update x j t) (Pi.single j 1)) =
      fun t : ℝ => ((C * Real.sqrt |lam| : ℝ) : ℂ) *
        ((deriv (hermiteFun1D (α j)) (Real.sqrt |lam| * t) : ℝ) : ℂ) := by
    ext t
    rw [fderiv_hermiteFunScaled_eq, Function.update_self]
    have hprod : (∏ i ∈ Finset.univ.erase j,
        hermiteFun1D (α i) (Real.sqrt |lam| * Function.update x j t i)) =
        ∏ i ∈ Finset.univ.erase j, hermiteFun1D (α i) (Real.sqrt |lam| * x i) := by
      refine Finset.prod_congr rfl fun i hi => ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
    rw [hprod]
    dsimp only [C]
    push_cast
    ring
  rw [heq]
  have hd : HasDerivAt (fun t : ℝ => deriv (hermiteFun1D (α j)) (Real.sqrt |lam| * t))
      (deriv (deriv (hermiteFun1D (α j))) (Real.sqrt |lam| * x j) * Real.sqrt |lam|) (x j) := by
    have h1 : HasDerivAt (fun t : ℝ => Real.sqrt |lam| * t) (Real.sqrt |lam|) (x j) := by
      simpa using (hasDerivAt_id (x j)).const_mul (Real.sqrt |lam|)
    exact (hermiteFun1D_deriv_differentiable (α j) (Real.sqrt |lam| * x j)).hasDerivAt.comp
      (x j) h1
  have hdc : HasDerivAt
      (fun t : ℝ => ((C * Real.sqrt |lam| : ℝ) : ℂ) *
        ((deriv (hermiteFun1D (α j)) (Real.sqrt |lam| * t) : ℝ) : ℂ))
      (((C * Real.sqrt |lam| : ℝ) : ℂ) *
        ((deriv (deriv (hermiteFun1D (α j))) (Real.sqrt |lam| * x j) * Real.sqrt |lam| : ℝ) : ℂ))
      (x j) :=
    (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt (x j) hd).const_mul _
  rw [hdc.deriv]
  have hsq : Real.sqrt |lam| * Real.sqrt |lam| = |lam| := Real.mul_self_sqrt (abs_nonneg _)
  have hre : (C * Real.sqrt |lam|) *
      (deriv (deriv (hermiteFun1D (α j))) (Real.sqrt |lam| * x j) * Real.sqrt |lam|) =
      C * (|lam| * deriv (deriv (hermiteFun1D (α j))) (Real.sqrt |lam| * x j)) := by
    calc (C * Real.sqrt |lam|) *
          (deriv (deriv (hermiteFun1D (α j))) (Real.sqrt |lam| * x j) * Real.sqrt |lam|)
        = C * ((Real.sqrt |lam| * Real.sqrt |lam|) *
            deriv (deriv (hermiteFun1D (α j))) (Real.sqrt |lam| * x j)) := by ring
      _ = C * (|lam| * deriv (deriv (hermiteFun1D (α j))) (Real.sqrt |lam| * x j)) := by rw [hsq]
  rw [← Complex.ofReal_mul, hre]

/-- The harmonic oscillator eigenvalue differential equation for rescaled Hermite functions:
$-\Delta \Phi_\alpha^{|\lambda|}(x) + \lambda^2 |x|^2 \Phi_\alpha^{|\lambda|}(x)
= (2|\alpha| + n)|\lambda| \Phi_\alpha^{|\lambda|}(x)$. -/
lemma hermiteFunScaled_harmonic_eq {n : ℕ} (lam : ℝ) (α : Fin n → ℕ) (x : Fin n → ℝ) :
    -(∑ j : Fin n,
        fderiv ℝ (fun y => fderiv ℝ (fun z => (hermiteFunScaled n lam α z : ℂ)) y (Pi.single j 1))
          x (Pi.single j 1)) +
      ((lam ^ 2 * ∑ j : Fin n, (x j) ^ 2 : ℝ) : ℂ) * (hermiteFunScaled n lam α x : ℂ) =
      ((((2 * multiIndexLen α + n : ℕ) : ℝ) * |lam| : ℝ) : ℂ) *
        (hermiteFunScaled n lam α x : ℂ) := by
  have hterm (j : Fin n) :
      -(fderiv ℝ (fun y => fderiv ℝ (fun z => (hermiteFunScaled n lam α z : ℂ)) y (Pi.single j 1))
          x (Pi.single j 1)) +
        ((lam ^ 2 * (x j) ^ 2 : ℝ) : ℂ) * (hermiteFunScaled n lam α x : ℂ) =
        ((((2 * α j + 1 : ℕ) : ℝ) * |lam| : ℝ) : ℂ) * (hermiteFunScaled n lam α x : ℂ) := by
    rw [second_fderiv_diag_hermiteFunScaled]
    have hode := hermiteFun1D_ode (α j) (Real.sqrt |lam| * x j)
    have hlam_sq : lam ^ 2 * (x j) ^ 2 = |lam| * (Real.sqrt |lam| * x j) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (abs_nonneg _), ← sq_abs]; ring
    have hupd : hermiteFunScaled n lam α x =
        ((Real.sqrt (Real.sqrt |lam|)) ^ n *
          ∏ i ∈ Finset.univ.erase j, hermiteFun1D (α i) (Real.sqrt |lam| * x i)) *
          hermiteFun1D (α j) (Real.sqrt |lam| * x j) := by
      simpa only [Function.update_eq_self] using hermiteFunScaled_update_eq lam α x j (x j)
    rw [hupd, hlam_sq]
    let C : ℝ := (Real.sqrt (Real.sqrt |lam|)) ^ n *
      ∏ i ∈ Finset.univ.erase j, hermiteFun1D (α i) (Real.sqrt |lam| * x i)
    change -((C * (|lam| * deriv (deriv (hermiteFun1D (α j))) (Real.sqrt |lam| * x j)) : ℝ) : ℂ) +
        ((|lam| * (Real.sqrt |lam| * x j) ^ 2 : ℝ) : ℂ) *
          ((C * hermiteFun1D (α j) (Real.sqrt |lam| * x j) : ℝ) : ℂ) =
      ((((2 * α j + 1 : ℕ) : ℝ) * |lam| : ℝ) : ℂ) *
        ((C * hermiteFun1D (α j) (Real.sqrt |lam| * x j) : ℝ) : ℂ)
    rw [← Complex.ofReal_mul, ← Complex.ofReal_neg, ← Complex.ofReal_add, ← Complex.ofReal_mul]
    congr 1
    calc -(C * (|lam| * deriv (deriv (hermiteFun1D (α j))) (Real.sqrt |lam| * x j))) +
          |lam| * (Real.sqrt |lam| * x j) ^ 2 * (C * hermiteFun1D (α j) (Real.sqrt |lam| * x j))
        = C * |lam| * (-(deriv (deriv (hermiteFun1D (α j))) (Real.sqrt |lam| * x j)) +
            (Real.sqrt |lam| * x j) ^ 2 * hermiteFun1D (α j) (Real.sqrt |lam| * x j)) := by ring
      _ = C * |lam| * (((2 * α j + 1 : ℕ) : ℝ) * hermiteFun1D (α j) (Real.sqrt |lam| * x j)) := by
          rw [hode]
      _ = ((2 * α j + 1 : ℕ) : ℝ) * |lam| * (C * hermiteFun1D (α j) (Real.sqrt |lam| * x j)) := by
          ring
  have hsum_split :
      -(∑ j : Fin n,
          fderiv ℝ (fun y => fderiv ℝ (fun z => (hermiteFunScaled n lam α z : ℂ)) y (Pi.single j 1))
            x (Pi.single j 1)) +
        ((lam ^ 2 * ∑ j : Fin n, (x j) ^ 2 : ℝ) : ℂ) * (hermiteFunScaled n lam α x : ℂ) =
      ∑ j : Fin n,
        (-(fderiv ℝ (fun y => fderiv ℝ (fun z => (hermiteFunScaled n lam α z : ℂ)) y
            (Pi.single j 1)) x (Pi.single j 1)) +
          ((lam ^ 2 * (x j) ^ 2 : ℝ) : ℂ) * (hermiteFunScaled n lam α x : ℂ)) := by
    simp only [Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
    congr 1
    push_cast
    rw [Finset.mul_sum, Finset.sum_mul]
  rw [hsum_split]
  calc ∑ j : Fin n,
          (-(fderiv ℝ (fun y => fderiv ℝ (fun z => (hermiteFunScaled n lam α z : ℂ)) y
              (Pi.single j 1)) x (Pi.single j 1)) +
            ((lam ^ 2 * (x j) ^ 2 : ℝ) : ℂ) * (hermiteFunScaled n lam α x : ℂ))
      = ∑ j : Fin n, ((((2 * α j + 1 : ℕ) : ℝ) * |lam| : ℝ) : ℂ) *
          (hermiteFunScaled n lam α x : ℂ) := Finset.sum_congr rfl fun j _ => hterm j
    _ = ((((2 * multiIndexLen α + n : ℕ) : ℝ) * |lam| : ℝ) : ℂ) *
          (hermiteFunScaled n lam α x : ℂ) := by
        rw [← Finset.sum_mul]
        congr 1
        rw [multiIndexLen_def]
        push_cast
        simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
          ← Finset.mul_sum, ← Finset.sum_mul]
        ring

/-- Normalized Hermite eigenfunction identity for the Euclidean harmonic oscillator
$H = -\Delta + |x|^2$:
`euclideanSecondOrderApply (fun _ => 1) (fun _ => 0) (fun y => ∑ j, y j ^ 2) (hermiteFun n α) x
= (2 * |α| + n) * hermiteFun n α x`. -/
lemma hermiteFun_harmonic_eq {n : ℕ} (α : Fin n → ℕ) (x : Fin n → ℝ) :
    euclideanSecondOrderApply (fun _ => 1) (fun _ => 0)
        (fun y => ((∑ j : Fin n, (y j) ^ 2 : ℝ) : ℂ))
        (fun y => (hermiteFun n α y : ℂ)) x =
      ((2 * multiIndexLen α + n : ℕ) : ℂ) * (hermiteFun n α x : ℂ) := by
  have h := hermiteFunScaled_harmonic_eq 1 α x
  simp only [one_pow, one_mul, abs_one, mul_one, hermiteFunScaled_one] at h
  simp only [euclideanSecondOrderApply, Matrix.one_apply, apply_ite Complex.ofReal,
    Complex.ofReal_one, Complex.ofReal_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte, Pi.zero_apply, Finset.sum_const_zero, add_zero]
  push_cast at h ⊢
  exact h

/-! ### 3. Schwartz-Space Integration by Parts and Injectivity of $d\pi_\lambda$ -/

private lemma integrable_hermiteFun1D_scaled {a : ℝ} (ha : a ≠ 0) (k : ℕ) :
    Integrable (fun t : ℝ => hermiteFun1D k (a * t)) volume :=
  (integrable_hermiteFun1D k).comp_mul_left' ha

private lemma integrable_deriv_hermiteFun1D_scaled {a : ℝ} (ha : a ≠ 0) (k : ℕ) :
    Integrable (fun t : ℝ => deriv (hermiteFun1D k) (a * t)) volume := by
  have heq : (fun t : ℝ => deriv (hermiteFun1D k) (a * t)) =
      fun t => (Real.sqrt (2 * (k : ℝ)) * hermiteFun1D (k - 1) (a * t) -
        Real.sqrt (2 * (k + 1 : ℝ)) * hermiteFun1D (k + 1) (a * t)) / 2 := by
    ext t; exact hermiteFun1D_deriv_eq k (a * t)
  rw [heq]
  exact (((integrable_hermiteFun1D_scaled ha (k - 1)).const_mul _).sub
    ((integrable_hermiteFun1D_scaled ha (k + 1)).const_mul _)).div_const 2

private lemma integrable_deriv_deriv_hermiteFun1D_scaled {a : ℝ} (ha : a ≠ 0) (k : ℕ) :
    Integrable (fun t : ℝ => deriv (deriv (hermiteFun1D k)) (a * t)) volume := by
  have heq : (fun t : ℝ => deriv (deriv (hermiteFun1D k)) (a * t)) =
      fun t => (Real.sqrt (2 * (k : ℝ)) * deriv (hermiteFun1D (k - 1)) (a * t) -
        Real.sqrt (2 * (k + 1 : ℝ)) * deriv (hermiteFun1D (k + 1)) (a * t)) / 2 := by
    ext t
    have h1 : deriv (hermiteFun1D k) = fun y =>
        (Real.sqrt (2 * (k : ℝ)) * hermiteFun1D (k - 1) y -
          Real.sqrt (2 * (k + 1 : ℝ)) * hermiteFun1D (k + 1) y) / 2 :=
      funext (hermiteFun1D_deriv_eq k)
    rw [h1]
    have hd1 : HasDerivAt (fun y => Real.sqrt (2 * (k : ℝ)) * hermiteFun1D (k - 1) y)
        (Real.sqrt (2 * (k : ℝ)) * deriv (hermiteFun1D (k - 1)) (a * t)) (a * t) :=
      ((hermiteFun1D_differentiable (k - 1) (a * t)).hasDerivAt).const_mul _
    have hd2 : HasDerivAt (fun y => Real.sqrt (2 * (k + 1 : ℝ)) * hermiteFun1D (k + 1) y)
        (Real.sqrt (2 * (k + 1 : ℝ)) * deriv (hermiteFun1D (k + 1)) (a * t)) (a * t) :=
      ((hermiteFun1D_differentiable (k + 1) (a * t)).hasDerivAt).const_mul _
    exact ((hd1.sub hd2).div_const 2).deriv
  rw [heq]
  exact (((integrable_deriv_hermiteFun1D_scaled ha (k - 1)).const_mul _).sub
    ((integrable_deriv_hermiteFun1D_scaled ha (k + 1)).const_mul _)).div_const 2

private lemma schwartz_deriv_bounds {n : ℕ} (φ : SchwartzMap (Fin n → ℝ) ℂ) :
    ∃ C0 C1 C2 : ℝ,
      (∀ x : Fin n → ℝ, ‖φ x‖ ≤ C0) ∧
      (∀ (j : Fin n) (x : Fin n → ℝ), ‖fderiv ℝ φ x (Pi.single j 1)‖ ≤ C1) ∧
      (∀ (j : Fin n) (x : Fin n → ℝ),
        ‖fderiv ℝ (fun y => fderiv ℝ φ y (Pi.single j 1)) x (Pi.single j 1)‖ ≤ C2) := by
  have hnorm_single (j : Fin n) : ‖(Pi.single j (1 : ℝ) : Fin n → ℝ)‖ ≤ 1 := by
    rw [pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    by_cases hi : i = j
    · subst hi; simp
    · simp [hi]
  obtain ⟨C0, _, hC0⟩ := φ.decay 0 0
  let D1 : SchwartzMap (Fin n → ℝ) ((Fin n → ℝ) →L[ℝ] ℂ) := SchwartzMap.fderivCLM ℂ _ _ φ
  obtain ⟨C1, _, hC1⟩ := D1.decay 0 0
  have hC1' (j : Fin n) (x : Fin n → ℝ) : ‖fderiv ℝ φ x (Pi.single j 1)‖ ≤ C1 := by
    have h1 := hC1 x
    rw [pow_zero, one_mul, norm_iteratedFDeriv_zero] at h1
    change ‖D1 x (Pi.single j (1 : ℝ))‖ ≤ C1
    calc ‖D1 x (Pi.single j (1 : ℝ))‖
        ≤ ‖D1 x‖ * ‖(Pi.single j (1 : ℝ) : Fin n → ℝ)‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ C1 * 1 := mul_le_mul h1 (hnorm_single j) (norm_nonneg _) (le_trans (norm_nonneg _) h1)
      _ = C1 := mul_one C1
  have hC2_fin (j : Fin n) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Fin n → ℝ,
      ‖fderiv ℝ (fun y => fderiv ℝ φ y (Pi.single j 1)) x (Pi.single j 1)‖ ≤ C := by
    let ej : Fin n → ℝ := Pi.single j (1 : ℝ)
    let D1j : SchwartzMap (Fin n → ℝ) ℂ := SchwartzMap.evalCLM ℂ (Fin n → ℝ) ℂ ej D1
    have hD1j_fn : (D1j : (Fin n → ℝ) → ℂ) = fun y => fderiv ℝ φ y ej := by
      ext y; simp [D1j, D1, SchwartzMap.evalCLM_apply_apply, SchwartzMap.fderivCLM_apply]
    let D2j : SchwartzMap (Fin n → ℝ) ((Fin n → ℝ) →L[ℝ] ℂ) := SchwartzMap.fderivCLM ℂ _ _ D1j
    obtain ⟨C, hCpos, hC⟩ := D2j.decay 0 0
    refine ⟨C, hCpos.le, fun x => ?_⟩
    have h1 := hC x
    rw [pow_zero, one_mul, norm_iteratedFDeriv_zero] at h1
    have hD2 : D2j x ej = fderiv ℝ (fun y => fderiv ℝ φ y ej) x ej := by
      rw [show D2j x ej = fderiv ℝ D1j x ej from by simp [D2j, SchwartzMap.fderivCLM_apply],
        hD1j_fn]
    rw [← hD2]
    calc ‖D2j x ej‖
        ≤ ‖D2j x‖ * ‖ej‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ C * 1 := mul_le_mul h1 (hnorm_single j) (norm_nonneg _) hCpos.le
      _ = C := mul_one C
  choose C2_fn hC2_pos hC2_fn using hC2_fin
  refine ⟨C0, C1, ∑ j : Fin n, C2_fn j, ?_, hC1', fun j x => ?_⟩
  · intro x
    have h := hC0 x
    simpa only [pow_zero, one_mul, norm_iteratedFDeriv_zero] using h
  · exact (hC2_fn j x).trans (Finset.single_le_sum (fun i _ => hC2_pos i) (Finset.mem_univ j))

private lemma integrable_bounded_mul_hermite {u : ℝ → ℂ} {B : ℝ}
    (hu_meas : AEStronglyMeasurable u volume) (hu : ∀ t : ℝ, ‖u t‖ ≤ B)
    {v : ℝ → ℝ} (hv : Integrable v volume) :
    Integrable (fun t : ℝ => u t * (v t : ℂ)) volume := by
  refine (hv.norm.const_mul B).mono'
    (hu_meas.mul (Complex.continuous_ofReal.comp_aestronglyMeasurable hv.aestronglyMeasurable))
    (.of_forall fun t => ?_)
  rw [norm_mul, Complex.norm_real]
  exact mul_le_mul (hu t) le_rfl (norm_nonneg _) (le_trans (norm_nonneg _) (hu t))

private lemma ibp_coord_second_deriv {n : ℕ} (φ : SchwartzMap (Fin n → ℝ) ℂ) (lam : ℝ)
    (hlam : lam ≠ 0) (α : Fin n → ℕ) (j : Fin n) (x : Fin n → ℝ) :
    ∫ t : ℝ,
        fderiv ℝ (fun y => fderiv ℝ φ y (Pi.single j 1)) (Function.update x j t) (Pi.single j 1) *
          (hermiteFun1D (α j) (Real.sqrt |lam| * t) : ℂ) =
      ∫ t : ℝ,
        φ (Function.update x j t) *
          ((|lam| * deriv (deriv (hermiteFun1D (α j))) (Real.sqrt |lam| * t) : ℝ) : ℂ) := by
  let a : ℝ := Real.sqrt |lam|
  have ha : a ≠ 0 := (Real.sqrt_pos.mpr (abs_pos.mpr hlam)).ne'
  obtain ⟨C0, C1, C2, hC0, hC1, hC2⟩ := schwartz_deriv_bounds φ
  let u0 : ℝ → ℂ := fun t => φ (Function.update x j t)
  let u1 : ℝ → ℂ := fun t => fderiv ℝ φ (Function.update x j t) (Pi.single j 1)
  let u2 : ℝ → ℂ := fun t =>
    fderiv ℝ (fun y => fderiv ℝ φ y (Pi.single j 1)) (Function.update x j t) (Pi.single j 1)
  let v0 : ℝ → ℝ := fun t => hermiteFun1D (α j) (a * t)
  let v1 : ℝ → ℝ := fun t => a * deriv (hermiteFun1D (α j)) (a * t)
  let v2 : ℝ → ℝ := fun t => |lam| * deriv (deriv (hermiteFun1D (α j))) (a * t)
  let ej : Fin n → ℝ := Pi.single j (1 : ℝ)
  have hupd_hasDeriv (t : ℝ) :
      HasDerivAt (fun s : ℝ => Function.update x j s) ej t := by
    have hupd : (fun s : ℝ => Function.update x j s) = fun s : ℝ => x + (s - x j) • ej := by
      ext s i
      by_cases hi : i = j
      · subst hi; simp [ej]
      · simp [ej, hi]
    rw [hupd]
    have h1 : HasDerivAt (fun s : ℝ => s - x j) 1 t := (hasDerivAt_id t).sub_const (x j)
    have h2 : HasDerivAt (fun s : ℝ => (s - x j) • ej) ((1 : ℝ) • ej) t :=
      h1.smul_const ej
    simpa only [one_smul] using h2.const_add x
  have hu01 (t : ℝ) : HasDerivAt u0 (u1 t) t :=
    (φ.differentiableAt).hasFDerivAt.comp_hasDerivAt t (hupd_hasDeriv t)
  let D1 : SchwartzMap (Fin n → ℝ) ((Fin n → ℝ) →L[ℝ] ℂ) := SchwartzMap.fderivCLM ℂ _ _ φ
  let D1j : SchwartzMap (Fin n → ℝ) ℂ := SchwartzMap.evalCLM ℂ (Fin n → ℝ) ℂ ej D1
  have hD1j_eq (y : Fin n → ℝ) : D1j y = fderiv ℝ φ y ej := by
    simp [D1j, D1, SchwartzMap.evalCLM_apply_apply, SchwartzMap.fderivCLM_apply]
  have hu12 (t : ℝ) : HasDerivAt u1 (u2 t) t := by
    have hu1_eq : u1 = fun s => D1j (Function.update x j s) := by
      ext s; exact (hD1j_eq _).symm
    have hu2_eq : u2 t = fderiv ℝ D1j (Function.update x j t) ej := by
      have hfn : (fun y => fderiv ℝ φ y (Pi.single j 1)) = ⇑D1j := by
        ext y; exact (hD1j_eq y).symm
      dsimp only [u2, ej]
      rw [hfn]
    rw [hu1_eq, hu2_eq]
    exact (D1j.differentiableAt).hasFDerivAt.comp_hasDerivAt t (hupd_hasDeriv t)
  have hv01 (t : ℝ) : HasDerivAt (fun s : ℝ => (v0 s : ℂ)) ((v1 t : ℝ) : ℂ) t := by
    have h1 : HasDerivAt (fun s : ℝ => a * s) a t := by
      simpa using (hasDerivAt_id t).const_mul a
    have h2 : HasDerivAt (fun s : ℝ => hermiteFun1D (α j) (a * s))
        (deriv (hermiteFun1D (α j)) (a * t) * a) t :=
      (hermiteFun1D_differentiable (α j) (a * t)).hasDerivAt.comp t h1
    exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t h2).congr_deriv
      (by dsimp only [v1]; rw [Complex.ofRealCLM_apply]; push_cast; ring)
  have hv12 (t : ℝ) : HasDerivAt (fun s : ℝ => (v1 s : ℂ)) ((v2 t : ℝ) : ℂ) t := by
    have h1 : HasDerivAt (fun s : ℝ => a * s) a t := by
      simpa using (hasDerivAt_id t).const_mul a
    have h2 : HasDerivAt (fun s : ℝ => deriv (hermiteFun1D (α j)) (a * s))
        (deriv (deriv (hermiteFun1D (α j))) (a * t) * a) t :=
      (hermiteFun1D_deriv_differentiable (α j) (a * t)).hasDerivAt.comp t h1
    have h3 : HasDerivAt v1 (a * (deriv (deriv (hermiteFun1D (α j))) (a * t) * a)) t :=
      h2.const_mul a
    have ha2 : a * a = |lam| := Real.mul_self_sqrt (abs_nonneg _)
    exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t h3).congr_deriv
      (by
        dsimp only [v2]
        rw [Complex.ofRealCLM_apply, ← ha2]
        push_cast
        ring)
  have hv0_int : Integrable v0 volume := integrable_hermiteFun1D_scaled ha (α j)
  have hv1_int : Integrable v1 volume := (integrable_deriv_hermiteFun1D_scaled ha (α j)).const_mul a
  have hv2_int : Integrable v2 volume :=
    (integrable_deriv_deriv_hermiteFun1D_scaled ha (α j)).const_mul |lam|
  have hu0_cont : Continuous u0 :=
    φ.continuous.comp (continuous_const.update j continuous_id)
  have hu1_cont : Continuous u1 := by
    have hu1_eq : u1 = fun s => D1j (Function.update x j s) := by
      ext s; exact (hD1j_eq _).symm
    rw [hu1_eq]
    exact D1j.continuous.comp (continuous_const.update j continuous_id)
  have hu2_cont : Continuous u2 := by
    let D2j : SchwartzMap (Fin n → ℝ) ((Fin n → ℝ) →L[ℝ] ℂ) := SchwartzMap.fderivCLM ℂ _ _ D1j
    let D2jj : SchwartzMap (Fin n → ℝ) ℂ := SchwartzMap.evalCLM ℂ (Fin n → ℝ) ℂ ej D2j
    have hu2_eq : u2 = fun s => D2jj (Function.update x j s) := by
      ext s
      simp [u2, D2jj, D2j, ej, SchwartzMap.evalCLM_apply_apply, SchwartzMap.fderivCLM_apply,
        funext hD1j_eq]
    rw [hu2_eq]
    exact D2jj.continuous.comp (continuous_const.update j continuous_id)
  have hibp1 := integral_mul_deriv_eq_deriv_mul_of_integrable
    (fun t _ => hu12 t) (fun t _ => hv01 t)
    (integrable_bounded_mul_hermite hu1_cont.aestronglyMeasurable (fun t => hC1 j _) hv1_int)
    (integrable_bounded_mul_hermite hu2_cont.aestronglyMeasurable (fun t => hC2 j _) hv0_int)
    (integrable_bounded_mul_hermite hu1_cont.aestronglyMeasurable (fun t => hC1 j _) hv0_int)
  have hibp2 := integral_mul_deriv_eq_deriv_mul_of_integrable
    (fun t _ => hu01 t) (fun t _ => hv12 t)
    (integrable_bounded_mul_hermite hu0_cont.aestronglyMeasurable (fun t => hC0 _) hv2_int)
    (integrable_bounded_mul_hermite hu1_cont.aestronglyMeasurable (fun t => hC1 j _) hv1_int)
    (integrable_bounded_mul_hermite hu0_cont.aestronglyMeasurable (fun t => hC0 _) hv1_int)
  change ∫ t : ℝ, u2 t * (v0 t : ℂ) = ∫ t : ℝ, u0 t * (v2 t : ℂ)
  calc ∫ t : ℝ, u2 t * (v0 t : ℂ)
      = -(-∫ t : ℝ, u2 t * (v0 t : ℂ)) := (neg_neg _).symm
    _ = -(∫ t : ℝ, u1 t * (v1 t : ℂ)) := by rw [hibp1]
    _ = ∫ t : ℝ, u0 t * (v2 t : ℂ) := hibp2.symm

private lemma integrable_schwartz_mul_hermite {n : ℕ} (ψ : SchwartzMap (Fin n → ℝ) ℂ)
    {lam : ℝ} (hlam : lam ≠ 0) (α : Fin n → ℕ) :
    Integrable (fun x : Fin n → ℝ => ψ x * (hermiteFunScaled n |lam| α x : ℂ)) volume := by
  have h1 : MemLp (ψ : (Fin n → ℝ) → ℂ) 2 volume := ψ.memLp 2
  have h2 : MemLp (fun x : Fin n → ℝ => (hermiteFunScaled n |lam| α x : ℂ)) 2 volume :=
    hermiteFunScaled_memLp (abs_ne_zero.mpr hlam) α
  exact MemLp.integrable_mul h1 h2

private lemma integrable_schwartz_second_deriv_mul_hermite {n : ℕ}
    (φ : SchwartzMap (Fin n → ℝ) ℂ) {lam : ℝ} (hlam : lam ≠ 0) (α : Fin n → ℕ) (j : Fin n) :
    Integrable (fun x : Fin n → ℝ =>
      fderiv ℝ (fun y => fderiv ℝ φ y (Pi.single j 1)) x (Pi.single j 1) *
        (hermiteFunScaled n |lam| α x : ℂ)) volume := by
  let ej : Fin n → ℝ := Pi.single j (1 : ℝ)
  let D1 : SchwartzMap (Fin n → ℝ) ((Fin n → ℝ) →L[ℝ] ℂ) := SchwartzMap.fderivCLM ℂ _ _ φ
  let D1j : SchwartzMap (Fin n → ℝ) ℂ := SchwartzMap.evalCLM ℂ (Fin n → ℝ) ℂ ej D1
  have hD1j_fn : (D1j : (Fin n → ℝ) → ℂ) = fun y => fderiv ℝ φ y ej := by
    ext y; simp [D1j, D1, SchwartzMap.evalCLM_apply_apply, SchwartzMap.fderivCLM_apply]
  let D2j : SchwartzMap (Fin n → ℝ) ((Fin n → ℝ) →L[ℝ] ℂ) := SchwartzMap.fderivCLM ℂ _ _ D1j
  let D2jj : SchwartzMap (Fin n → ℝ) ℂ := SchwartzMap.evalCLM ℂ (Fin n → ℝ) ℂ ej D2j
  have hD2jj : (fun x : Fin n → ℝ => D2jj x * (hermiteFunScaled n |lam| α x : ℂ)) =
      fun x => fderiv ℝ (fun y => fderiv ℝ φ y ej) x ej *
        (hermiteFunScaled n |lam| α x : ℂ) := by
    ext x
    rw [show D2jj x = fderiv ℝ D1j x ej from by
      simp [D2jj, D2j, SchwartzMap.evalCLM_apply_apply, SchwartzMap.fderivCLM_apply], hD1j_fn]
  have hint := integrable_schwartz_mul_hermite D2jj hlam α
  rwa [hD2jj] at hint

private lemma integrable_schwartz_xsq_mul_hermite {n : ℕ}
    (φ : SchwartzMap (Fin n → ℝ) ℂ) {lam : ℝ} (hlam : lam ≠ 0) (α : Fin n → ℕ) (j : Fin n) :
    Integrable (fun x : Fin n → ℝ =>
      ((x j) ^ 2 : ℂ) * φ x * (hermiteFunScaled n |lam| α x : ℂ)) volume := by
  let ψ : SchwartzMap (Fin n → ℝ) ℂ :=
    SchwartzMap.smulLeftCLM ℂ (fun x : Fin n → ℝ => (x j) ^ 2) φ
  have htg : Function.HasTemperateGrowth (fun x : Fin n → ℝ => (x j) ^ 2) :=
    (ContinuousLinearMap.proj (R := ℝ) (ι := Fin n) (φ := fun _ => ℝ) j).hasTemperateGrowth.pow 2
  have hψ (x : Fin n → ℝ) : ψ x = ((x j) ^ 2 : ℂ) * φ x := by
    rw [SchwartzMap.smulLeftCLM_apply_apply htg, Complex.real_smul]
    push_cast
    rfl
  simpa only [hψ] using integrable_schwartz_mul_hermite ψ hlam α

private lemma integral_coord_harmonic_ibp {n : ℕ} (φ : SchwartzMap (Fin n → ℝ) ℂ) {lam : ℝ}
    (hlam : lam ≠ 0) (α : Fin n → ℕ) (j : Fin n) :
    ∫ x : Fin n → ℝ,
        (-(fderiv ℝ (fun y => fderiv ℝ φ y (Pi.single j 1)) x (Pi.single j 1)) +
          ((lam ^ 2 * (x j) ^ 2 : ℝ) : ℂ) * φ x) *
          (hermiteFunScaled n |lam| α x : ℂ) =
      ((((2 * α j + 1 : ℕ) : ℝ) * |lam| : ℝ) : ℂ) *
        ∫ x : Fin n → ℝ, φ x * (hermiteFunScaled n |lam| α x : ℂ) := by
  cases n with
  | zero => exact Fin.elim0 j
  | succ m =>
    have hmp := (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) j).symm
    let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) j).symm
    have hL_int : Integrable (fun x : Fin (m + 1) → ℝ =>
        fderiv ℝ (fun y => fderiv ℝ φ y (Pi.single j 1)) x (Pi.single j 1) *
          (hermiteFunScaled (m + 1) |lam| α x : ℂ)) volume :=
      integrable_schwartz_second_deriv_mul_hermite φ hlam α j
    have hL_prod : Integrable (fun p : ℝ × (Fin m → ℝ) =>
        fderiv ℝ (fun y => fderiv ℝ φ y (Pi.single j 1)) (e p) (Pi.single j 1) *
          (hermiteFunScaled (m + 1) |lam| α (e p) : ℂ)) (volume.prod volume) :=
      hmp.integrable_comp_emb e.measurableEmbedding |>.mpr hL_int
    have hR_int : Integrable (fun x : Fin (m + 1) → ℝ =>
        φ x * (hermiteFunScaled (m + 1) |lam| α x : ℂ)) volume :=
      integrable_schwartz_mul_hermite φ hlam α
    have hX_int : Integrable (fun x : Fin (m + 1) → ℝ =>
        ((lam ^ 2 * (x j) ^ 2 : ℝ) : ℂ) * φ x * (hermiteFunScaled (m + 1) |lam| α x : ℂ))
        volume := by
      have heq : (fun x : Fin (m + 1) → ℝ =>
          ((lam ^ 2 * (x j) ^ 2 : ℝ) : ℂ) * φ x * (hermiteFunScaled (m + 1) |lam| α x : ℂ)) =
          fun x => (lam ^ 2 : ℂ) * (((x j) ^ 2 : ℂ) * φ x *
            (hermiteFunScaled (m + 1) |lam| α x : ℂ)) := by
        ext x; push_cast; ring
      rw [heq]
      exact (integrable_schwartz_xsq_mul_hermite φ hlam α j).const_mul _
    have hX_prod : Integrable (fun p : ℝ × (Fin m → ℝ) =>
        ((lam ^ 2 * (e p j) ^ 2 : ℝ) : ℂ) * φ (e p) *
          (hermiteFunScaled (m + 1) |lam| α (e p) : ℂ)) (volume.prod volume) :=
      hmp.integrable_comp_emb e.measurableEmbedding |>.mpr hX_int
    have hLHS_split :
        ∫ x : Fin (m + 1) → ℝ,
          (-(fderiv ℝ (fun y => fderiv ℝ φ y (Pi.single j 1)) x (Pi.single j 1)) +
            ((lam ^ 2 * (x j) ^ 2 : ℝ) : ℂ) * φ x) *
            (hermiteFunScaled (m + 1) |lam| α x : ℂ) =
        -(∫ x : Fin (m + 1) → ℝ,
            fderiv ℝ (fun y => fderiv ℝ φ y (Pi.single j 1)) x (Pi.single j 1) *
              (hermiteFunScaled (m + 1) |lam| α x : ℂ)) +
          ∫ x : Fin (m + 1) → ℝ,
            ((lam ^ 2 * (x j) ^ 2 : ℝ) : ℂ) * φ x *
              (hermiteFunScaled (m + 1) |lam| α x : ℂ) := by
      have heq : (fun x : Fin (m + 1) → ℝ =>
          (-(fderiv ℝ (fun y => fderiv ℝ φ y (Pi.single j 1)) x (Pi.single j 1)) +
            ((lam ^ 2 * (x j) ^ 2 : ℝ) : ℂ) * φ x) *
            (hermiteFunScaled (m + 1) |lam| α x : ℂ)) =
          fun x => -(fderiv ℝ (fun y => fderiv ℝ φ y (Pi.single j 1)) x (Pi.single j 1) *
              (hermiteFunScaled (m + 1) |lam| α x : ℂ)) +
            ((lam ^ 2 * (x j) ^ 2 : ℝ) : ℂ) * φ x *
              (hermiteFunScaled (m + 1) |lam| α x : ℂ) := by
        ext x; ring
      have hL_neg_eq : (∫ x : Fin (m + 1) → ℝ,
          (-(fun x => fderiv ℝ (fun y => fderiv ℝ φ y (Pi.single j 1)) x (Pi.single j 1) *
              (hermiteFunScaled (m + 1) |lam| α x : ℂ))) x) =
          -(∫ x : Fin (m + 1) → ℝ,
            fderiv ℝ (fun y => fderiv ℝ φ y (Pi.single j 1)) x (Pi.single j 1) *
              (hermiteFunScaled (m + 1) |lam| α x : ℂ)) :=
        integral_neg _
      rw [heq]
      exact (integral_add hL_int.neg hX_int).trans (by rw [hL_neg_eq])
    rw [hLHS_split]
    rw [← hmp.integral_comp' (g := fun x =>
        fderiv ℝ (fun y => fderiv ℝ φ y (Pi.single j 1)) x (Pi.single j 1) *
          (hermiteFunScaled (m + 1) |lam| α x : ℂ))]
    rw [← hmp.integral_comp' (g := fun x =>
        ((lam ^ 2 * (x j) ^ 2 : ℝ) : ℂ) * φ x * (hermiteFunScaled (m + 1) |lam| α x : ℂ))]
    rw [← hmp.integral_comp' (g := fun x => φ x * (hermiteFunScaled (m + 1) |lam| α x : ℂ))]
    have hL_fub : ∫ p : ℝ × (Fin m → ℝ),
        fderiv ℝ (fun y => fderiv ℝ φ y (Pi.single j 1)) (e p) (Pi.single j 1) *
          (hermiteFunScaled (m + 1) |lam| α (e p) : ℂ) =
        ∫ y : Fin m → ℝ, ∫ t : ℝ,
          fderiv ℝ (fun y => fderiv ℝ φ y (Pi.single j 1)) (e (t, y)) (Pi.single j 1) *
            (hermiteFunScaled (m + 1) |lam| α (e (t, y)) : ℂ) :=
      integral_prod_symm _ hL_prod
    have hX_fub : ∫ p : ℝ × (Fin m → ℝ),
        ((lam ^ 2 * (e p j) ^ 2 : ℝ) : ℂ) * φ (e p) *
          (hermiteFunScaled (m + 1) |lam| α (e p) : ℂ) =
        ∫ y : Fin m → ℝ, ∫ t : ℝ,
          ((lam ^ 2 * (e (t, y) j) ^ 2 : ℝ) : ℂ) * φ (e (t, y)) *
            (hermiteFunScaled (m + 1) |lam| α (e (t, y)) : ℂ) :=
      integral_prod_symm _ hX_prod
    have hR_prod : Integrable (fun p : ℝ × (Fin m → ℝ) =>
        φ (e p) * (hermiteFunScaled (m + 1) |lam| α (e p) : ℂ)) (volume.prod volume) :=
      hmp.integrable_comp_emb e.measurableEmbedding |>.mpr hR_int
    have hR_fub : ∫ p : ℝ × (Fin m → ℝ),
        φ (e p) * (hermiteFunScaled (m + 1) |lam| α (e p) : ℂ) =
        ∫ y : Fin m → ℝ, ∫ t : ℝ,
          φ (e (t, y)) * (hermiteFunScaled (m + 1) |lam| α (e (t, y)) : ℂ) :=
      integral_prod_symm _ hR_prod
    rw [hL_fub, hX_fub, hR_fub]
    have hL_int_y : Integrable (fun y : Fin m → ℝ => ∫ t : ℝ,
        fderiv ℝ (fun y => fderiv ℝ φ y (Pi.single j 1)) (e (t, y)) (Pi.single j 1) *
          (hermiteFunScaled (m + 1) |lam| α (e (t, y)) : ℂ)) volume :=
      hL_prod.integral_prod_right
    have hX_int_y : Integrable (fun y : Fin m → ℝ => ∫ t : ℝ,
        ((lam ^ 2 * (e (t, y) j) ^ 2 : ℝ) : ℂ) * φ (e (t, y)) *
          (hermiteFunScaled (m + 1) |lam| α (e (t, y)) : ℂ)) volume :=
      hX_prod.integral_prod_right
    have hR_int_y : Integrable (fun y : Fin m → ℝ => ∫ t : ℝ,
        φ (e (t, y)) * (hermiteFunScaled (m + 1) |lam| α (e (t, y)) : ℂ)) volume :=
      hR_prod.integral_prod_right
    have hsub_lhs :
        -(∫ y : Fin m → ℝ, ∫ t : ℝ,
            fderiv ℝ (fun y => fderiv ℝ φ y (Pi.single j 1)) (e (t, y)) (Pi.single j 1) *
              (hermiteFunScaled (m + 1) |lam| α (e (t, y)) : ℂ)) +
          ∫ y : Fin m → ℝ, ∫ t : ℝ,
            ((lam ^ 2 * (e (t, y) j) ^ 2 : ℝ) : ℂ) * φ (e (t, y)) *
              (hermiteFunScaled (m + 1) |lam| α (e (t, y)) : ℂ) =
        ∫ y : Fin m → ℝ,
          -(∫ t : ℝ,
              fderiv ℝ (fun y => fderiv ℝ φ y (Pi.single j 1)) (e (t, y)) (Pi.single j 1) *
                (hermiteFunScaled (m + 1) |lam| α (e (t, y)) : ℂ)) +
            ∫ t : ℝ,
              ((lam ^ 2 * (e (t, y) j) ^ 2 : ℝ) : ℂ) * φ (e (t, y)) *
                (hermiteFunScaled (m + 1) |lam| α (e (t, y)) : ℂ) := by
      rw [← integral_neg]
      exact (integral_add hL_int_y.neg hX_int_y).symm
    rw [hsub_lhs, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun y => ?_)
    let x0 : Fin (m + 1) → ℝ := e (0, y)
    have he_apply (t : ℝ) : e (t, y) = Fin.insertNth j t y := by
      dsimp only [e]
      rw [MeasurableEquiv.piFinSuccAbove_symm_apply]
      rfl
    have hupd_e (t : ℝ) : Function.update x0 j t = e (t, y) := by
      ext i
      by_cases hij : i = j
      · subst hij
        rw [Function.update_self, he_apply t, Fin.insertNth_apply_same]
      · rw [Function.update_of_ne hij]
        obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hij
        dsimp only [x0]
        rw [he_apply 0, he_apply t, Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove]
    have hibp := ibp_coord_second_deriv φ lam hlam α j x0
    let c_rest : ℝ := (Real.sqrt (Real.sqrt |lam|)) ^ (m + 1) *
      ∏ i ∈ Finset.univ.erase j, hermiteFun1D (α i) (Real.sqrt |lam| * x0 i)
    have hscaled (t : ℝ) :
        (hermiteFunScaled (m + 1) |lam| α (e (t, y)) : ℂ) =
          (c_rest : ℂ) * (hermiteFun1D (α j) (Real.sqrt |lam| * t) : ℂ) := by
      rw [← hupd_e t, hermiteFunScaled_update_eq, abs_abs]
      dsimp only [c_rest]
      push_cast
      rfl
    have hL1 : (∫ t : ℝ,
        fderiv ℝ (fun y => fderiv ℝ φ y (Pi.single j 1)) (e (t, y)) (Pi.single j 1) *
          (hermiteFunScaled (m + 1) |lam| α (e (t, y)) : ℂ)) =
        (c_rest : ℂ) * ∫ t : ℝ,
          φ (Function.update x0 j t) *
            ((|lam| * deriv (deriv (hermiteFun1D (α j))) (Real.sqrt |lam| * t) : ℝ) : ℂ) := by
      have heq1 : (fun t : ℝ =>
          fderiv ℝ (fun y => fderiv ℝ φ y (Pi.single j 1)) (e (t, y)) (Pi.single j 1) *
            (hermiteFunScaled (m + 1) |lam| α (e (t, y)) : ℂ)) =
          fun t => (c_rest : ℂ) *
            (fderiv ℝ (fun y => fderiv ℝ φ y (Pi.single j 1))
              (Function.update x0 j t) (Pi.single j 1) *
              (hermiteFun1D (α j) (Real.sqrt |lam| * t) : ℂ)) := by
        ext t; rw [hscaled t, ← hupd_e t]; ring
      rw [heq1, integral_const_mul, hibp]
    have ha_ne : Real.sqrt |lam| ≠ 0 := (Real.sqrt_pos.mpr (abs_pos.mpr hlam)).ne'
    have hx0_j (t : ℝ) : e (t, y) j = t := by
      rw [he_apply t, Fin.insertNth_apply_same]
    have h_inner_eq (t : ℝ) :
        -(φ (Function.update x0 j t) *
            ((|lam| * deriv (deriv (hermiteFun1D (α j))) (Real.sqrt |lam| * t) : ℝ) : ℂ)) +
          ((lam ^ 2 * t ^ 2 : ℝ) : ℂ) * φ (Function.update x0 j t) *
            (hermiteFun1D (α j) (Real.sqrt |lam| * t) : ℂ) =
          ((((2 * α j + 1 : ℕ) : ℝ) * |lam| : ℝ) : ℂ) *
            (φ (Function.update x0 j t) * (hermiteFun1D (α j) (Real.sqrt |lam| * t) : ℂ)) := by
      have hode := hermiteFun1D_ode (α j) (Real.sqrt |lam| * t)
      have hlam_sq : lam ^ 2 * t ^ 2 = |lam| * (Real.sqrt |lam| * t) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (abs_nonneg _), ← sq_abs]; ring
      rw [hlam_sq]
      have hode_c :
          (-((|lam| * deriv (deriv (hermiteFun1D (α j))) (Real.sqrt |lam| * t) : ℝ) : ℂ) +
            ((|lam| * (Real.sqrt |lam| * t) ^ 2 : ℝ) : ℂ) *
              (hermiteFun1D (α j) (Real.sqrt |lam| * t) : ℂ)) =
            ((((2 * α j + 1 : ℕ) : ℝ) * |lam| : ℝ) : ℂ) *
              (hermiteFun1D (α j) (Real.sqrt |lam| * t) : ℂ) := by
        rw [← Complex.ofReal_mul, ← Complex.ofReal_neg, ← Complex.ofReal_add, ← Complex.ofReal_mul]
        congr 1
        calc -(|lam| * deriv (deriv (hermiteFun1D (α j))) (Real.sqrt |lam| * t)) +
              |lam| * (Real.sqrt |lam| * t) ^ 2 * hermiteFun1D (α j) (Real.sqrt |lam| * t)
            = |lam| * (-(deriv (deriv (hermiteFun1D (α j))) (Real.sqrt |lam| * t)) +
                (Real.sqrt |lam| * t) ^ 2 * hermiteFun1D (α j) (Real.sqrt |lam| * t)) := by ring
          _ = |lam| * (((2 * α j + 1 : ℕ) : ℝ) * hermiteFun1D (α j) (Real.sqrt |lam| * t)) := by
              rw [hode]
          _ = ((2 * α j + 1 : ℕ) : ℝ) * |lam| * hermiteFun1D (α j) (Real.sqrt |lam| * t) := by ring
      calc -(φ (Function.update x0 j t) *
              ((|lam| * deriv (deriv (hermiteFun1D (α j))) (Real.sqrt |lam| * t) : ℝ) : ℂ)) +
            ((|lam| * (Real.sqrt |lam| * t) ^ 2 : ℝ) : ℂ) * φ (Function.update x0 j t) *
              (hermiteFun1D (α j) (Real.sqrt |lam| * t) : ℂ)
          = φ (Function.update x0 j t) *
              (-((|lam| * deriv (deriv (hermiteFun1D (α j))) (Real.sqrt |lam| * t) : ℝ) : ℂ) +
                ((|lam| * (Real.sqrt |lam| * t) ^ 2 : ℝ) : ℂ) *
                  (hermiteFun1D (α j) (Real.sqrt |lam| * t) : ℂ)) := by ring
        _ = φ (Function.update x0 j t) *
              (((((2 * α j + 1 : ℕ) : ℝ) * |lam| : ℝ) : ℂ) *
                (hermiteFun1D (α j) (Real.sqrt |lam| * t) : ℂ)) := by rw [hode_c]
        _ = _ := by ring
    obtain ⟨C0, _, _, hC0, _, _⟩ := schwartz_deriv_bounds φ
    have hu0_cont : Continuous (fun t => φ (Function.update x0 j t)) :=
      φ.continuous.comp (continuous_const.update j continuous_id)
    have hint_A : Integrable (fun t : ℝ =>
        φ (Function.update x0 j t) *
          ((|lam| * deriv (deriv (hermiteFun1D (α j))) (Real.sqrt |lam| * t) : ℝ) : ℂ)) volume :=
      integrable_bounded_mul_hermite hu0_cont.aestronglyMeasurable (fun t => hC0 _)
        ((integrable_deriv_deriv_hermiteFun1D_scaled ha_ne (α j)).const_mul |lam|)
    have hint_B : Integrable (fun t : ℝ =>
        ((lam ^ 2 * t ^ 2 : ℝ) : ℂ) * φ (Function.update x0 j t) *
          (hermiteFun1D (α j) (Real.sqrt |lam| * t) : ℂ)) volume := by
      have hv_sq : Integrable (fun t : ℝ => (Real.sqrt |lam| * t) ^ 2 *
          hermiteFun1D (α j) (Real.sqrt |lam| * t)) volume := by
        have h2 : Integrable (fun s : ℝ => s * (s * hermiteFun1D (α j) s)) volume := by
          have heq : (fun s : ℝ => s * (s * hermiteFun1D (α j) s)) = fun s =>
              (Real.sqrt (2 * (α j : ℝ)) * (s * hermiteFun1D (α j - 1) s) +
                Real.sqrt (2 * (α j + 1 : ℝ)) * (s * hermiteFun1D (α j + 1) s)) / 2 := by
            ext s; rw [hermiteFun1D_mul_x_eq]; ring
          rw [heq]
          have hlin (m : ℕ) : Integrable (fun s : ℝ => s * hermiteFun1D m s) volume := by
            rw [show (fun s : ℝ => s * hermiteFun1D m s) = fun s =>
                (Real.sqrt (2 * (m : ℝ)) * hermiteFun1D (m - 1) s +
                  Real.sqrt (2 * (m + 1 : ℝ)) * hermiteFun1D (m + 1) s) / 2 from
              funext (hermiteFun1D_mul_x_eq m)]
            exact (((integrable_hermiteFun1D _).const_mul _).add
              ((integrable_hermiteFun1D _).const_mul _)).div_const 2
          exact (((hlin _).const_mul _).add ((hlin _).const_mul _)).div_const 2
        have h2' := h2.comp_mul_left' ha_ne
        refine h2'.congr (.of_forall fun t => by dsimp only; ring)
      have heq : (fun t : ℝ =>
          ((lam ^ 2 * t ^ 2 : ℝ) : ℂ) * φ (Function.update x0 j t) *
            (hermiteFun1D (α j) (Real.sqrt |lam| * t) : ℂ)) =
          fun t => φ (Function.update x0 j t) *
            ((|lam| * ((Real.sqrt |lam| * t) ^ 2 *
              hermiteFun1D (α j) (Real.sqrt |lam| * t)) : ℝ) : ℂ) := by
        ext t
        have hlam_sq : lam ^ 2 * t ^ 2 = |lam| * (Real.sqrt |lam| * t) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (abs_nonneg _), ← sq_abs]; ring
        rw [hlam_sq]; push_cast; ring
      rw [heq]
      exact integrable_bounded_mul_hermite hu0_cont.aestronglyMeasurable (fun t => hC0 _)
        (hv_sq.const_mul |lam|)
    have hX1 : (∫ t : ℝ,
        ((lam ^ 2 * (e (t, y) j) ^ 2 : ℝ) : ℂ) * φ (e (t, y)) *
          (hermiteFunScaled (m + 1) |lam| α (e (t, y)) : ℂ)) =
        (c_rest : ℂ) * ∫ t : ℝ,
          ((lam ^ 2 * t ^ 2 : ℝ) : ℂ) * φ (Function.update x0 j t) *
            (hermiteFun1D (α j) (Real.sqrt |lam| * t) : ℂ) := by
      have heq : (fun t : ℝ =>
          ((lam ^ 2 * (e (t, y) j) ^ 2 : ℝ) : ℂ) * φ (e (t, y)) *
            (hermiteFunScaled (m + 1) |lam| α (e (t, y)) : ℂ)) =
          fun t => (c_rest : ℂ) *
            (((lam ^ 2 * t ^ 2 : ℝ) : ℂ) * φ (Function.update x0 j t) *
              (hermiteFun1D (α j) (Real.sqrt |lam| * t) : ℂ)) := by
        ext t; rw [hx0_j t, hscaled t, ← hupd_e t]; ring
      rw [heq, integral_const_mul]
    have hR1 : (∫ t : ℝ, φ (e (t, y)) * (hermiteFunScaled (m + 1) |lam| α (e (t, y)) : ℂ)) =
        (c_rest : ℂ) * ∫ t : ℝ,
          φ (Function.update x0 j t) * (hermiteFun1D (α j) (Real.sqrt |lam| * t) : ℂ) := by
      have heq : (fun t : ℝ => φ (e (t, y)) * (hermiteFunScaled (m + 1) |lam| α (e (t, y)) : ℂ)) =
          fun t => (c_rest : ℂ) *
            (φ (Function.update x0 j t) * (hermiteFun1D (α j) (Real.sqrt |lam| * t) : ℂ)) := by
        ext t; rw [hscaled t, ← hupd_e t]; ring
      rw [heq, integral_const_mul]
    dsimp only
    rw [hL1, hX1, hR1]
    calc -((c_rest : ℂ) * ∫ t : ℝ,
            φ (Function.update x0 j t) *
              ((|lam| * deriv (deriv (hermiteFun1D (α j))) (Real.sqrt |lam| * t) : ℝ) : ℂ)) +
          (c_rest : ℂ) * ∫ t : ℝ,
            ((lam ^ 2 * t ^ 2 : ℝ) : ℂ) * φ (Function.update x0 j t) *
              (hermiteFun1D (α j) (Real.sqrt |lam| * t) : ℂ)
        = (c_rest : ℂ) * (-(∫ t : ℝ,
            φ (Function.update x0 j t) *
              ((|lam| * deriv (deriv (hermiteFun1D (α j))) (Real.sqrt |lam| * t) : ℝ) : ℂ)) +
            ∫ t : ℝ,
              ((lam ^ 2 * t ^ 2 : ℝ) : ℂ) * φ (Function.update x0 j t) *
                (hermiteFun1D (α j) (Real.sqrt |lam| * t) : ℂ)) := by ring
      _ = (c_rest : ℂ) * ∫ t : ℝ,
            (-(φ (Function.update x0 j t) *
              ((|lam| * deriv (deriv (hermiteFun1D (α j))) (Real.sqrt |lam| * t) : ℝ) : ℂ))) +
              ((lam ^ 2 * t ^ 2 : ℝ) : ℂ) * φ (Function.update x0 j t) *
                (hermiteFun1D (α j) (Real.sqrt |lam| * t) : ℂ) := by
            rw [← integral_neg]
            exact congrArg ((c_rest : ℂ) * ·) (integral_add hint_A.neg hint_B).symm
      _ = (c_rest : ℂ) * ∫ t : ℝ,
            ((((2 * α j + 1 : ℕ) : ℝ) * |lam| : ℝ) : ℂ) *
              (φ (Function.update x0 j t) * (hermiteFun1D (α j) (Real.sqrt |lam| * t) : ℂ)) := by
            congr 1; exact integral_congr_ae (.of_forall h_inner_eq)
      _ = ((((2 * α j + 1 : ℕ) : ℝ) * |lam| : ℝ) : ℂ) *
            ((c_rest : ℂ) * ∫ t : ℝ,
              φ (Function.update x0 j t) * (hermiteFun1D (α j) (Real.sqrt |lam| * t) : ℂ)) := by
            rw [integral_const_mul]; ring

private lemma dPiFunZ_diag_eq {n : ℕ} (lam : ℝ) (k : Fin (2 * n)) (φ : (Fin n → ℝ) → ℂ)
    (x : Fin n → ℝ) :
    dPiFunZ lam k (dPiFunZ lam k φ) x =
      if h : k.1 < n then
        -((lam ^ 2 * (x ⟨k.1, h⟩) ^ 2 : ℝ) : ℂ) * φ x
      else
        fderiv ℝ (fun y => fderiv ℝ φ y (Pi.single ⟨k.1 - n, by omega⟩ 1)) x
          (Pi.single ⟨k.1 - n, by omega⟩ 1) := by
  by_cases h : k.1 < n
  · simp only [dPiFunZ, h, ↓reduceDIte, dPiFunX]
    push_cast
    calc Complex.I * (lam : ℂ) * (x ⟨k.1, h⟩ : ℂ) *
          (Complex.I * (lam : ℂ) * (x ⟨k.1, h⟩ : ℂ) * φ x)
        = Complex.I ^ 2 * ((lam : ℂ) ^ 2 * (x ⟨k.1, h⟩ : ℂ) ^ 2) * φ x := by ring
      _ = -((lam : ℂ) ^ 2 * (x ⟨k.1, h⟩ : ℂ) ^ 2) * φ x := by rw [Complex.I_sq]; ring
  · simp only [dPiFunZ, h, ↓reduceDIte, dPiFunY]
    have heq : dPiFunZ lam k φ = fun y => fderiv ℝ φ y (Pi.single ⟨k.1 - n, by omega⟩ 1) := by
      ext y; simp [dPiFunZ, h, dPiFunY]
    rw [heq]

private lemma sum_fin_two_mul_action {M : Type*} [AddCommMonoid M] {n : ℕ} (f : Fin (2 * n) → M) :
    (∑ k : Fin (2 * n), f k) =
      (∑ j : Fin n, f ⟨j.1, by omega⟩) + ∑ j : Fin n, f ⟨n + j.1, by omega⟩ := by
  let e : Fin (n + n) ≃ Fin (2 * n) := (Fin.castOrderIso (by omega)).toEquiv
  rw [← Equiv.sum_comp e f, Fin.sum_univ_add]
  rfl

private lemma integrable_finset_sum' {α ι E : Type*} {m : MeasurableSpace α} {μ : Measure α}
    [NormedAddCommGroup E] (s : Finset ι) {f : ι → α → E}
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun a => ∑ i ∈ s, f i a) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hf' : ∀ i ∈ s, Integrable (f i) μ := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hsum : (fun x => ∑ i ∈ insert a s, f i x) =
        fun x => f a x + ∑ i ∈ s, f i x := by
      ext x; rw [Finset.sum_insert ha]
    rw [hsum]
    exact (hf a (Finset.mem_insert_self a s)).add (ih hf')

private lemma integral_finset_sum' {α ι E : Type*} {m : MeasurableSpace α} {μ : Measure α}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) {f : ι → α → E} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ x, ∑ i ∈ s, f i x ∂μ) = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hf' : ∀ i ∈ s, Integrable (f i) μ := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hsum : (fun x => ∑ i ∈ insert a s, f i x) =
        fun x => f a x + ∑ i ∈ s, f i x := by
      ext x; rw [Finset.sum_insert ha]
    rw [hsum]
    rw [integral_add (hf a (Finset.mem_insert_self a s)) (integrable_finset_sum' s hf'),
      Finset.sum_insert ha, ih hf']

private lemma schwartz_eq_zero_of_hermite_ortho {n : ℕ} (φ : SchwartzMap (Fin n → ℝ) ℂ)
    {lam : ℝ} (hlam : lam ≠ 0)
    (hortho : ∀ α : Fin n → ℕ,
      ∫ x : Fin n → ℝ, φ x * (hermiteFunScaled n |lam| α x : ℂ) = 0) :
    φ = 0 := by
  have hae : (φ : (Fin n → ℝ) → ℂ) =ᵐ[volume] 0 :=
    hermiteFunScaled_complete (abs_ne_zero.mpr hlam) (φ.memLp 2) hortho
  have hfun : (φ : (Fin n → ℝ) → ℂ) = 0 :=
    (Continuous.ae_eq_iff_eq volume φ.continuous continuous_zero).mp hae
  ext x
  exact congrFun hfun x

/-- Schwartz-space injectivity of $d\pi_\lambda(\mathcal{L}_\gamma)$ for admissible $\gamma$
($|\gamma| \neq 2k + n$ for all $k \in \mathbb{N}$). -/
lemma schrodinger_injective_follandStein {n : ℕ} (_hn : 0 < n) {γ : ℝ}
    (hadm : ∀ k : ℕ, |γ| ≠ ((2 * k + n : ℕ) : ℝ)) {lam : ℝ} (hlam : lam ≠ 0)
    (φ : SchwartzMap (Fin n → ℝ) ℂ)
    (hzero : ∀ x : Fin n → ℝ, dPiFun lam ⟨1, (γ : ℂ)⟩ φ x = 0) :
    φ = 0 := by
  refine schwartz_eq_zero_of_hermite_ortho φ hlam fun α => ?_
  have hdPi_eq (x : Fin n → ℝ) :
      dPiFun lam ⟨1, (γ : ℂ)⟩ φ x =
        (∑ j : Fin n,
          (-(fderiv ℝ (fun y => fderiv ℝ φ y (Pi.single j 1)) x (Pi.single j 1)) +
            ((lam ^ 2 * (x j) ^ 2 : ℝ) : ℂ) * φ x)) -
          ((γ * lam : ℝ) : ℂ) * φ x := by
    simp only [dPiFun, Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte, dPiFunT]
    rw [sum_fin_two_mul_action]
    have h1 : (∑ j : Fin n, dPiFunZ lam ⟨j.1, by omega⟩ (dPiFunZ lam ⟨j.1, by omega⟩ φ) x) =
        ∑ j : Fin n, -((lam ^ 2 * (x j) ^ 2 : ℝ) : ℂ) * φ x := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [dPiFunZ_diag_eq]
      simp [j.2]
    have h2 : (∑ j : Fin n, dPiFunZ lam ⟨n + j.1, by omega⟩
          (dPiFunZ lam ⟨n + j.1, by omega⟩ φ) x) =
        ∑ j : Fin n, fderiv ℝ (fun y => fderiv ℝ φ y (Pi.single j 1)) x (Pi.single j 1) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [dPiFunZ_diag_eq]
      have hnot : ¬ n + j.1 < n := by omega
      simp [hnot]
    rw [h1, h2]
    have hsub : -(∑ j : Fin n, -((lam ^ 2 * (x j) ^ 2 : ℝ) : ℂ) * φ x +
          ∑ j : Fin n, fderiv ℝ (fun y => fderiv ℝ φ y (Pi.single j 1)) x (Pi.single j 1)) =
        ∑ j : Fin n, (-(fderiv ℝ (fun y => fderiv ℝ φ y (Pi.single j 1)) x (Pi.single j 1)) +
          ((lam ^ 2 * (x j) ^ 2 : ℝ) : ℂ) * φ x) := by
      rw [neg_add, ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hsub]
    push_cast
    calc (∑ j : Fin n,
            (-(fderiv ℝ (fun y => fderiv ℝ φ y (Pi.single j 1)) x (Pi.single j 1)) +
              (lam : ℂ) ^ 2 * (x j : ℂ) ^ 2 * φ x)) +
          Complex.I * (γ : ℂ) * (Complex.I * (lam : ℂ) * φ x)
        = (∑ j : Fin n,
            (-(fderiv ℝ (fun y => fderiv ℝ φ y (Pi.single j 1)) x (Pi.single j 1)) +
              (lam : ℂ) ^ 2 * (x j : ℂ) ^ 2 * φ x)) +
          Complex.I ^ 2 * ((γ : ℂ) * (lam : ℂ) * φ x) := by ring
      _ = _ := by rw [Complex.I_sq]; ring
  have hint_j (j : Fin n) : Integrable (fun x : Fin n → ℝ =>
      (-(fderiv ℝ (fun y => fderiv ℝ φ y (Pi.single j 1)) x (Pi.single j 1)) +
        ((lam ^ 2 * (x j) ^ 2 : ℝ) : ℂ) * φ x) * (hermiteFunScaled n |lam| α x : ℂ)) volume := by
    have hA := (integrable_schwartz_second_deriv_mul_hermite φ hlam α j).neg
    have hB : Integrable (fun x : Fin n → ℝ =>
        ((lam ^ 2 * (x j) ^ 2 : ℝ) : ℂ) * φ x * (hermiteFunScaled n |lam| α x : ℂ)) volume := by
      rw [show (fun x : Fin n → ℝ =>
          ((lam ^ 2 * (x j) ^ 2 : ℝ) : ℂ) * φ x * (hermiteFunScaled n |lam| α x : ℂ)) =
          fun x => (lam ^ 2 : ℂ) * (((x j) ^ 2 : ℂ) * φ x *
            (hermiteFunScaled n |lam| α x : ℂ)) by ext x; push_cast; ring]
      exact (integrable_schwartz_xsq_mul_hermite φ hlam α j).const_mul _
    exact (hA.add hB).congr (.of_forall fun x => by dsimp only [Pi.add_apply, Pi.neg_apply]; ring)
  have hint_gl : Integrable (fun x : Fin n → ℝ =>
      ((γ * lam : ℝ) : ℂ) * φ x * (hermiteFunScaled n |lam| α x : ℂ)) volume := by
    rw [show (fun x : Fin n → ℝ =>
        ((γ * lam : ℝ) : ℂ) * φ x * (hermiteFunScaled n |lam| α x : ℂ)) =
        fun x => ((γ * lam : ℝ) : ℂ) * (φ x * (hermiteFunScaled n |lam| α x : ℂ)) by
      ext x; ring]
    exact (integrable_schwartz_mul_hermite φ hlam α).const_mul _
  have h_int_zero : ∫ x : Fin n → ℝ, dPiFun lam ⟨1, (γ : ℂ)⟩ φ x *
      (hermiteFunScaled n |lam| α x : ℂ) = 0 := by
    simp [hzero]
  have heval : (((((2 * multiIndexLen α + n : ℕ) : ℝ) * |lam| - γ * lam : ℝ) : ℂ) *
      ∫ x : Fin n → ℝ, φ x * (hermiteFunScaled n |lam| α x : ℂ)) = 0 := by
    calc (((((2 * multiIndexLen α + n : ℕ) : ℝ) * |lam| - γ * lam : ℝ) : ℂ) *
          ∫ x : Fin n → ℝ, φ x * (hermiteFunScaled n |lam| α x : ℂ))
        = (∑ j : Fin n, ((((2 * α j + 1 : ℕ) : ℝ) * |lam| : ℝ) : ℂ) *
            ∫ x : Fin n → ℝ, φ x * (hermiteFunScaled n |lam| α x : ℂ)) -
          ((γ * lam : ℝ) : ℂ) *
            ∫ x : Fin n → ℝ, φ x * (hermiteFunScaled n |lam| α x : ℂ) := by
          rw [← Finset.sum_mul, ← sub_mul]
          congr 1
          rw [multiIndexLen_def]
          push_cast
          simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
            ← Finset.mul_sum, ← Finset.sum_mul]
          ring
      _ = (∑ j : Fin n, ∫ x : Fin n → ℝ,
            (-(fderiv ℝ (fun y => fderiv ℝ φ y (Pi.single j 1)) x (Pi.single j 1)) +
              ((lam ^ 2 * (x j) ^ 2 : ℝ) : ℂ) * φ x) *
              (hermiteFunScaled n |lam| α x : ℂ)) -
          ∫ x : Fin n → ℝ, ((γ * lam : ℝ) : ℂ) * φ x *
            (hermiteFunScaled n |lam| α x : ℂ) := by
          congr 1
          · exact Finset.sum_congr rfl fun j _ => (integral_coord_harmonic_ibp φ hlam α j).symm
          · rw [← integral_const_mul]
            refine integral_congr_ae (.of_forall fun x => by ring)
      _ = (∫ x : Fin n → ℝ, ∑ j : Fin n,
            (-(fderiv ℝ (fun y => fderiv ℝ φ y (Pi.single j 1)) x (Pi.single j 1)) +
              ((lam ^ 2 * (x j) ^ 2 : ℝ) : ℂ) * φ x) *
              (hermiteFunScaled n |lam| α x : ℂ)) -
          ∫ x : Fin n → ℝ, ((γ * lam : ℝ) : ℂ) * φ x *
            (hermiteFunScaled n |lam| α x : ℂ) := by
          rw [integral_finset_sum' Finset.univ fun j _ => hint_j j]
      _ = ∫ x : Fin n → ℝ, dPiFun lam ⟨1, (γ : ℂ)⟩ φ x *
            (hermiteFunScaled n |lam| α x : ℂ) := by
          rw [← integral_sub (integrable_finset_sum' Finset.univ fun j _ => hint_j j) hint_gl]
          refine integral_congr_ae (.of_forall fun x => ?_)
          dsimp only
          rw [hdPi_eq x, sub_mul, Finset.sum_mul]
      _ = 0 := h_int_zero
  have hne_eig : (((((2 * multiIndexLen α + n : ℕ) : ℝ) * |lam| - γ * lam : ℝ) : ℂ)) ≠ 0 := by
    rw [Complex.ofReal_ne_zero]
    intro h0
    have heq : γ * lam = ((2 * multiIndexLen α + n : ℕ) : ℝ) * |lam| := by linarith
    have habs : |γ * lam| = |((2 * multiIndexLen α + n : ℕ) : ℝ) * (|lam|)| := congrArg abs heq
    have hnat_abs : |((2 * multiIndexLen α + n : ℕ) : ℝ)| = ((2 * multiIndexLen α + n : ℕ) : ℝ) :=
      abs_of_nonneg (Nat.cast_nonneg _)
    rw [abs_mul, abs_mul, abs_abs, hnat_abs] at habs
    have hgam : |γ| = ((2 * multiIndexLen α + n : ℕ) : ℝ) :=
      mul_right_cancel₀ (abs_ne_zero.mpr hlam) habs
    exact hadm (multiIndexLen α) hgam
  exact (mul_eq_zero.mp heval).resolve_left hne_eig

/-- Schwartz-space injectivity of $d\pi_\lambda(\sum_{j=1}^n c_j \mathcal{L}_j)$ when all
$c_j > 0$ and $n > 0$. -/
lemma schrodinger_injective_linearCombPartial {n : ℕ} (hn : 0 < n) {c : Fin n → ℝ}
    (hc : ∀ j : Fin n, 0 < c j) {lam : ℝ} (hlam : lam ≠ 0)
    (φ : SchwartzMap (Fin n → ℝ) ℂ)
    (hzero : ∀ x : Fin n → ℝ,
      dPiFun lam
        ⟨Matrix.diagonal
          (fun k => if h : k.1 < n then (c ⟨k.1, h⟩ : ℂ) else (c ⟨k.1 - n, by omega⟩ : ℂ)), 0⟩
        φ x = 0) :
    φ = 0 := by
  refine schwartz_eq_zero_of_hermite_ortho φ hlam fun α => ?_
  let M : Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ :=
    Matrix.diagonal
      (fun k => if h : k.1 < n then (c ⟨k.1, h⟩ : ℂ) else (c ⟨k.1 - n, by omega⟩ : ℂ))
  have hdPi_eq (x : Fin n → ℝ) :
      dPiFun lam ⟨M, 0⟩ φ x =
        ∑ j : Fin n, (c j : ℂ) *
          (-(fderiv ℝ (fun y => fderiv ℝ φ y (Pi.single j 1)) x (Pi.single j 1)) +
            ((lam ^ 2 * (x j) ^ 2 : ℝ) : ℂ) * φ x) := by
    simp only [dPiFun, M, Matrix.diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte, mul_zero, add_zero]
    rw [sum_fin_two_mul_action]
    have h1 : (∑ j : Fin n,
          (if h : j.1 < n then (c ⟨j.1, h⟩ : ℂ) else (c ⟨j.1 - n, by omega⟩ : ℂ)) *
            dPiFunZ lam ⟨j.1, by omega⟩ (dPiFunZ lam ⟨j.1, by omega⟩ φ) x) =
        ∑ j : Fin n, (c j : ℂ) * (-((lam ^ 2 * (x j) ^ 2 : ℝ) : ℂ) * φ x) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [dPiFunZ_diag_eq]
      simp [j.2]
    have h2 : (∑ j : Fin n,
          (if h : n + j.1 < n then (c ⟨n + j.1, h⟩ : ℂ) else (c ⟨n + j.1 - n, by omega⟩ : ℂ)) *
            dPiFunZ lam ⟨n + j.1, by omega⟩ (dPiFunZ lam ⟨n + j.1, by omega⟩ φ) x) =
        ∑ j : Fin n, (c j : ℂ) *
          fderiv ℝ (fun y => fderiv ℝ φ y (Pi.single j 1)) x (Pi.single j 1) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [dPiFunZ_diag_eq]
      have hnot : ¬ n + j.1 < n := by omega
      simp [hnot]
    rw [h1, h2, neg_add, ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => by ring
  have hint_j (j : Fin n) : Integrable (fun x : Fin n → ℝ =>
      (c j : ℂ) *
        (-(fderiv ℝ (fun y => fderiv ℝ φ y (Pi.single j 1)) x (Pi.single j 1)) +
          ((lam ^ 2 * (x j) ^ 2 : ℝ) : ℂ) * φ x) * (hermiteFunScaled n |lam| α x : ℂ)) volume := by
    have hA := (integrable_schwartz_second_deriv_mul_hermite φ hlam α j).neg
    have hB : Integrable (fun x : Fin n → ℝ =>
        ((lam ^ 2 * (x j) ^ 2 : ℝ) : ℂ) * φ x * (hermiteFunScaled n |lam| α x : ℂ)) volume := by
      rw [show (fun x : Fin n → ℝ =>
          ((lam ^ 2 * (x j) ^ 2 : ℝ) : ℂ) * φ x * (hermiteFunScaled n |lam| α x : ℂ)) =
          fun x => (lam ^ 2 : ℂ) * (((x j) ^ 2 : ℂ) * φ x *
            (hermiteFunScaled n |lam| α x : ℂ)) by ext x; push_cast; ring]
      exact (integrable_schwartz_xsq_mul_hermite φ hlam α j).const_mul _
    have hAB := ((hA.add hB).const_mul (c j : ℂ))
    exact hAB.congr (.of_forall fun x => by dsimp only [Pi.add_apply, Pi.neg_apply]; ring)
  have h_int_zero : ∫ x : Fin n → ℝ, dPiFun lam ⟨M, 0⟩ φ x *
      (hermiteFunScaled n |lam| α x : ℂ) = 0 := by
    simp [M, hzero]
  have heval : ((∑ j : Fin n, c j * ((2 * α j + 1 : ℕ) : ℝ) * |lam| : ℝ) : ℂ) *
      ∫ x : Fin n → ℝ, φ x * (hermiteFunScaled n |lam| α x : ℂ) = 0 := by
    calc ((∑ j : Fin n, c j * ((2 * α j + 1 : ℕ) : ℝ) * |lam| : ℝ) : ℂ) *
          ∫ x : Fin n → ℝ, φ x * (hermiteFunScaled n |lam| α x : ℂ)
        = ∑ j : Fin n, (c j : ℂ) *
            (((((2 * α j + 1 : ℕ) : ℝ) * |lam| : ℝ) : ℂ) *
              ∫ x : Fin n → ℝ, φ x * (hermiteFunScaled n |lam| α x : ℂ)) := by
          push_cast
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => by ring
      _ = ∑ j : Fin n, (c j : ℂ) * ∫ x : Fin n → ℝ,
            (-(fderiv ℝ (fun y => fderiv ℝ φ y (Pi.single j 1)) x (Pi.single j 1)) +
              ((lam ^ 2 * (x j) ^ 2 : ℝ) : ℂ) * φ x) *
              (hermiteFunScaled n |lam| α x : ℂ) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [integral_coord_harmonic_ibp φ hlam α j]
      _ = ∑ j : Fin n, ∫ x : Fin n → ℝ, (c j : ℂ) *
            (-(fderiv ℝ (fun y => fderiv ℝ φ y (Pi.single j 1)) x (Pi.single j 1)) +
              ((lam ^ 2 * (x j) ^ 2 : ℝ) : ℂ) * φ x) *
              (hermiteFunScaled n |lam| α x : ℂ) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← integral_const_mul]
          refine integral_congr_ae (.of_forall fun x => by ring)
      _ = ∫ x : Fin n → ℝ, ∑ j : Fin n, (c j : ℂ) *
            (-(fderiv ℝ (fun y => fderiv ℝ φ y (Pi.single j 1)) x (Pi.single j 1)) +
              ((lam ^ 2 * (x j) ^ 2 : ℝ) : ℂ) * φ x) *
              (hermiteFunScaled n |lam| α x : ℂ) := by
          rw [integral_finset_sum' Finset.univ fun j _ => hint_j j]
      _ = ∫ x : Fin n → ℝ, dPiFun lam ⟨M, 0⟩ φ x *
            (hermiteFunScaled n |lam| α x : ℂ) := by
          refine integral_congr_ae (.of_forall fun x => ?_)
          dsimp only
          rw [hdPi_eq x, Finset.sum_mul]
      _ = 0 := h_int_zero
  have hpos : 0 < ∑ j : Fin n, c j * ((2 * α j + 1 : ℕ) : ℝ) * |lam| := by
    have j0 : Fin n := ⟨0, hn⟩
    refine Finset.sum_pos'
      (fun j _ => mul_nonneg (mul_nonneg (hc j).le (by positivity)) (abs_nonneg lam))
      ⟨j0, Finset.mem_univ j0, ?_⟩
    have hc0 : 0 < c j0 := hc j0
    have hlam_pos : 0 < |lam| := abs_pos.mpr hlam
    positivity
  have hne : (((∑ j : Fin n, c j * ((2 * α j + 1 : ℕ) : ℝ) * |lam| : ℝ) : ℂ)) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr hpos.ne'
  exact (mul_eq_zero.mp heval).resolve_left hne

attribute [nolint defsWithUnderscore] LeftInvariantHomog2Op.coeff LeftInvariantHomog2Op.centralCoeff
  dPiFunX dPiFunY dPiFunZ dPiFunT dPiFun euclideanSecondOrderApply

end Papers.thangavelu_hardys_theorem_heisenberg_group_2001

end
