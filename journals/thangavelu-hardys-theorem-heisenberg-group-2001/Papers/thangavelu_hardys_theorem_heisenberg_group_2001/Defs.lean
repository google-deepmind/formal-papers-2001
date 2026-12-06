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

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.RingTheory.Polynomial.Hermite.Basic

import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.Tactic.Linter.Style

/-!
# Definitions for Thangavelu's Hardy Theorem on the Heisenberg Group

This module defines the core mathematical objects from Section 1 and Section 2 of S. Thangavelu,
*An analogue of Hardy's theorem for the Heisenberg group*, Colloq. Math. 87 (2001), 137–145:

* `HeisenbergGroup n`: the Heisenberg group $H^n = \mathbb{C}^n \times \mathbb{R}$ with group law
  $(z, s)(w, \tau) = (z + w, s + \tau + \frac{1}{2}\mathrm{Im}(z \cdot \overline{w}))$,
  topological group structure, and Lebesgue Haar measure.
* `heisenbergConv`, `centralFourier`, `twistedConv`: group convolution on $H^n$, central Fourier
  transform $g^\lambda(z)$, and $\lambda$-twisted convolution on $\mathbb{C}^n$.
* `L2Rn n`, `schrodingerRep`, `weylTransform`, `groupFourierTransform`: the Schrödinger
  representations $\pi_\lambda$ on $L^2(\mathbb{R}^n)$, the Weyl transform $\pi_\lambda(g)$,
  and the group Fourier transform $\widehat{f}(\lambda) = \pi_\lambda(f)$.
* `hermiteFun1D`, `hermiteFun`, `hermiteFunScaled`, `hermiteFunLp`, `IsHilbertSchmidt`,
  `IsHilbertSchmidtExpWeighted`: normalized Hermite functions $\Phi_\alpha$ and
  $\Phi_\alpha^\lambda$, Hilbert–Schmidt operators on $L^2(\mathbb{R}^n)$, and the
  Hilbert–Schmidt condition for $A e^{b H(\lambda)}$.
* `heatKernel`: the Gaveau–Hulanicki heat kernel $p_t(z, s)$ of the sublaplacian $\mathcal{L}$.
-/

public section

noncomputable section

open MeasureTheory Complex Real Filter Topology
open scoped ComplexConjugate InnerProductSpace ENNReal

namespace Papers.thangavelu_hardys_theorem_heisenberg_group_2001

/-! ### 1. The Heisenberg Group $H^n = \mathbb{C}^n \times \mathbb{R}$ -/

/-- Squared Euclidean norm $|z|^2 = \sum_{j=1}^n |z_j|^2$ on $\mathbb{C}^n$. -/
@[expose, nolint defsWithUnderscore]
def heisenbergNormSq {n : ℕ} (z : Fin n → ℂ) : ℝ :=
  ∑ j : Fin n, ‖z j‖ ^ 2

theorem heisenbergNormSq_def {n : ℕ} (z : Fin n → ℂ) :
    heisenbergNormSq z = ∑ j : Fin n, ‖z j‖ ^ 2 := rfl

/-- Symplectic imaginary part $\mathrm{Im}(z \cdot \overline{w}) =
\sum_{j=1}^n \mathrm{Im}(z_j \overline{w_j})$ on $\mathbb{C}^n$. -/
@[expose, nolint defsWithUnderscore]
def heisenbergSymplectic {n : ℕ} (z w : Fin n → ℂ) : ℝ :=
  ∑ j : Fin n, (z j * starRingEnd ℂ (w j)).im

@[simp]
theorem heisenbergNormSq_nonneg {n : ℕ} (z : Fin n → ℂ) : 0 ≤ heisenbergNormSq z :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

@[simp]
theorem heisenbergNormSq_zero {n : ℕ} : heisenbergNormSq (0 : Fin n → ℂ) = 0 := by
  simp [heisenbergNormSq]

@[simp]
theorem heisenbergSymplectic_self {n : ℕ} (z : Fin n → ℂ) :
    heisenbergSymplectic z z = 0 := by
  simp [heisenbergSymplectic, Complex.mul_conj]

@[simp]
theorem heisenbergSymplectic_zero_left {n : ℕ} (w : Fin n → ℂ) :
    heisenbergSymplectic 0 w = 0 := by
  simp [heisenbergSymplectic]

@[simp]
theorem heisenbergSymplectic_zero_right {n : ℕ} (z : Fin n → ℂ) :
    heisenbergSymplectic z 0 = 0 := by
  simp [heisenbergSymplectic]

theorem heisenbergSymplectic_add_left {n : ℕ} (z₁ z₂ w : Fin n → ℂ) :
    heisenbergSymplectic (z₁ + z₂) w =
      heisenbergSymplectic z₁ w + heisenbergSymplectic z₂ w := by
  simp [heisenbergSymplectic, add_mul, Finset.sum_add_distrib]

theorem heisenbergSymplectic_add_right {n : ℕ} (z w₁ w₂ : Fin n → ℂ) :
    heisenbergSymplectic z (w₁ + w₂) =
      heisenbergSymplectic z w₁ + heisenbergSymplectic z w₂ := by
  simp [heisenbergSymplectic, mul_add, Finset.sum_add_distrib]

@[simp]
theorem heisenbergSymplectic_neg_left {n : ℕ} (z w : Fin n → ℂ) :
    heisenbergSymplectic (-z) w = -heisenbergSymplectic z w := by
  simp only [heisenbergSymplectic, Pi.neg_apply, neg_mul, Complex.neg_im,
    Finset.sum_neg_distrib]

@[simp]
theorem heisenbergSymplectic_neg_right {n : ℕ} (z w : Fin n → ℂ) :
    heisenbergSymplectic z (-w) = -heisenbergSymplectic z w := by
  simp only [heisenbergSymplectic, Pi.neg_apply, map_neg, mul_neg, Complex.neg_im,
    Finset.sum_neg_distrib]

theorem heisenbergSymplectic_skew {n : ℕ} (z w : Fin n → ℂ) :
    heisenbergSymplectic z w = -heisenbergSymplectic w z := by
  simp only [heisenbergSymplectic, Complex.mul_im, Complex.conj_re, Complex.conj_im]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => by ring

/-- The $n$-dimensional Heisenberg group $H^n = \mathbb{C}^n \times \mathbb{R}$ (Section 1,
`main.tex:92-97`) with group law $(z, s)(w, \tau) = (z + w, s + \tau + \frac{1}{2}
\mathrm{Im}(z \overline{w}))$. -/
@[ext]
structure HeisenbergGroup (n : ℕ) where
  /-- Horizontal coordinate $z \in \mathbb{C}^n$. -/
  z : Fin n → ℂ
  /-- Central coordinate $s \in \mathbb{R}$. -/
  s : ℝ

namespace HeisenbergGroup

/-- Equivalence between `HeisenbergGroup n` and `(Fin n → ℂ) × ℝ`. -/
@[expose]
def equivProd (n : ℕ) : HeisenbergGroup n ≃ (Fin n → ℂ) × ℝ where
  toFun p := (p.z, p.s)
  invFun q := ⟨q.1, q.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instOne (n : ℕ) : One (HeisenbergGroup n) := ⟨⟨0, 0⟩⟩

instance instMul (n : ℕ) : Mul (HeisenbergGroup n) :=
  ⟨fun p q => ⟨p.z + q.z, p.s + q.s + (1 / 2 : ℝ) * heisenbergSymplectic p.z q.z⟩⟩

instance instInv (n : ℕ) : Inv (HeisenbergGroup n) :=
  ⟨fun p => ⟨-p.z, -p.s⟩⟩

@[simp] theorem one_z {n : ℕ} : (1 : HeisenbergGroup n).z = 0 := rfl
@[simp] theorem one_s {n : ℕ} : (1 : HeisenbergGroup n).s = 0 := rfl
@[simp] theorem mul_z {n : ℕ} (p q : HeisenbergGroup n) : (p * q).z = p.z + q.z := rfl
@[simp] theorem mul_s {n : ℕ} (p q : HeisenbergGroup n) :
    (p * q).s = p.s + q.s + (1 / 2 : ℝ) * heisenbergSymplectic p.z q.z := rfl
@[simp] theorem inv_z {n : ℕ} (p : HeisenbergGroup n) : p⁻¹.z = -p.z := rfl
@[simp] theorem inv_s {n : ℕ} (p : HeisenbergGroup n) : p⁻¹.s = -p.s := rfl

instance instGroup (n : ℕ) : Group (HeisenbergGroup n) where
  mul_assoc a b c := by
    ext j
    · simp [add_assoc]
    · simp only [mul_s, mul_z, heisenbergSymplectic_add_left, heisenbergSymplectic_add_right]
      ring
  one_mul a := by
    ext j <;> simp
  mul_one a := by
    ext j <;> simp
  inv_mul_cancel a := by
    ext j
    · simp
    · simp [heisenbergSymplectic_neg_left]

instance instTopologicalSpace (n : ℕ) : TopologicalSpace (HeisenbergGroup n) :=
  TopologicalSpace.induced (equivProd n) inferInstance

/-- Homeomorphism between `HeisenbergGroup n` and `(Fin n → ℂ) × ℝ`. -/
def homeomorphProd (n : ℕ) : HeisenbergGroup n ≃ₜ (Fin n → ℂ) × ℝ where
  toEquiv := equivProd n
  continuous_toFun := continuous_induced_dom
  continuous_invFun := continuous_induced_rng.mpr continuous_id

@[simp]
theorem homeomorphProd_apply (n : ℕ) (p : HeisenbergGroup n) :
    homeomorphProd n p = (p.z, p.s) := by rfl

@[simp]
theorem homeomorphProd_symm_apply (n : ℕ) (q : (Fin n → ℂ) × ℝ) :
    (homeomorphProd n).symm q = ⟨q.1, q.2⟩ := by rfl

theorem continuous_z (n : ℕ) : Continuous (fun p : HeisenbergGroup n => p.z) :=
  continuous_fst.comp (homeomorphProd n).continuous

theorem continuous_s (n : ℕ) : Continuous (fun p : HeisenbergGroup n => p.s) :=
  continuous_snd.comp (homeomorphProd n).continuous

instance instT2Space (n : ℕ) : T2Space (HeisenbergGroup n) :=
  (homeomorphProd n).symm.t2Space

instance instSecondCountableTopology (n : ℕ) : SecondCountableTopology (HeisenbergGroup n) :=
  (homeomorphProd n).secondCountableTopology

instance instIsTopologicalGroup (n : ℕ) : IsTopologicalGroup (HeisenbergGroup n) where
  continuous_mul := by
    rw [continuous_induced_rng]
    have hprod : Continuous (fun p : HeisenbergGroup n => equivProd n p) :=
      (homeomorphProd n).continuous
    have hz1 : Continuous (fun p : HeisenbergGroup n × HeisenbergGroup n => p.1.z) :=
      (continuous_fst.comp hprod).comp continuous_fst
    have hz2 : Continuous (fun p : HeisenbergGroup n × HeisenbergGroup n => p.2.z) :=
      (continuous_fst.comp hprod).comp continuous_snd
    have hs1 : Continuous (fun p : HeisenbergGroup n × HeisenbergGroup n => p.1.s) :=
      (continuous_snd.comp hprod).comp continuous_fst
    have hs2 : Continuous (fun p : HeisenbergGroup n × HeisenbergGroup n => p.2.s) :=
      (continuous_snd.comp hprod).comp continuous_snd
    refine Continuous.prodMk (hz1.add hz2) ((hs1.add hs2).add (continuous_const.mul ?_))
    dsimp only [heisenbergSymplectic]
    fun_prop
  continuous_inv := by
    rw [continuous_induced_rng]
    have hprod : Continuous (fun p : HeisenbergGroup n => equivProd n p) :=
      (homeomorphProd n).continuous
    exact (continuous_fst.comp hprod).neg.prodMk (continuous_snd.comp hprod).neg

instance instMeasurableSpace (n : ℕ) : MeasurableSpace (HeisenbergGroup n) :=
  MeasurableSpace.comap (equivProd n)
    (inferInstance : MeasurableSpace ((Fin n → ℂ) × ℝ))

instance instBorelSpace (n : ℕ) : BorelSpace (HeisenbergGroup n) where
  measurable_eq := by
    have hb : borel (HeisenbergGroup n) =
        MeasurableSpace.comap (equivProd n) (borel ((Fin n → ℂ) × ℝ)) := borel_comap
    change instMeasurableSpace n = borel (HeisenbergGroup n)
    rw [hb, instMeasurableSpace, BorelSpace.measurable_eq (α := (Fin n → ℂ) × ℝ)]

/-- Measurable equivalence between `HeisenbergGroup n` and `(Fin n → ℂ) × ℝ`. -/
def measurableEquivProd (n : ℕ) : HeisenbergGroup n ≃ᵐ (Fin n → ℂ) × ℝ where
  toEquiv := equivProd n
  measurable_toFun := comap_measurable _
  measurable_invFun := by
    intro s hs
    obtain ⟨t, ht, rfl⟩ := hs
    exact ht.preimage measurable_id

@[simp]
theorem measurableEquivProd_apply (n : ℕ) (p : HeisenbergGroup n) :
    measurableEquivProd n p = (p.z, p.s) := by rfl

@[simp]
theorem measurableEquivProd_symm_apply (n : ℕ) (q : (Fin n → ℂ) × ℝ) :
    (measurableEquivProd n).symm q = ⟨q.1, q.2⟩ := by rfl

theorem measurable_z (n : ℕ) : Measurable (fun p : HeisenbergGroup n => p.z) :=
  measurable_fst.comp (measurableEquivProd n).measurable

theorem measurable_s (n : ℕ) : Measurable (fun p : HeisenbergGroup n => p.s) :=
  measurable_snd.comp (measurableEquivProd n).measurable

instance instMeasureSpace (n : ℕ) : MeasureSpace (HeisenbergGroup n) where
  volume := Measure.map (measurableEquivProd n).symm volume

theorem volume_def (n : ℕ) :
    (volume : Measure (HeisenbergGroup n)) = Measure.map (measurableEquivProd n).symm volume :=
  rfl

theorem measurePreserving_equivProd (n : ℕ) :
    MeasurePreserving (measurableEquivProd n) volume volume := by
  refine ⟨(measurableEquivProd n).measurable, ?_⟩
  rw [volume_def, Measure.map_map (measurableEquivProd n).measurable
    (measurableEquivProd n).symm.measurable]
  simp

theorem measurePreserving_equivProd_symm (n : ℕ) :
    MeasurePreserving (measurableEquivProd n).symm volume volume :=
  (measurePreserving_equivProd n).symm

/-- Non-isotropic Carnot dilation $\delta_r(z, s) = (r z, r^2 s)$ (`main.tex:112`). -/
@[expose]
def dilation {n : ℕ} (r : ℝ) (p : HeisenbergGroup n) : HeisenbergGroup n :=
  ⟨fun j => (r : ℂ) * p.z j, r ^ 2 * p.s⟩

/-- Homogeneous Korányi norm $|(z, s)| = (|z|^4 + s^2)^{1/4}$ (`main.tex:111-112`). -/
@[expose]
def koranyiNorm {n : ℕ} (p : HeisenbergGroup n) : ℝ :=
  (heisenbergNormSq p.z ^ 2 + p.s ^ 2) ^ (1 / 4 : ℝ)

theorem koranyiNorm_nonneg {n : ℕ} (p : HeisenbergGroup n) : 0 ≤ koranyiNorm p :=
  Real.rpow_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) _

end HeisenbergGroup

/-! ### 2. Group Convolution, Central Fourier Transform, and Twisted Convolution -/

/-- Group convolution on $H^n$: $(f * g)(z, s) = \int_{H^n} f((z, s) q^{-1}) g(q)\,dq$
(`main.tex:117-118`, `main.tex:219`). -/
@[expose]
def heisenbergConv {n : ℕ} (f g : HeisenbergGroup n → ℂ) (p : HeisenbergGroup n) : ℂ :=
  ∫ q : HeisenbergGroup n, f (p * q⁻¹) * g q

/-- Central Fourier transform in the $s$ variable:
$g^\lambda(z) = \int_{-\infty}^\infty g(z, s) e^{i s \lambda}\,ds$ (`main.tex:217`). -/
@[expose]
def centralFourier {n : ℕ} (g : HeisenbergGroup n → ℂ) (lam : ℂ) (z : Fin n → ℂ) : ℂ :=
  ∫ s : ℝ, g ⟨z, s⟩ * Complex.exp (Complex.I * (s : ℂ) * lam)

theorem centralFourier_def {n : ℕ} (g : HeisenbergGroup n → ℂ) (lam : ℂ) (z : Fin n → ℂ) :
    centralFourier g lam z = ∫ s : ℝ, g ⟨z, s⟩ * Complex.exp (Complex.I * (s : ℂ) * lam) := rfl

/-- $\lambda$-twisted convolution on $\mathbb{C}^n$:
$(\varphi *_\lambda \psi)(z) = \int_{\mathbb{C}^n} e^{i\lambda \mathrm{Im}(z\overline{w})/2}
\varphi(z - w)\psi(w)\,dw$ (`main.tex:223`). -/
@[expose]
def twistedConv {n : ℕ} (lam : ℝ) (φ ψ : (Fin n → ℂ) → ℂ) (z : Fin n → ℂ) : ℂ :=
  ∫ w : Fin n → ℂ,
    Complex.exp (Complex.I * (lam : ℂ) * ((heisenbergSymplectic z w / 2 : ℝ) : ℂ)) *
      φ (z - w) * ψ w

/-! ### 3. Schrödinger Representation, Weyl Transform, and Group Fourier Transform -/

/-- The Hilbert space $L^2(\mathbb{R}^n, \mathbb{C})$ on which $\pi_\lambda$ acts
(`main.tex:129`). -/
abbrev L2Rn (n : ℕ) := Lp ℂ 2 (volume : Measure (Fin n → ℝ))

/-- Pointwise formula for the Schrödinger representation $\pi_\lambda(z, s) \varphi(x)$ with
$z = u + i v$ ($u, v \in \mathbb{R}^n$):
$$(\pi_\lambda(z, s)\varphi)(x) =
  e^{i\lambda s} e^{i\lambda (u\cdot x + \frac{1}{2} u\cdot v)} \varphi(x + v).$$
(`main.tex:128-132`, `main.tex:241`). -/
@[expose]
def schrodingerApply {n : ℕ} (lam : ℝ) (p : HeisenbergGroup n) (φ : (Fin n → ℝ) → ℂ)
    (x : Fin n → ℝ) : ℂ :=
  let u : Fin n → ℝ := fun j => (p.z j).re
  let v : Fin n → ℝ := fun j => (p.z j).im
  let uv : ℝ := ∑ j : Fin n, u j * v j
  let ux : ℝ := ∑ j : Fin n, u j * x j
  Complex.exp (Complex.I * (lam : ℂ) * ((p.s + ux + uv / 2 : ℝ) : ℂ)) * φ (x + v)

theorem schrodingerApply_def {n : ℕ} (lam : ℝ) (p : HeisenbergGroup n) (φ : (Fin n → ℝ) → ℂ)
    (x : Fin n → ℝ) :
    schrodingerApply lam p φ x =
      Complex.exp (Complex.I * (lam : ℂ) *
        ((p.s + (∑ j : Fin n, (p.z j).re * x j) +
          (∑ j : Fin n, (p.z j).re * (p.z j).im) / 2 : ℝ) : ℂ)) *
        φ (x + fun j => (p.z j).im) := rfl

private lemma norm_schrodingerPhase {n : ℕ} (lam : ℝ) (p : HeisenbergGroup n) (x : Fin n → ℝ) :
    ‖Complex.exp (Complex.I * (lam : ℂ) *
      ((p.s + (∑ j : Fin n, (p.z j).re * x j) +
        (∑ j : Fin n, (p.z j).re * (p.z j).im) / 2 : ℝ) : ℂ))‖ = 1 := by
  have h : Complex.I * (lam : ℂ) *
      ((p.s + (∑ j : Fin n, (p.z j).re * x j) +
        (∑ j : Fin n, (p.z j).re * (p.z j).im) / 2 : ℝ) : ℂ) =
      (((lam * (p.s + (∑ j : Fin n, (p.z j).re * x j) +
        (∑ j : Fin n, (p.z j).re * (p.z j).im) / 2) : ℝ) : ℂ)) * Complex.I := by
    push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

private lemma memLp_schrodingerApply {n : ℕ} (lam : ℝ) (p : HeisenbergGroup n) (φ : L2Rn n) :
    MemLp (schrodingerApply lam p (fun x => φ x)) 2 (volume : Measure (Fin n → ℝ)) := by
  let v : Fin n → ℝ := fun j => (p.z j).im
  have hshift : MeasurePreserving (fun x : Fin n → ℝ => x + v) volume volume :=
    measurePreserving_add_right volume v
  have hφ_mem : MemLp (fun x => φ (x + v)) 2 (volume : Measure (Fin n → ℝ)) :=
    (Lp.memLp φ).comp_measurePreserving hshift
  have hmeas_phase : Measurable (fun x : Fin n → ℝ =>
      Complex.exp (Complex.I * (lam : ℂ) *
        ((p.s + (∑ j : Fin n, (p.z j).re * x j) +
          (∑ j : Fin n, (p.z j).re * (p.z j).im) / 2 : ℝ) : ℂ))) := by
    refine Complex.continuous_exp.measurable.comp ?_
    refine measurable_const.mul (Complex.measurable_ofReal.comp ?_)
    refine ((measurable_const.add ?_).add measurable_const)
    exact Finset.measurable_sum _ fun j _ => measurable_const.mul (measurable_pi_apply j)
  have hmeas_all : AEStronglyMeasurable (schrodingerApply lam p (fun x => φ x)) volume :=
    hmeas_phase.aestronglyMeasurable.mul hφ_mem.aestronglyMeasurable
  have heq : eLpNorm (schrodingerApply lam p (fun x => φ x)) 2 volume =
      eLpNorm (fun x => φ (x + v)) 2 volume := by
    refine eLpNorm_congr_norm_ae hmeas_all hφ_mem.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => ?_)
    dsimp only [schrodingerApply, v]
    rw [norm_mul, norm_schrodingerPhase, one_mul]
  rw [MemLp, heq]
  exact hφ_mem.eLpNorm_lt_top

/-- The Schrödinger unitary representation $\pi_\lambda(z, s) \in \mathcal{B}(L^2(\mathbb{R}^n))$
(`main.tex:128-132`). -/
def schrodingerRep (n : ℕ) (lam : ℝ) (p : HeisenbergGroup n) : L2Rn n →L[ℂ] L2Rn n :=
  LinearMap.mkContinuous
    { toFun := fun φ =>
        (memLp_schrodingerApply lam p φ).toLp (schrodingerApply lam p (fun x => φ x))
      map_add' := fun φ ψ => by
        refine Lp.ext ?_
        have hsum : (fun x => (φ + ψ : L2Rn n) x) =ᵐ[volume] fun x => φ x + ψ x :=
          Lp.coeFn_add φ ψ
        have hadd := MemLp.coeFn_toLp (memLp_schrodingerApply lam p (φ + ψ))
        have h1 := MemLp.coeFn_toLp (memLp_schrodingerApply lam p φ)
        have h2 := MemLp.coeFn_toLp (memLp_schrodingerApply lam p ψ)
        have hcoe := Lp.coeFn_add
          ((memLp_schrodingerApply lam p φ).toLp (schrodingerApply lam p (fun x => φ x)))
          ((memLp_schrodingerApply lam p ψ).toLp (schrodingerApply lam p (fun x => ψ x)))
        let v : Fin n → ℝ := fun j => (p.z j).im
        have hshift : MeasurePreserving (fun x : Fin n → ℝ => x + v) volume volume :=
          measurePreserving_add_right volume v
        have hsum_v : (fun x => (φ + ψ : L2Rn n) (x + v)) =ᵐ[volume]
            fun x => φ (x + v) + ψ (x + v) :=
          hshift.quasiMeasurePreserving.ae_eq_comp hsum
        filter_upwards [hadd, h1, h2, hcoe, hsum_v] with x hx h1x h2x hcoex hsvx
        change (MemLp.toLp _ (memLp_schrodingerApply lam p (φ + ψ))) x =
          (MemLp.toLp _ (memLp_schrodingerApply lam p φ) +
            MemLp.toLp _ (memLp_schrodingerApply lam p ψ)) x
        rw [hx, hcoex]
        simp only [Pi.add_apply]
        rw [h1x, h2x]
        simp only [schrodingerApply]
        change _ * (φ + ψ) (x + v) = _ * φ (x + v) + _ * ψ (x + v)
        have hsvx' : (φ + ψ) (x + v) = φ (x + v) + ψ (x + v) := hsvx
        rw [hsvx', mul_add]
      map_smul' := fun c φ => by
        refine Lp.ext ?_
        rw [RingHom.id_apply]
        have hsmul : (fun x => (c • φ : L2Rn n) x) =ᵐ[volume] fun x => c • φ x :=
          Lp.coeFn_smul c φ
        have h1 := MemLp.coeFn_toLp (memLp_schrodingerApply lam p (c • φ))
        have h2 := MemLp.coeFn_toLp (memLp_schrodingerApply lam p φ)
        have hcoe := Lp.coeFn_smul c
          ((memLp_schrodingerApply lam p φ).toLp (schrodingerApply lam p (fun x => φ x)))
        let v : Fin n → ℝ := fun j => (p.z j).im
        have hshift : MeasurePreserving (fun x : Fin n → ℝ => x + v) volume volume :=
          measurePreserving_add_right volume v
        have hsmul_v : (fun x => (c • φ : L2Rn n) (x + v)) =ᵐ[volume] fun x => c • φ (x + v) :=
          hshift.quasiMeasurePreserving.ae_eq_comp hsmul
        filter_upwards [h1, h2, hcoe, hsmul_v] with x h1x h2x hcoex hsvx
        change (MemLp.toLp _ (memLp_schrodingerApply lam p (c • φ))) x =
          (c • MemLp.toLp _ (memLp_schrodingerApply lam p φ)) x
        rw [h1x, hcoex]
        simp only [Pi.smul_apply, smul_eq_mul]
        rw [h2x]
        simp only [schrodingerApply]
        change _ * (c • φ) (x + v) = c * (_ * φ (x + v))
        have hsvx' : (c • φ) (x + v) = c • φ (x + v) := hsvx
        rw [hsvx', smul_eq_mul, mul_left_comm] }
    1
    (fun φ => by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [one_mul, Lp.norm_toLp]
      let v : Fin n → ℝ := fun j => (p.z j).im
      have hshift : MeasurePreserving (fun x : Fin n → ℝ => x + v) volume volume :=
        measurePreserving_add_right volume v
      have hφ_mem : MemLp (fun x => φ (x + v)) 2 volume :=
        (Lp.memLp φ).comp_measurePreserving hshift
      have heq : eLpNorm (schrodingerApply lam p (fun x => φ x)) 2 volume =
          eLpNorm (fun x => φ (x + v)) 2 volume := by
        refine eLpNorm_congr_norm_ae (memLp_schrodingerApply lam p φ).aestronglyMeasurable
          hφ_mem.aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
        dsimp only [schrodingerApply, v]
        rw [norm_mul, norm_schrodingerPhase, one_mul]
      rw [heq]
      change (eLpNorm ((fun x => φ x) ∘ (fun x => x + v)) 2 volume).toReal ≤ ‖φ‖
      rw [eLpNorm_comp_measurePreserving (Lp.aestronglyMeasurable φ) hshift]
      exact le_rfl)

theorem schrodingerRep_coeFn {n : ℕ} (lam : ℝ) (p : HeisenbergGroup n) (φ : L2Rn n) :
    (schrodingerRep n lam p φ : (Fin n → ℝ) → ℂ) =ᵐ[volume]
      schrodingerApply lam p (fun x => φ x) :=
  MemLp.coeFn_toLp (memLp_schrodingerApply lam p φ)

theorem schrodingerRep_opNorm_le {n : ℕ} (lam : ℝ) (p : HeisenbergGroup n) :
    ‖schrodingerRep n lam p‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

theorem schrodingerRep_norm_le {n : ℕ} (lam : ℝ) (p : HeisenbergGroup n) (φ : L2Rn n) :
    ‖schrodingerRep n lam p φ‖ ≤ ‖φ‖ :=
  (ContinuousLinearMap.le_opNorm _ φ).trans
    (mul_le_of_le_one_left (norm_nonneg _) (schrodingerRep_opNorm_le lam p))

theorem schrodingerRep_one {n : ℕ} (lam : ℝ) :
    schrodingerRep n lam 1 = ContinuousLinearMap.id ℂ (L2Rn n) := by
  ext φ
  rw [ContinuousLinearMap.id_apply]
  filter_upwards [schrodingerRep_coeFn lam 1 φ] with x hx
  rw [hx]
  simp only [schrodingerApply, HeisenbergGroup.one_z, HeisenbergGroup.one_s, Pi.zero_apply,
    Complex.zero_re, Complex.zero_im, zero_mul, Finset.sum_const_zero, zero_div,
    add_zero, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul]
  have hz : (fun j : Fin n => (0 : ℝ)) = 0 := rfl
  rw [hz, add_zero]

theorem schrodingerRep_mul {n : ℕ} (lam : ℝ) (p q : HeisenbergGroup n) :
    schrodingerRep n lam (p * q) = (schrodingerRep n lam p).comp (schrodingerRep n lam q) := by
  ext φ
  rw [ContinuousLinearMap.comp_apply]
  have h1 := schrodingerRep_coeFn lam (p * q) φ
  have h2 := schrodingerRep_coeFn lam p (schrodingerRep n lam q φ)
  have h3 := schrodingerRep_coeFn lam q φ
  let v₁ : Fin n → ℝ := fun j => (p.z j).im
  have hshift : MeasurePreserving (fun x : Fin n → ℝ => x + v₁) volume volume :=
    measurePreserving_add_right volume v₁
  have h3v := hshift.quasiMeasurePreserving.ae_eq_comp h3
  filter_upwards [h1, h2, h3v] with x hx1 hx2 hx3
  rw [hx1, hx2]
  have hx3' : (schrodingerRep n lam q φ) (x + v₁) =
      schrodingerApply lam q (fun y => φ y) (x + v₁) := hx3
  change schrodingerApply lam (p * q) (fun y => φ y) x =
    schrodingerApply lam p (fun y => (schrodingerRep n lam q φ) y) x
  dsimp only [schrodingerApply]
  rw [show (fun j => (p.z j).im) = v₁ from rfl, hx3']
  simp only [schrodingerApply, HeisenbergGroup.mul_z, HeisenbergGroup.mul_s, Pi.add_apply,
    Complex.add_re, Complex.add_im]
  have hsym : heisenbergSymplectic p.z q.z =
      ∑ j : Fin n, ((q.z j).re * (p.z j).im - (p.z j).re * (q.z j).im) := by
    simp only [heisenbergSymplectic, Complex.mul_im, Complex.conj_re, Complex.conj_im]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [show x + (fun j => (p.z j).im + (q.z j).im) =
      (x + v₁) + (fun j => (q.z j).im) by ext j; dsimp [v₁]; ring]
  rw [← mul_assoc, ← Complex.exp_add]
  congr 2
  rw [← mul_add, ← Complex.ofReal_add]
  congr 2
  simp only [hsym, v₁, add_mul, mul_add, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  ring

private lemma l2_norm_sq_eq_integral {n : ℕ} (φ : L2Rn n) :
    ‖φ‖ ^ 2 = ∫ x : Fin n → ℝ, ‖φ x‖ ^ 2 := by
  have h1 : ((‖φ‖ ^ 2 : ℝ) : ℂ) = ⟪φ, φ⟫_ℂ := by
    rw [inner_self_eq_norm_sq_to_K]
    norm_cast
  rw [MeasureTheory.L2.inner_def] at h1
  have hre := congrArg Complex.re h1
  rw [Complex.ofReal_re] at hre
  rw [hre]
  have hinter : (fun x : Fin n → ℝ => ⟪φ x, φ x⟫_ℂ) =
      fun x : Fin n → ℝ => ((‖φ x‖ ^ 2 : ℝ) : ℂ) := by
    ext x
    rw [inner_self_eq_norm_sq_to_K]
    norm_cast
  rw [hinter]
  have hof : (∫ x : Fin n → ℝ, ((‖φ x‖ ^ 2 : ℝ) : ℂ)) =
      ((∫ x : Fin n → ℝ, ‖φ x‖ ^ 2 : ℝ) : ℂ) :=
    integral_ofReal (f := fun x : Fin n → ℝ => ‖φ x‖ ^ 2)
  rw [hof, Complex.ofReal_re]

private lemma continuous_schrodingerRep_compact {n : ℕ} (lam : ℝ) {g : (Fin n → ℝ) → ℂ}
    (hg_cont : Continuous g) (hg_supp : HasCompactSupport g) (hg_mem : MemLp g 2 volume) :
    Continuous (fun p : HeisenbergGroup n => schrodingerRep n lam p (hg_mem.toLp g)) := by
  rw [continuous_iff_continuousAt]
  intro p₀
  have hnorm_sq : ∀ p : HeisenbergGroup n,
      ‖schrodingerRep n lam p (hg_mem.toLp g) -
        schrodingerRep n lam p₀ (hg_mem.toLp g)‖ ^ 2 =
        ∫ x : Fin n → ℝ,
          ‖schrodingerApply lam p g x - schrodingerApply lam p₀ g x‖ ^ 2 := by
    intro p
    have hdiff : (schrodingerRep n lam p (hg_mem.toLp g) -
        schrodingerRep n lam p₀ (hg_mem.toLp g) : L2Rn n) =ᵐ[volume]
        fun x => schrodingerApply lam p g x - schrodingerApply lam p₀ g x := by
      have hp := schrodingerRep_coeFn lam p (hg_mem.toLp g)
      have hp0 := schrodingerRep_coeFn lam p₀ (hg_mem.toLp g)
      have hsub := Lp.coeFn_sub (schrodingerRep n lam p (hg_mem.toLp g))
        (schrodingerRep n lam p₀ (hg_mem.toLp g))
      have hg_ae := MemLp.coeFn_toLp hg_mem
      let v : Fin n → ℝ := fun j => (p.z j).im
      let v₀ : Fin n → ℝ := fun j => (p₀.z j).im
      have hg_v := (measurePreserving_add_right volume v).quasiMeasurePreserving.ae_eq_comp hg_ae
      have hg_v0 := (measurePreserving_add_right volume v₀).quasiMeasurePreserving.ae_eq_comp hg_ae
      filter_upwards [hsub, hp, hp0, hg_v, hg_v0] with x hx hpx hp0x hgv hgv0
      rw [hx]
      simp only [Pi.sub_apply]
      rw [hpx, hp0x]
      have hgv' : (hg_mem.toLp g) (x + v) = g (x + v) := hgv
      have hgv0' : (hg_mem.toLp g) (x + v₀) = g (x + v₀) := hgv0
      simp only [schrodingerApply]
      rw [show (fun j => (p.z j).im) = v from rfl, hgv',
        show (fun j => (p₀.z j).im) = v₀ from rfl, hgv0']
    rw [l2_norm_sq_eq_integral]
    refine integral_congr_ae ?_
    filter_upwards [hdiff] with x hx
    rw [hx]
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have hsq_tendsto : Tendsto (fun p : HeisenbergGroup n =>
      ‖schrodingerRep n lam p (hg_mem.toLp g) -
        schrodingerRep n lam p₀ (hg_mem.toLp g)‖ ^ 2) (𝓝 p₀) (𝓝 0) := by
    simp_rw [hnorm_sq]
    obtain ⟨C, hC⟩ := hg_supp.exists_bound_of_continuous hg_cont
    have hK_bd : Bornology.IsBounded (tsupport g) := hg_supp.isBounded
    obtain ⟨R, hR⟩ := hK_bd.subset_closedBall 0
    let R' : ℝ := max R 0 + ‖fun j => (p₀.z j).im‖ + 1
    let bound : (Fin n → ℝ) → ℝ :=
      (Metric.closedBall (0 : Fin n → ℝ) R').indicator (fun _ => (2 * C) ^ 2)
    have hbound_int : Integrable bound volume :=
      IntegrableOn.integrable_indicator
        (integrableOn_const (hs := measure_closedBall_lt_top.ne)) measurableSet_closedBall
    let U : Set (HeisenbergGroup n) :=
      {p | ‖(fun j => (p.z j).im) - (fun j => (p₀.z j).im)‖ < 1}
    have hU_open : IsOpen U := by
      refine isOpen_lt ?_ continuous_const
      refine Continuous.norm (Continuous.sub (continuous_pi fun j => ?_) continuous_const)
      exact Complex.continuous_im.comp
        ((continuous_apply j).comp
          (continuous_fst.comp (HeisenbergGroup.homeomorphProd n).continuous))
    have hU_nhds : U ∈ 𝓝 p₀ := hU_open.mem_nhds (by simp [U])
    have hlim_zero : (∫ x : Fin n → ℝ,
        ‖schrodingerApply lam p₀ g x - schrodingerApply lam p₀ g x‖ ^ 2) = 0 := by
      simp
    rw [← hlim_zero]
    refine tendsto_integral_filter_of_dominated_convergence bound ?_ ?_ hbound_int ?_
    · filter_upwards with p
      refine Continuous.aestronglyMeasurable ?_
      have hc (q : HeisenbergGroup n) :
          Continuous (fun x : Fin n → ℝ => schrodingerApply lam q g x) := by
        dsimp only [schrodingerApply]
        fun_prop
      exact (((hc p).sub (hc p₀)).norm).pow 2
    · filter_upwards [hU_nhds] with p hpU
      filter_upwards with x
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      change ‖schrodingerApply lam p g x - schrodingerApply lam p₀ g x‖ ^ 2 ≤
        (Metric.closedBall (0 : Fin n → ℝ) R').indicator (fun _ => (2 * C) ^ 2) x
      by_cases hx : x ∈ Metric.closedBall (0 : Fin n → ℝ) R'
      · rw [Set.indicator_of_mem hx]
        have hb (q : HeisenbergGroup n) : ‖schrodingerApply lam q g x‖ ≤ C := by
          dsimp only [schrodingerApply]
          rw [norm_mul, norm_schrodingerPhase, one_mul]
          exact hC _
        have hsub : ‖schrodingerApply lam p g x - schrodingerApply lam p₀ g x‖ ≤ 2 * C :=
          (norm_sub_le _ _).trans (by linarith [hb p, hb p₀])
        exact pow_le_pow_left₀ (norm_nonneg _) hsub 2
      · rw [Set.indicator_of_notMem hx]
        have hx_gt : R' < ‖x‖ := by
          simpa [Metric.mem_closedBall, dist_zero_right] using hx
        have hU_lt : ‖(fun j => (p.z j).im) - (fun j => (p₀.z j).im)‖ < 1 := hpU
        have hgx1 : g (x + fun j => (p.z j).im) = 0 := by
          by_contra hne
          have hmem : x + (fun j => (p.z j).im) ∈ Metric.closedBall (0 : Fin n → ℝ) R :=
            hR (subset_tsupport _ (Function.mem_support.mpr hne))
          have hnorm_le : ‖x + (fun j => (p.z j).im)‖ ≤ R := by
            simpa [Metric.mem_closedBall, dist_zero_right] using hmem
          have htri : ‖x‖ ≤ ‖x + (fun j => (p.z j).im)‖ + ‖fun j => (p.z j).im‖ := by
            calc ‖x‖ = ‖(x + fun j => (p.z j).im) - (fun j => (p.z j).im)‖ := by simp
              _ ≤ ‖x + fun j => (p.z j).im‖ + ‖fun j => (p.z j).im‖ := norm_sub_le _ _
          have hv : ‖fun j => (p.z j).im‖ ≤ ‖fun j => (p₀.z j).im‖ + 1 := by
            calc ‖fun j => (p.z j).im‖
                = ‖((fun j => (p.z j).im) - (fun j => (p₀.z j).im)) +
                    (fun j => (p₀.z j).im)‖ := by simp
              _ ≤ ‖(fun j => (p.z j).im) - (fun j => (p₀.z j).im)‖ +
                    ‖fun j => (p₀.z j).im‖ := norm_add_le _ _
              _ ≤ 1 + ‖fun j => (p₀.z j).im‖ := by linarith
              _ = ‖fun j => (p₀.z j).im‖ + 1 := add_comm _ _
          linarith [le_max_left R 0]
        have hgx0 : g (x + fun j => (p₀.z j).im) = 0 := by
          by_contra hne
          have hmem : x + (fun j => (p₀.z j).im) ∈ Metric.closedBall (0 : Fin n → ℝ) R :=
            hR (subset_tsupport _ (Function.mem_support.mpr hne))
          have hnorm_le : ‖x + (fun j => (p₀.z j).im)‖ ≤ R := by
            simpa [Metric.mem_closedBall, dist_zero_right] using hmem
          have htri : ‖x‖ ≤ ‖x + (fun j => (p₀.z j).im)‖ + ‖fun j => (p₀.z j).im‖ := by
            calc ‖x‖ = ‖(x + fun j => (p₀.z j).im) - (fun j => (p₀.z j).im)‖ := by simp
              _ ≤ ‖x + fun j => (p₀.z j).im‖ + ‖fun j => (p₀.z j).im‖ := norm_sub_le _ _
          linarith [le_max_left R 0]
        simp [schrodingerApply, hgx1, hgx0]
    · filter_upwards with x
      have hz : Continuous (fun p : HeisenbergGroup n => p.z) :=
        continuous_fst.comp (HeisenbergGroup.homeomorphProd n).continuous
      have hs : Continuous (fun p : HeisenbergGroup n => p.s) :=
        continuous_snd.comp (HeisenbergGroup.homeomorphProd n).continuous
      have hc_p : Continuous (fun p : HeisenbergGroup n => schrodingerApply lam p g x) := by
        dsimp only [schrodingerApply]
        refine Continuous.mul (Complex.continuous_exp.comp ?_) ?_
        · fun_prop
        · refine hg_cont.comp (continuous_const.add (continuous_pi fun j => ?_))
          exact Complex.continuous_im.comp ((continuous_apply j).comp hz)
      have hcont_x : Continuous (fun p : HeisenbergGroup n =>
          ‖schrodingerApply lam p g x - schrodingerApply lam p₀ g x‖ ^ 2) :=
        ((hc_p.sub continuous_const).norm).pow 2
      simpa using (hcont_x.continuousAt (x := p₀)).tendsto
  have hsqrt : Tendsto (fun p : HeisenbergGroup n =>
      Real.sqrt (‖schrodingerRep n lam p (hg_mem.toLp g) -
        schrodingerRep n lam p₀ (hg_mem.toLp g)‖ ^ 2)) (𝓝 p₀) (𝓝 (Real.sqrt 0)) :=
    Real.continuous_sqrt.continuousAt.tendsto.comp hsq_tendsto
  simpa [Real.sqrt_sq (norm_nonneg _)] using hsqrt

theorem continuous_schrodingerRep {n : ℕ} (lam : ℝ) (φ : L2Rn n) :
    Continuous (fun p : HeisenbergGroup n => schrodingerRep n lam p φ) := by
  rw [continuous_iff_continuousAt]
  intro p₀
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨g, hg_supp, hg_dist, hg_cont, hg_mem⟩ :=
    (Lp.memLp φ).exists_hasCompactSupport_eLpNorm_sub_le
      (by norm_num : (2 : ℝ≥0∞) ≠ ∞) (ENNReal.ofReal_pos.mpr (by positivity : 0 < ε / 3)).ne'
  have hφ_sub : ‖φ - hg_mem.toLp g‖ ≤ ε / 3 := by
    have hdiff : (φ - hg_mem.toLp g : L2Rn n) =ᵐ[volume] fun x => φ x - g x := by
      have hsub := Lp.coeFn_sub φ (hg_mem.toLp g)
      have hg_ae := MemLp.coeFn_toLp hg_mem
      filter_upwards [hsub, hg_ae] with x hx hgx
      simp only [Pi.sub_apply] at hx
      rw [hx, hgx]
    rw [Lp.norm_def, eLpNorm_congr_ae hdiff]
    have hle := ENNReal.toReal_mono ENNReal.ofReal_ne_top hg_dist
    rwa [ENNReal.toReal_ofReal (by linarith)] at hle
  have hc :=
    (continuous_schrodingerRep_compact lam hg_cont hg_supp hg_mem).continuousAt (x := p₀)
  have h_nhds := (Metric.tendsto_nhds.mp hc.tendsto) (ε / 3) (by linarith)
  filter_upwards [h_nhds] with p hp
  have h1 : ‖schrodingerRep n lam p φ - schrodingerRep n lam p (hg_mem.toLp g)‖ ≤ ε / 3 := by
    rw [← map_sub]
    exact (schrodingerRep_norm_le lam p _).trans hφ_sub
  have h2 : ‖schrodingerRep n lam p (hg_mem.toLp g) -
      schrodingerRep n lam p₀ (hg_mem.toLp g)‖ < ε / 3 := by
    simpa [dist_eq_norm] using hp
  have h3 : ‖schrodingerRep n lam p₀ (hg_mem.toLp g) - schrodingerRep n lam p₀ φ‖ ≤ ε / 3 := by
    rw [norm_sub_rev, ← map_sub]
    exact (schrodingerRep_norm_le lam p₀ _).trans hφ_sub
  calc dist (schrodingerRep n lam p φ) (schrodingerRep n lam p₀ φ)
      = ‖schrodingerRep n lam p φ - schrodingerRep n lam p₀ φ‖ := dist_eq_norm _ _
    _ ≤ ‖schrodingerRep n lam p φ - schrodingerRep n lam p (hg_mem.toLp g)‖ +
          ‖schrodingerRep n lam p (hg_mem.toLp g) -
            schrodingerRep n lam p₀ (hg_mem.toLp g)‖ +
          ‖schrodingerRep n lam p₀ (hg_mem.toLp g) - schrodingerRep n lam p₀ φ‖ :=
        (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
          (add_le_add_left (norm_sub_le_norm_sub_add_norm_sub _ _ _) _)
    _ < ε / 3 + ε / 3 + ε / 3 := by linarith
    _ = ε := by ring

theorem continuous_schrodingerRep_z {n : ℕ} (lam : ℝ) (φ : L2Rn n) :
    Continuous (fun z : Fin n → ℂ => schrodingerRep n lam ⟨z, 0⟩ φ) := by
  have hmap : Continuous (fun z : Fin n → ℂ => (⟨z, 0⟩ : HeisenbergGroup n)) :=
    (HeisenbergGroup.homeomorphProd n).continuous_invFun.comp
      (continuous_id.prodMk continuous_const)
  exact (continuous_schrodingerRep lam φ).comp hmap

/-- The Weyl transform $\pi_\lambda(g) = \int_{\mathbb{C}^n} g(z) \pi_\lambda(z, 0)\,dz$
for $g \in L^1(\mathbb{C}^n)$ (`main.tex:244`). -/
def weylTransform (n : ℕ) (lam : ℝ) (g : (Fin n → ℂ) → ℂ) : L2Rn n →L[ℂ] L2Rn n :=
  let _ := Classical.propDecidable
  if hg : Integrable g (volume : Measure (Fin n → ℂ)) then
    LinearMap.mkContinuous
      { toFun := fun φ => ∫ z : Fin n → ℂ, g z • schrodingerRep n lam ⟨z, 0⟩ φ
        map_add' := fun φ ψ => by
          have hint (χ : L2Rn n) :
              Integrable (fun z => g z • schrodingerRep n lam ⟨z, 0⟩ χ) volume := by
            refine (hg.norm.mul_const ‖χ‖).mono' ?_ (Filter.Eventually.of_forall fun z => ?_)
            · exact hg.aestronglyMeasurable.smul
                (continuous_schrodingerRep_z lam χ).aestronglyMeasurable
            · change ‖g z • schrodingerRep n lam ⟨z, 0⟩ χ‖ ≤ ‖g z‖ * ‖χ‖
              rw [norm_smul]
              exact mul_le_mul_of_nonneg_left
                (schrodingerRep_norm_le lam ⟨z, 0⟩ χ) (norm_nonneg _)
          simp only [map_add, smul_add]
          exact integral_add (hint φ) (hint ψ)
        map_smul' := fun c φ => by
          simp only [map_smul, smul_comm (g _)]
          rw [RingHom.id_apply, integral_smul] }
      (∫ z : Fin n → ℂ, ‖g z‖)
      (fun φ => by
        calc ‖∫ z : Fin n → ℂ, g z • schrodingerRep n lam ⟨z, 0⟩ φ‖
            ≤ ∫ z : Fin n → ℂ, ‖g z • schrodingerRep n lam ⟨z, 0⟩ φ‖ :=
              norm_integral_le_integral_norm _
          _ ≤ ∫ z : Fin n → ℂ, ‖g z‖ * ‖φ‖ := by
              refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
                (hg.norm.mul_const _) (Filter.Eventually.of_forall fun z => ?_)
              change ‖g z • schrodingerRep n lam ⟨z, 0⟩ φ‖ ≤ ‖g z‖ * ‖φ‖
              rw [norm_smul]
              exact mul_le_mul_of_nonneg_left
                (schrodingerRep_norm_le lam ⟨z, 0⟩ φ) (norm_nonneg _)
          _ = (∫ z : Fin n → ℂ, ‖g z‖) * ‖φ‖ := integral_mul_const _ _)
  else 0

theorem weylTransform_apply {n : ℕ} {lam : ℝ} {g : (Fin n → ℂ) → ℂ}
    (hg : Integrable g (volume : Measure (Fin n → ℂ))) (φ : L2Rn n) :
    weylTransform n lam g φ = ∫ z : Fin n → ℂ, g z • schrodingerRep n lam ⟨z, 0⟩ φ := by
  dsimp only [weylTransform]
  split_ifs
  rfl

/-- The group Fourier transform $\widehat{f}(\lambda) = \pi_\lambda(f) =
\int_{H^n} f(z, s) \pi_\lambda(z, s)\,dz\,ds$ for $f \in L^1(H^n)$ (`main.tex:130-132`). -/
def groupFourierTransform (n : ℕ) (f : HeisenbergGroup n → ℂ) (lam : ℝ) :
    L2Rn n →L[ℂ] L2Rn n :=
  let _ := Classical.propDecidable
  if hf : Integrable f (volume : Measure (HeisenbergGroup n)) then
    LinearMap.mkContinuous
      { toFun := fun φ => ∫ p : HeisenbergGroup n, f p • schrodingerRep n lam p φ
        map_add' := fun φ ψ => by
          have hint (χ : L2Rn n) :
              Integrable (fun p => f p • schrodingerRep n lam p χ) volume := by
            refine (hf.norm.mul_const ‖χ‖).mono' ?_ (Filter.Eventually.of_forall fun p => ?_)
            · exact hf.aestronglyMeasurable.smul
                (continuous_schrodingerRep lam χ).aestronglyMeasurable
            · change ‖f p • schrodingerRep n lam p χ‖ ≤ ‖f p‖ * ‖χ‖
              rw [norm_smul]
              exact mul_le_mul_of_nonneg_left (schrodingerRep_norm_le lam p χ) (norm_nonneg _)
          simp only [map_add, smul_add]
          exact integral_add (hint φ) (hint ψ)
        map_smul' := fun c φ => by
          simp only [map_smul, smul_comm (f _)]
          rw [RingHom.id_apply, integral_smul] }
      (∫ p : HeisenbergGroup n, ‖f p‖)
      (fun φ => by
        calc ‖∫ p : HeisenbergGroup n, f p • schrodingerRep n lam p φ‖
            ≤ ∫ p : HeisenbergGroup n, ‖f p • schrodingerRep n lam p φ‖ :=
              norm_integral_le_integral_norm _
          _ ≤ ∫ p : HeisenbergGroup n, ‖f p‖ * ‖φ‖ := by
              refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
                (hf.norm.mul_const _) (Filter.Eventually.of_forall fun p => ?_)
              change ‖f p • schrodingerRep n lam p φ‖ ≤ ‖f p‖ * ‖φ‖
              rw [norm_smul]
              exact mul_le_mul_of_nonneg_left (schrodingerRep_norm_le lam p φ) (norm_nonneg _)
          _ = (∫ p : HeisenbergGroup n, ‖f p‖) * ‖φ‖ := integral_mul_const _ _)
  else 0

theorem groupFourierTransform_apply {n : ℕ} {f : HeisenbergGroup n → ℂ} {lam : ℝ}
    (hf : Integrable f (volume : Measure (HeisenbergGroup n))) (φ : L2Rn n) :
    groupFourierTransform n f lam φ = ∫ p : HeisenbergGroup n, f p • schrodingerRep n lam p φ := by
  dsimp only [groupFourierTransform]
  split_ifs
  rfl

/-! ### 4. Hermite Functions $\Phi_\alpha$, $\Phi_\alpha^\lambda$, and Hilbert–Schmidt Operators -/

/-- One-dimensional normalized Hermite function
$\Phi_k(x) = (k! \sqrt{\pi})^{-1/2} He_k(\sqrt{2} x) e^{-x^2/2}$, where $He_k = \mathrm{hermite}\,k$
is Mathlib's probabilists' Hermite polynomial (`Polynomial.hermite`). It satisfies
$(-\frac{d^2}{dx^2} + x^2)\Phi_k = (2k + 1)\Phi_k$ and $\|\Phi_k\|_{L^2(\mathbb{R})} = 1$. -/
@[expose]
def hermiteFun1D (k : ℕ) (x : ℝ) : ℝ :=
  (Real.sqrt ((k.factorial : ℝ) * Real.sqrt Real.pi))⁻¹ *
    Polynomial.aeval (Real.sqrt 2 * x) (Polynomial.hermite k) *
    Real.exp (-(x ^ 2 / 2))

theorem hermiteFun1D_def (k : ℕ) (x : ℝ) :
    hermiteFun1D k x =
      (Real.sqrt ((k.factorial : ℝ) * Real.sqrt Real.pi))⁻¹ *
        Polynomial.aeval (Real.sqrt 2 * x) (Polynomial.hermite k) *
        Real.exp (-(x ^ 2 / 2)) := rfl

/-- $n$-dimensional normalized Hermite function
$\Phi_\alpha(x) = \prod_{j=1}^n \Phi_{\alpha_j}(x_j)$ (`main.tex:295`). -/
@[expose]
def hermiteFun (n : ℕ) (α : Fin n → ℕ) (x : Fin n → ℝ) : ℝ :=
  ∏ j : Fin n, hermiteFun1D (α j) (x j)

theorem hermiteFun_def (n : ℕ) (α : Fin n → ℕ) (x : Fin n → ℝ) :
    hermiteFun n α x = ∏ j : Fin n, hermiteFun1D (α j) (x j) := rfl

/-- Rescaled $n$-dimensional Hermite function $\Phi_\alpha^\lambda(x) =
|\lambda|^{n/4} \Phi_\alpha(|\lambda|^{1/2} x)$ (`main.tex:296`), which is an eigenfunction of
$H(\lambda) = -\Delta + \lambda^2 |x|^2$ with eigenvalue $(2|\alpha| + n)|\lambda|$. -/
@[expose]
def hermiteFunScaled (n : ℕ) (lam : ℝ) (α : Fin n → ℕ) (x : Fin n → ℝ) : ℝ :=
  (Real.sqrt (Real.sqrt |lam|)) ^ n * hermiteFun n α (fun j => Real.sqrt |lam| * x j)

theorem hermiteFunScaled_def (n : ℕ) (lam : ℝ) (α : Fin n → ℕ) (x : Fin n → ℝ) :
    hermiteFunScaled n lam α x =
      (Real.sqrt (Real.sqrt |lam|)) ^ n * hermiteFun n α (fun j => Real.sqrt |lam| * x j) := rfl

/-- Multi-index degree $|\alpha| = \sum_{j=1}^n \alpha_j$. -/
@[expose]
def multiIndexLen {n : ℕ} (α : Fin n → ℕ) : ℕ :=
  ∑ j : Fin n, α j

theorem multiIndexLen_def {n : ℕ} (α : Fin n → ℕ) :
    multiIndexLen α = ∑ j : Fin n, α j := rfl

/-- Hermite eigenfunction $\Phi_\alpha^\lambda$ embedded in $L^2(\mathbb{R}^n)$, defined as its
$L^2$-class when $\lambda \neq 0$ (and $0$ when $\lambda = 0$). -/
def hermiteFunLp (n : ℕ) (lam : ℝ) (α : Fin n → ℕ) : L2Rn n :=
  let _ := Classical.propDecidable
  if h : MemLp (fun x : Fin n → ℝ => (hermiteFunScaled n lam α x : ℂ)) 2 volume then
    h.toLp _
  else 0

theorem hermiteFunLp_eq_toLp {n : ℕ} {lam : ℝ} {α : Fin n → ℕ}
    (h : MemLp (fun x : Fin n → ℝ => (hermiteFunScaled n lam α x : ℂ)) 2 volume) :
    hermiteFunLp n lam α = h.toLp _ := by
  dsimp only [hermiteFunLp]
  split_ifs <;> rfl

/-- An operator $T \in \mathcal{B}(L^2(\mathbb{R}^n))$ is **Hilbert–Schmidt** with respect to the
normalized Hermite orthonormal basis $\{\Phi_\alpha\}$ if
$\sum_\alpha \|T \Phi_\alpha\|_2^2 < \infty$ (`main.tex:140`, `main.tex:251`). -/
@[expose]
def IsHilbertSchmidt (n : ℕ) (T : L2Rn n →L[ℂ] L2Rn n) : Prop :=
  Summable (fun α : Fin n → ℕ => ‖T (hermiteFunLp n 1 α)‖ ^ 2)

theorem isHilbertSchmidt_iff {n : ℕ} (T : L2Rn n →L[ℂ] L2Rn n) :
    IsHilbertSchmidt n T ↔ Summable (fun α : Fin n → ℕ => ‖T (hermiteFunLp n 1 α)‖ ^ 2) :=
  Iff.rfl

/-- The Hilbert–Schmidt norm squared
$\|T\|_{\mathrm{HS}}^2 = \sum_\alpha \|T \Phi_\alpha\|_2^2$. -/
@[expose]
def hilbertSchmidtNormSq (n : ℕ) (T : L2Rn n →L[ℂ] L2Rn n) : ℝ :=
  ∑' α : Fin n → ℕ, ‖T (hermiteFunLp n 1 α)‖ ^ 2

theorem hilbertSchmidtNormSq_def (n : ℕ) (T : L2Rn n →L[ℂ] L2Rn n) :
    hilbertSchmidtNormSq n T = ∑' α : Fin n → ℕ, ‖T (hermiteFunLp n 1 α)‖ ^ 2 := rfl

/-- For $\lambda \neq 0$ and $b > 0$, the unbounded operator $A e^{b H(\lambda)}$ (initially defined
on finite linear combinations of $\Phi_\alpha^{|\lambda|}$, `main.tex:134-135`) extends to a
Hilbert–Schmidt operator on $L^2(\mathbb{R}^n)$ iff there exists a Hilbert–Schmidt operator
$T \in \mathcal{B}(L^2(\mathbb{R}^n))$ satisfying
$T \Phi_\alpha^{|\lambda|} = e^{b(2|\alpha|+n)|\lambda|} A \Phi_\alpha^{|\lambda|}$ for all
multi-indices $\alpha$ (`main.tex:140`, `main.tex:251`). -/
@[expose]
def IsHilbertSchmidtExpWeighted (n : ℕ) (lam b : ℝ) (A : L2Rn n →L[ℂ] L2Rn n) : Prop :=
  ∃ T : L2Rn n →L[ℂ] L2Rn n, IsHilbertSchmidt n T ∧
    ∀ α : Fin n → ℕ,
      T (hermiteFunLp n |lam| α) =
        (Real.exp (b * ((2 * multiIndexLen α + n : ℕ) : ℝ) * |lam|) : ℂ) •
          A (hermiteFunLp n |lam| α)

/-! ### 5. The Gaveau–Hulanicki Heat Kernel $p_t(z, s)$ -/

/-- Integrand of the Gaveau–Hulanicki central Fourier inversion formula (`main.tex:199`) for the
sublaplacian heat kernel $p_t(z, s)$:
$$(2\pi)^{-1} e^{-i s \lambda} (4\pi)^{-n}
  \left(\frac{\lambda}{\sinh(t\lambda)}\right)^n
  \exp\!\left(-\frac{1}{4}\lambda\coth(t\lambda)|z|^2\right),$$
with removable singularity at $\lambda = 0$ given by $t^{-1}$. -/
@[expose]
def heatKernelIntegrand (n : ℕ) (t : ℝ) (z : Fin n → ℂ) (s : ℝ) (lam : ℂ) : ℂ :=
  (2 * Real.pi : ℂ)⁻¹ * Complex.exp (-Complex.I * (s : ℂ) * lam) *
    ((4 * Real.pi : ℂ)⁻¹) ^ n *
    (if lam = 0 then (t : ℂ)⁻¹ else lam / Complex.sinh ((t : ℂ) * lam)) ^ n *
    Complex.exp (-(1 / 4 : ℂ) *
      (if lam = 0 then (t : ℂ)⁻¹ else
        lam * Complex.cosh ((t : ℂ) * lam) / Complex.sinh ((t : ℂ) * lam)) *
      (heisenbergNormSq z : ℂ))

theorem heatKernelIntegrand_def (n : ℕ) (t : ℝ) (z : Fin n → ℂ) (s : ℝ) (lam : ℂ) :
    heatKernelIntegrand n t z s lam =
      (2 * Real.pi : ℂ)⁻¹ * Complex.exp (-Complex.I * (s : ℂ) * lam) *
        ((4 * Real.pi : ℂ)⁻¹) ^ n *
        (if lam = 0 then (t : ℂ)⁻¹ else lam / Complex.sinh ((t : ℂ) * lam)) ^ n *
        Complex.exp (-(1 / 4 : ℂ) *
          (if lam = 0 then (t : ℂ)⁻¹ else
            lam * Complex.cosh ((t : ℂ) * lam) / Complex.sinh ((t : ℂ) * lam)) *
          (heisenbergNormSq z : ℂ)) := rfl

/-- The heat kernel $p_t(z, s)$ associated with the sublaplacian $\mathcal{L}$ on $H^n$
(`main.tex:108`, `main.tex:199`), extended by $0$ for $t \le 0$. -/
@[expose]
def heatKernel (n : ℕ) (t : ℝ) (p : HeisenbergGroup n) : ℝ :=
  if t ≤ 0 then 0 else (∫ lam : ℝ, heatKernelIntegrand n t p.z p.s (lam : ℂ)).re

theorem heatKernel_def (n : ℕ) (t : ℝ) (p : HeisenbergGroup n) :
    heatKernel n t p =
      if t ≤ 0 then 0 else (∫ lam : ℝ, heatKernelIntegrand n t p.z p.s (lam : ℂ)).re := rfl

attribute [nolint defsWithUnderscore]
  HeisenbergGroup.z HeisenbergGroup.s HeisenbergGroup.equivProd
  HeisenbergGroup.instOne HeisenbergGroup.instMul HeisenbergGroup.instInv
  HeisenbergGroup.instGroup HeisenbergGroup.instTopologicalSpace
  HeisenbergGroup.homeomorphProd HeisenbergGroup.instMeasurableSpace
  HeisenbergGroup.measurableEquivProd HeisenbergGroup.instMeasureSpace
  HeisenbergGroup.dilation HeisenbergGroup.koranyiNorm
  heisenbergConv centralFourier twistedConv L2Rn schrodingerApply schrodingerRep
  weylTransform groupFourierTransform hermiteFun1D hermiteFun hermiteFunScaled
  multiIndexLen hermiteFunLp IsHilbertSchmidt hilbertSchmidtNormSq
  IsHilbertSchmidtExpWeighted heatKernelIntegrand heatKernel

end Papers.thangavelu_hardys_theorem_heisenberg_group_2001

end
