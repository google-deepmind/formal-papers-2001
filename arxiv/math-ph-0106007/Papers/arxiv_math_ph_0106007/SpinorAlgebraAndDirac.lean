/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kim Morrison, "Classifying Spinor
   Structures", arXiv:math-ph/0106007 (v2), https://arxiv.org/abs/math-ph/0106007. Original
   paper copyright (c) 2001 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Topology.Algebra.Module.Basic
public import Mathlib.Topology.Instances.Matrix
public import Papers.arxiv_math_ph_0106007.LorentzCovering
public import TauCeti.Topology.FiberBundle.Associated.Basic
public import TauCeti.Topology.FiberBundle.Associated.Map
public import TauCeti.Topology.FiberBundle.Associated.Principal
public import TauCeti.Topology.VectorBundle.Associated.Basic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Basic.Complex.BigOperators
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Spinor algebra and the Dirac equation

This module formalizes Sections 12 and 14 of the thesis: the local algebra of two-component
spinors over `SL(2, ℂ)`, the embedding of world tensors in spin tensors, and the comparison of
the gamma-matrix Dirac equation with its two-spinor form.

Throughout, `S = ℂ²` is the spin space with its defining `SL(2, ℂ)` action, a spinor `z^A` is a
function `Fin 2 → ℂ`, and the world indices `1, 2, 3, 4` of the thesis are the elements
`0, 1, 2, 3` of `Fin 4`.

## Section 12: the spinor algebra

* `epsForm`, `epsMat`, `epsUpMat`: the symplectic form `ε_{AB}` of Equation (12.1) and its
  inverse `ε^{AB}`; `epsForm_sl2_invariant` is Equation (12.2).
* `lowerSpinor`, `raiseSpinor`: index lowering and raising, Equation (12.3).
* `RealSpinTensor`: the real subspace `Re(S ⊗ S̄)` with the `SL(2, ℂ)` action of
  Equation (12.4), and `jmath : Herm2 ≃ₗ[ℝ] RealSpinTensor`, the map `ȷ` of Equation (12.5).
* `jmath_comp_iota_intertwines`: Proposition 12.1, `ȷ ∘ ι` intertwines the action of
  `SO₀(1, 3)` on `ℝ⁴` (through `ρ`) with the action of `SL(2, ℂ)` on `Re(S ⊗ S̄)`.
* `worldTensorEmbeddingHomeomorph`, `worldTensorEmbeddingLinearEquiv`: Proposition 12.2, a
  spinor structure `u : Q → ΛM` identifies the world vector bundle `ΛM ×_{SO₀(1,3)} ℝ⁴` with
  the real spin tensor bundle `Q ×_{SL(2,ℂ)} Re(S ⊗ S̄)`, fibrewise linearly.
* `minkowskiEta_eq_eps_mul_ceps`: Proposition 12.3, `η_{ab} = ε_{AB} ε̄_{A'B'}`.

## Section 14: the Dirac equation

* `diracGamma`: the four gamma matrices `γ¹, …, γ⁴` printed in Section 14, and
  `diracGamma_anticomm`, the Clifford-Dirac relations of Equation (14.2) with the normalization
  these matrices actually satisfy.
* `spinorDerivUp`, `spinorDerivUpDown`, `spinorDerivDownUp`: the operators `∂^{AA'}`,
  `∇^A{}_{A'}` and `∇_A{}^{A'}` in flat Minkowski space.
* `dirac_gamma_iff_spinor`, `dirac_gamma_iff_spinor_fderiv`: Proposition 14.1, the gamma-matrix
  Dirac equation (14.1) is equivalent to the pair of two-spinor equations (14.4a), (14.4b).
* `s1ExampleL`, `s1ExampleLSpinor`, `s1ExampleContractedD`, `s1Example_contractedD_vals`,
  `s1Example_twisted_dirac_iff_spinor`: the `ℝ³ × S¹` example of Subsection 14.1, where the
  nontrivial spinor structure changes the Dirac equation by a term `D_{A'}{}^B φ_B`.

## Implementation notes

The thesis's gamma matrices carry a prefactor `1/√2` and satisfy
`γ^μ γ^ν + γ^ν γ^μ = -η^{μν}`, so they are not the Dirac representation
`PaperLib.Dirac.gamma` (which satisfies `γ^μ γ^ν + γ^ν γ^μ = 2 η^{μν}`) and are defined here
directly. The entrywise calculations with `ε`, the gamma matrices and the spinor derivative
operators are discharged by the file-local tactics `spinor_simp` and `dirac_simp`, which unfold
the relevant definitions and expand the sums over `Fin 2` and `Fin 4`.
-/

public section

noncomputable section

open Complex Matrix Bundle MulOpposite
open scoped MatrixGroups Real

namespace Papers.arxiv_math_ph_0106007

/-! ### Section 12: Local `SL(2, ℂ)` spinor algebra -/

/-- **Equation (12.1)**: the symplectic form `ε_{AB}` on `S = ℂ²`,
`ε(w, z) = w⁰ z¹ - w¹ z⁰`. -/
def epsForm (w z : Fin 2 → ℂ) : ℂ :=
  w 0 * z 1 - w 1 * z 0

/-- The matrix `ε_{AB}` of the symplectic form: `ε_{01} = 1`, `ε_{10} = -1`. -/
def epsMat : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, 1; -1, 0]

/-- The inverse matrix `ε^{AB}`, with `ε_{AB} ε^{CB} = δ_A^C` and `ε^{AB} ε_{AC} = δ_C^B`. -/
def epsUpMat : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, 1; -1, 0]

/-- Index lowering `z_A = z^B ε_{BA}`, that is `z_0 = -z^1`, `z_1 = z^0` (Equation (12.3)). -/
def lowerSpinor (z : Fin 2 → ℂ) : Fin 2 → ℂ :=
  fun A ↦ ∑ B : Fin 2, z B * epsMat B A

/-- Index raising `z^A = ε^{AB} z_B`, that is `z^0 = z_1`, `z^1 = -z_0` (Equation (12.3)). -/
def raiseSpinor (z : Fin 2 → ℂ) : Fin 2 → ℂ :=
  fun A ↦ ∑ B : Fin 2, epsUpMat A B * z B

/-- `spinor_simp` unfolds `ε_{AB}`, `ε^{AB}` and index raising and lowering, and expands sums
over the spinor index set `Fin 2`. -/
local macro "spinor_simp" : tactic =>
  `(tactic| simp [epsForm, epsMat, epsUpMat, lowerSpinor, raiseSpinor, Fin.sum_univ_two])

/-- `ε(w, z) = ε_{AB} w^A z^B`. -/
theorem epsForm_eq_matrix (w z : Fin 2 → ℂ) :
    epsForm w z = ∑ A : Fin 2, ∑ B : Fin 2, epsMat A B * w A * z B := by
  simp only [epsForm, epsMat, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring

/-- `ε_{AB}` is antisymmetric. -/
theorem epsForm_antisymm (w z : Fin 2 → ℂ) : epsForm w z = -epsForm z w := by
  simp only [epsForm]
  ring

/-- **Equation (12.2)**: `ε_{AB}` is invariant under `SL(2, ℂ)`, because `det s = 1`. -/
theorem epsForm_sl2_invariant (s : SL(2, ℂ)) (w z : Fin 2 → ℂ) :
    epsForm (s.val *ᵥ w) (s.val *ᵥ z) = epsForm w z := by
  have hdet := s.property
  rw [Matrix.det_fin_two] at hdet
  simp only [epsForm, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  linear_combination (w 0 * z 1 - w 1 * z 0) * hdet

/-- **Equation (12.3)**: `z_0 = -z^1` and `z_1 = z^0`. -/
theorem lowerSpinor_components (z : Fin 2 → ℂ) :
    lowerSpinor z 0 = -z 1 ∧ lowerSpinor z 1 = z 0 := by
  constructor <;> spinor_simp

/-- **Equation (12.3)**, inverted: `z^0 = z_1` and `z^1 = -z_0`. -/
theorem raiseSpinor_components (z : Fin 2 → ℂ) :
    raiseSpinor z 0 = z 1 ∧ raiseSpinor z 1 = -z 0 := by
  constructor <;> spinor_simp

theorem raiseSpinor_lowerSpinor (z : Fin 2 → ℂ) : raiseSpinor (lowerSpinor z) = z := by
  funext A
  fin_cases A <;> spinor_simp

theorem lowerSpinor_raiseSpinor (z : Fin 2 → ℂ) : lowerSpinor (raiseSpinor z) = z := by
  funext A
  fin_cases A <;> spinor_simp

/-- `ε_{AB} ε^{CB} = δ_A^C`. -/
theorem eps_contract_right (A C : Fin 2) :
    ∑ B : Fin 2, epsMat A B * epsUpMat C B = if C = A then 1 else 0 := by
  fin_cases A <;> fin_cases C <;> spinor_simp

/-- `ε^{AB} ε_{AC} = δ_C^B`. -/
theorem eps_contract_left (B C : Fin 2) :
    ∑ A : Fin 2, epsUpMat A B * epsMat A C = if B = C then 1 else 0 := by
  fin_cases B <;> fin_cases C <;> spinor_simp

/-! ### Subsection 12.1: Embedding world tensors in spin tensors -/

/-- The real subspace `Re(S ⊗ S̄)` of spin tensors `T^{AA'}` satisfying the reality condition
`conj(T^{AA'}) = T^{A'A}` (Subsection 12.1), as a real submodule of the `2 × 2` complex
matrices. -/
def RealSpinTensorSubmodule : Submodule ℝ (Matrix (Fin 2) (Fin 2) ℂ) where
  carrier := {T | ∀ A A' : Fin 2, star (T A A') = T A' A}
  add_mem' ha hb A A' := by simp [ha A A', hb A A']
  zero_mem' _ _ := by simp
  smul_mem' c T hT A A' := by
    simp only [Matrix.smul_apply, Complex.real_smul, star_mul', Complex.star_def,
      Complex.conj_ofReal, hT A A']

/-- The real vector space `Re(S ⊗ S̄)` of real spin tensors `T^{AA'}`. -/
abbrev RealSpinTensor : Type := RealSpinTensorSubmodule

instance : NormedAddCommGroup RealSpinTensor :=
  letI := Matrix.normedAddCommGroup (m := Fin 2) (n := Fin 2) (α := ℂ)
  let m : NormedAddCommGroup RealSpinTensorSubmodule := inferInstance
  { m with
    toUniformSpace :=
      @UniformSpace.replaceTopology RealSpinTensor instTopologicalSpaceSubtype
        m.toUniformSpace rfl }

instance : NormedSpace ℝ RealSpinTensor :=
  { (inferInstance : Module ℝ RealSpinTensor) with
    norm_smul_le := fun r T ↦
      letI := Matrix.normedAddCommGroup (m := Fin 2) (n := Fin 2) (α := ℂ)
      (Matrix.normedSpace (R := ℝ) (m := Fin 2) (n := Fin 2) (α := ℂ)).norm_smul_le r T.val }

/-- **Equation (12.4)**: the action of `SL(2, ℂ)` on `Re(S ⊗ S̄)`,
`(s · T)^{AA'} = s^A{}_B s̄^{A'}{}_{B'} T^{BB'}`. -/
def sl2ActionRealSpinTensor (s : SL(2, ℂ)) (T : RealSpinTensor) : RealSpinTensor :=
  ⟨Matrix.of fun A A' ↦ ∑ B : Fin 2, ∑ B' : Fin 2, s.val A B * star (s.val A' B') * T.val B B', by
    intro A A'
    have hT : ∀ B B' : Fin 2, star (T.val B' B) = T.val B B' := fun B B' ↦ T.property B' B
    simp only [Matrix.of_apply, star_sum, star_mul', star_star]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun B _ ↦ Finset.sum_congr rfl fun B' _ ↦ ?_
    rw [hT B B']
    ring⟩

instance : SMul SL(2, ℂ) RealSpinTensor := ⟨sl2ActionRealSpinTensor⟩

/-- The components of `s · T`, Equation (12.4). -/
private lemma smul_realSpinTensor_apply (s : SL(2, ℂ)) (T : RealSpinTensor) (A A' : Fin 2) :
    (s • T).val A A' =
      ∑ B : Fin 2, ∑ B' : Fin 2, s.val A B * star (s.val A' B') * T.val B B' :=
  rfl

/-- The action of `SL(2, ℂ)` on `Re(S ⊗ S̄)` is a distributive group action. -/
instance : DistribMulAction SL(2, ℂ) RealSpinTensor where
  one_smul T := by
    apply Subtype.ext
    ext A A'
    simp only [smul_realSpinTensor_apply, Matrix.SpecialLinearGroup.coe_one, Fin.sum_univ_two,
      Matrix.one_apply]
    fin_cases A <;> fin_cases A' <;> simp
  mul_smul s t T := by
    apply Subtype.ext
    ext A A'
    simp only [smul_realSpinTensor_apply, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply,
      Fin.sum_univ_two, star_add, star_mul']
    ring
  smul_zero s := by
    apply Subtype.ext
    ext A A'
    simp [smul_realSpinTensor_apply]
  smul_add s T₁ T₂ := by
    apply Subtype.ext
    ext A A'
    simp only [smul_realSpinTensor_apply, Submodule.coe_add, Matrix.add_apply, mul_add,
      Finset.sum_add_distrib]

instance : SMulCommClass SL(2, ℂ) ℝ RealSpinTensor where
  smul_comm s c T := by
    apply Subtype.ext
    ext A A'
    simp only [smul_realSpinTensor_apply, Submodule.coe_smul, Matrix.smul_apply,
      Complex.real_smul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun B _ ↦ Finset.sum_congr rfl fun B' _ ↦ ?_
    ring

instance : ContinuousSMul SL(2, ℂ) RealSpinTensor where
  continuous_smul := by
    have hcoe : Continuous fun A : SL(2, ℂ) ↦ (A : Matrix (Fin 2) (Fin 2) ℂ) :=
      continuous_induced_dom
    have hcoeT : Continuous fun T : RealSpinTensor ↦ (T.val : Matrix (Fin 2) (Fin 2) ℂ) :=
      continuous_induced_dom
    refine continuous_induced_rng.mpr (continuous_matrix fun A A' ↦ ?_)
    have hterm : ∀ B B' : Fin 2, Continuous fun p : SL(2, ℂ) × RealSpinTensor ↦
        p.fst.val A B * star (p.fst.val A' B') * p.snd.val B B' := fun B B' ↦
      (((continuous_apply_apply A B).comp (hcoe.comp continuous_fst)).mul
        (continuous_star.comp ((continuous_apply_apply A' B').comp
          (hcoe.comp continuous_fst)))).mul
        ((continuous_apply_apply B B').comp (hcoeT.comp continuous_snd))
    simp only [Function.comp_apply, smul_realSpinTensor_apply, Fin.sum_univ_two]
    exact ((hterm 0 0).add (hterm 0 1)).add ((hterm 1 0).add (hterm 1 1))

/-- **Equation (12.5)**: the linear isomorphism `ȷ : Herm2 ≃ₗ[ℝ] Re(S ⊗ S̄)`, which reads a
Hermitian matrix as a real spin tensor. -/
def jmath : Herm2 ≃ₗ[ℝ] RealSpinTensor where
  toFun M := ⟨M.val, fun A A' ↦ by
    have hM : M.valᴴ = M.val := M.property
    have h := congrFun (congrFun hM A') A
    simpa [Matrix.conjTranspose_apply] using h⟩
  map_add' _ _ := Subtype.ext rfl
  map_smul' _ _ := Subtype.ext rfl
  invFun T := ⟨T.val, by
    -- Verify Hermiticity `Tᴴ = T` from the reality condition `star (T A' A) = T A A'`.
    change T.valᴴ = T.val
    ext A A'
    simpa [Matrix.conjTranspose_apply] using T.property A' A⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl

/-- The linear isomorphism `ȷ ∘ ι : ℝ⁴ ≃ₗ[ℝ] Re(S ⊗ S̄)`, `x^a ↦ x^{AA'}`. -/
def worldToRealSpinTensor : (Fin 4 → ℝ) ≃ₗ[ℝ] RealSpinTensor :=
  iota.trans jmath

/-- The continuous linear equivalence `ȷ ∘ ι : ℝ⁴ ≃L[ℝ] Re(S ⊗ S̄)`. -/
def worldToRealSpinTensorCLE : (Fin 4 → ℝ) ≃L[ℝ] RealSpinTensor :=
  { toLinearEquiv := worldToRealSpinTensor
    continuous_toFun := LinearMap.continuous_of_finiteDimensional
      worldToRealSpinTensor.toLinearMap
    continuous_invFun := LinearMap.continuous_of_finiteDimensional
      worldToRealSpinTensor.symm.toLinearMap }

@[simp]
theorem worldToRealSpinTensorCLE_apply (v : Fin 4 → ℝ) :
    worldToRealSpinTensorCLE v = worldToRealSpinTensor v := by
  rfl

/-- **Proposition 12.1**: `ȷ ∘ ι : ℝ⁴ → Re(S ⊗ S̄)` intertwines the representation of
`SL(2, ℂ)` on `ℝ⁴` through `ρ : SL(2, ℂ) → SO₀(1, 3)` with its representation on `Re(S ⊗ S̄)`:
`(ȷ ∘ ι)(ρ(s) v) = s · (ȷ ∘ ι)(v)`. -/
theorem jmath_comp_iota_intertwines (s : SL(2, ℂ)) (v : Fin 4 → ℝ) :
    worldToRealSpinTensor ((rhoLorentz s).val.val *ᵥ v) = s • worldToRealSpinTensor v := by
  apply Subtype.ext
  ext A A'
  -- By construction of `ρ`, `ι(ρ(s) v) = s ι(v) sᴴ`.
  have hact : (iota ((rhoLorentz s).val.val *ᵥ v)).val = s.val * (iota v).val * s.valᴴ := by
    rw [coe_rhoLorentz, rhoMatrix_mulVec]
    simp [rhoLin, sl2ActionHerm2]
  -- Compare matrix entries of `ι(ρ(s) v)` and `s · ι(v)`.
  change (iota ((rhoLorentz s).val.val *ᵥ v)).val A A' =
    ∑ B : Fin 2, ∑ B' : Fin 2, s.val A B * star (s.val A' B') * (iota v).val B B'
  rw [hact]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]
  ring

/-- `SO₀(1, 3)` acts linearly on `ℝ⁴` by matrix-vector multiplication. -/
instance instDistribMulActionLorentzSO0Vec : DistribMulAction LorentzSO0 (Fin 4 → ℝ) where
  smul Λ v := Λ.val.val *ᵥ v
  one_smul v := Matrix.one_mulVec v
  mul_smul Λ₁ Λ₂ v := (Matrix.mulVec_mulVec v Λ₁.val.val Λ₂.val.val).symm
  smul_zero Λ := Matrix.mulVec_zero Λ.val.val
  smul_add Λ u v := Matrix.mulVec_add Λ.val.val u v

instance instSMulCommClassLorentzSO0Vec : SMulCommClass LorentzSO0 ℝ (Fin 4 → ℝ) where
  smul_comm Λ c v := Matrix.mulVec_smul Λ.val.val c v

instance instContinuousSMulLorentzSO0Vec : ContinuousSMul LorentzSO0 (Fin 4 → ℝ) where
  continuous_smul := by
    have hcoe : Continuous fun A : Matrix.SpecialLinearGroup (Fin 4) ℝ ↦
        (A : Matrix (Fin 4) (Fin 4) ℝ) := continuous_induced_dom
    refine continuous_pi fun i ↦ ?_
    have hterm : ∀ j : Fin 4, Continuous fun p : LorentzSO0 × (Fin 4 → ℝ) ↦
        p.fst.val.val i j * p.snd j :=
      fun j ↦ ((continuous_apply_apply i j).comp
        (hcoe.comp (continuous_subtype_val.comp continuous_fst))).mul
        ((continuous_apply j).comp continuous_snd)
    -- Express each coordinate of `Λ *ᵥ v` as a finite sum of continuous terms.
    change Continuous fun p : LorentzSO0 × (Fin 4 → ℝ) ↦ ∑ j : Fin 4, p.fst.val.val i j * p.snd j
    simp only [Fin.sum_univ_four]
    exact (((hterm 0).add (hterm 1)).add (hterm 2)).add (hterm 3)

/-! #### Proposition 12.2

A spinor structure is given here by its fibre maps `u m : Q m → ΛM m`, equivariant along
`ρ : SL(2, ℂ) → SO₀(1, 3)`. The map of associated bundles is `[u q, v] ↦ [q, (ȷ ∘ ι) v]`. -/

section WorldTensorEmbedding

variable {M : Type*} [TopologicalSpace M]
  (ΛM : M → Type*) [TopologicalSpace (TotalSpace LorentzSO0 ΛM)]
  [∀ m, TopologicalSpace (ΛM m)] [FiberBundle LorentzSO0 ΛM]
  [∀ m, MulAction LorentzSO0ᵐᵒᵖ (ΛM m)] [TauCeti.PrincipalBundle LorentzSO0 ΛM]
  (Q : M → Type*) [TopologicalSpace (TotalSpace SL(2, ℂ) Q)]
  [∀ m, TopologicalSpace (Q m)] [FiberBundle SL(2, ℂ) Q]
  [∀ m, MulAction SL(2, ℂ)ᵐᵒᵖ (Q m)] [TauCeti.PrincipalBundle SL(2, ℂ) Q]
  (u : ∀ m, Q m → ΛM m)
  (hu : ∀ m (q : Q m) (s : SL(2, ℂ)), u m (op s • q) = op (rhoLorentz s) • u m q)
  (hu_cont : Continuous fun x : TotalSpace SL(2, ℂ) Q ↦
    TotalSpace.mk' LorentzSO0 x.proj (u x.proj x.snd))

/-- `SL(2, ℂ)` acts on `ℝ⁴` through `ρ : SL(2, ℂ) → SO₀(1, 3)`. -/
private abbrev sl2MulActionVec : MulAction SL(2, ℂ) (Fin 4 → ℝ) :=
  MulAction.compHom (Fin 4 → ℝ) rhoLorentz.toMonoidHom

attribute [local instance] sl2MulActionVec

private lemma sl2ContinuousSMulVec : ContinuousSMul SL(2, ℂ) (Fin 4 → ℝ) :=
  ⟨(continuous_smul (M := LorentzSO0) (X := Fin 4 → ℝ)).comp
    ((rhoLorentz.continuous.comp continuous_fst).prodMk continuous_snd)⟩

attribute [local instance] sl2ContinuousSMulVec

/-- **Proposition 12.2**, on total spaces: for a spinor structure `u : Q → ΛM`, the map
`[u q, v] ↦ [q, (ȷ ∘ ι) v]` is a homeomorphism from the total space of the world vector bundle
`ΛM ×_{SO₀(1,3)} ℝ⁴` to that of the real spin tensor bundle `Q ×_{SL(2,ℂ)} Re(S ⊗ S̄)`,
covering the identity of `M`. It is the composite of
`TauCeti.AssociatedBundle.homeomorphOfEquivariant` (change of structure group along `u`) and
`TauCeti.AssociatedBundle.homeomorph` (change of fibre along `ȷ ∘ ι`, using Proposition 12.1). -/
def worldTensorEmbeddingHomeomorph :
    TotalSpace (Fin 4 → ℝ) (TauCeti.AssociatedBundle LorentzSO0 ΛM (Fin 4 → ℝ)) ≃ₜ
      TotalSpace RealSpinTensor (TauCeti.AssociatedBundle SL(2, ℂ) Q RealSpinTensor) :=
  let h1 := TauCeti.AssociatedBundle.homeomorphOfEquivariant (P := Q) (Q := ΛM) (F := Fin 4 → ℝ)
    rhoLorentz.toMonoidHom u hu hu_cont (fun _ _ ↦ rfl)
  let h2 := TauCeti.AssociatedBundle.homeomorph (P := Q)
    worldToRealSpinTensorCLE.toHomeomorph
    (fun s v ↦ by
      -- Unfold the action through `ρ`; the claim is then Proposition 12.1.
      change worldToRealSpinTensor ((rhoLorentz s).val.val *ᵥ v) = s • worldToRealSpinTensor v
      exact jmath_comp_iota_intertwines s v)
  h1.symm.trans h2

/-- The homeomorphism of Proposition 12.2 covers the identity of `M`. -/
@[simp]
theorem worldTensorEmbeddingHomeomorph_proj
    (z : TotalSpace (Fin 4 → ℝ) (TauCeti.AssociatedBundle LorentzSO0 ΛM (Fin 4 → ℝ))) :
    (worldTensorEmbeddingHomeomorph ΛM Q u hu hu_cont z).proj = z.proj := by
  unfold worldTensorEmbeddingHomeomorph
  dsimp only [Homeomorph.trans_apply]
  rw [TauCeti.AssociatedBundle.homeomorph_proj,
    TauCeti.AssociatedBundle.homeomorphOfEquivariant_symm_proj]

/-- The homeomorphism of Proposition 12.2 sends `[u q, v]` to `[q, (ȷ ∘ ι) v]`. -/
@[simp]
theorem worldTensorEmbeddingHomeomorph_mk {m : M} (q : Q m) (v : Fin 4 → ℝ) :
    worldTensorEmbeddingHomeomorph ΛM Q u hu hu_cont
        ⟨m, TauCeti.AssociatedBundle.mk LorentzSO0 (u m q) v⟩ =
      ⟨m, TauCeti.AssociatedBundle.mk SL(2, ℂ) q (worldToRealSpinTensor v)⟩ := by
  unfold worldTensorEmbeddingHomeomorph
  dsimp only [Homeomorph.trans_apply]
  rw [TauCeti.AssociatedBundle.homeomorphOfEquivariant_symm_mk,
    TauCeti.AssociatedBundle.homeomorph_mk]
  rfl

/-- **Proposition 12.2**, on fibres: over each `m : M`, the map `[u q, v] ↦ [q, (ȷ ∘ ι) v]` is
a continuous `ℝ`-linear isomorphism from the fibre of `ΛM ×_{SO₀(1,3)} ℝ⁴` to the fibre of
`Q ×_{SL(2,ℂ)} Re(S ⊗ S̄)`. It is defined using one point `q₀` of the fibre `Q m`;
`worldTensorEmbeddingLinearEquiv_mk` shows that it does not depend on that choice. -/
def worldTensorEmbeddingLinearEquiv
    (_hu : ∀ m (q : Q m) (s : SL(2, ℂ)), u m (op s • q) = op (rhoLorentz s) • u m q) (m : M) :
    TauCeti.AssociatedBundle LorentzSO0 ΛM (Fin 4 → ℝ) m ≃L[ℝ]
      TauCeti.AssociatedBundle SL(2, ℂ) Q RealSpinTensor m :=
  let q₀ : Q m := (FiberBundle.homeomorphAt SL(2, ℂ) Q m).symm 1
  (TauCeti.AssociatedBundle.mkContinuousLinearEquiv ℝ LorentzSO0 (u m q₀)).symm.trans
    (worldToRealSpinTensorCLE.trans
      (TauCeti.AssociatedBundle.mkContinuousLinearEquiv ℝ SL(2, ℂ) q₀))

/-- The fibrewise isomorphism of Proposition 12.2 sends `[u q, v]` to `[q, (ȷ ∘ ι) v]`, for
every `q` in the fibre. -/
@[simp]
theorem worldTensorEmbeddingLinearEquiv_mk (m : M) (q : Q m) (v : Fin 4 → ℝ) :
    worldTensorEmbeddingLinearEquiv ΛM Q u hu m
        (TauCeti.AssociatedBundle.mk LorentzSO0 (u m q) v) =
      TauCeti.AssociatedBundle.mk SL(2, ℂ) q (worldToRealSpinTensor v) := by
  -- Write `q = q₀ · s` for the base point `q₀` used in the definition.
  let q₀ : Q m := (FiberBundle.homeomorphAt SL(2, ℂ) Q m).symm 1
  let s : SL(2, ℂ) := TauCeti.PrincipalBundle.division SL(2, ℂ) q₀ q
  have hq : op s • q₀ = q := TauCeti.PrincipalBundle.smul_division q₀ q
  -- Then `[u q, v] = [u q₀, ρ(s) v]` and `[q, (ȷ ∘ ι) v] = [q₀, s · (ȷ ∘ ι) v]`.
  have h1 : TauCeti.AssociatedBundle.mk LorentzSO0 (u m q) v =
      TauCeti.AssociatedBundle.mk LorentzSO0 (u m q₀) ((rhoLorentz s) • v) := by
    rw [← hq, hu, TauCeti.AssociatedBundle.mk_smul]
  have h2 : TauCeti.AssociatedBundle.mk SL(2, ℂ) q (worldToRealSpinTensor v) =
      TauCeti.AssociatedBundle.mk SL(2, ℂ) q₀ (s • worldToRealSpinTensor v) := by
    rw [← hq, TauCeti.AssociatedBundle.mk_smul]
  rw [h1, h2]
  dsimp only [worldTensorEmbeddingLinearEquiv, ContinuousLinearEquiv.trans_apply]
  rw [TauCeti.AssociatedBundle.mkContinuousLinearEquiv_symm_apply_mk,
    TauCeti.PrincipalBundle.division_self, one_smul, worldToRealSpinTensorCLE_apply,
    TauCeti.AssociatedBundle.mkContinuousLinearEquiv_apply]
  -- The two sides now agree by Proposition 12.1.
  congr 1
  exact jmath_comp_iota_intertwines s v

/-- The underlying bijection of `worldTensorEmbeddingLinearEquiv` (Proposition 12.2). -/
def worldTensorEmbeddingEquiv (m : M) :
    TauCeti.AssociatedBundle LorentzSO0 ΛM (Fin 4 → ℝ) m ≃
      TauCeti.AssociatedBundle SL(2, ℂ) Q RealSpinTensor m :=
  (worldTensorEmbeddingLinearEquiv ΛM Q u hu m).toEquiv

@[simp]
theorem worldTensorEmbeddingEquiv_mk (m : M) (q : Q m) (v : Fin 4 → ℝ) :
    worldTensorEmbeddingEquiv ΛM Q u hu m
        (TauCeti.AssociatedBundle.mk LorentzSO0 (u m q) v) =
      TauCeti.AssociatedBundle.mk SL(2, ℂ) q (worldToRealSpinTensor v) :=
  worldTensorEmbeddingLinearEquiv_mk ΛM Q u hu m q v

end WorldTensorEmbedding

/-! ### Subsection 12.2: Proposition 12.3 (`η_{ab} = ε_{AB} ε̄_{A'B'}`) -/

/-- **Proposition 12.3**: `η_{ab} = ε_{AB} ε̄_{A'B'}`. That is, under `x^a ↦ x^{AA'} = (ι x)_{AA'}`
the Minkowski inner product is the product of the two symplectic forms:
`η_{ab} x^a y^b = ε_{AB} ε̄_{A'B'} x^{AA'} y^{BB'}`. -/
theorem minkowskiEta_eq_eps_mul_ceps (x y : Fin 4 → ℝ) :
    (etaForm 1 3 x y : ℂ) =
      ∑ A : Fin 2, ∑ B : Fin 2, ∑ A' : Fin 2, ∑ B' : Fin 2,
        epsMat A B * star (epsMat A' B') * (iota x).val A A' * (iota y).val B B' := by
  have hsq : (√2 : ℂ)⁻¹ * (√2 : ℂ)⁻¹ = 2⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num), Complex.ofReal_ofNat]
  -- The left side is `x⁰ y⁰ - x¹ y¹ - x² y² - x³ y³`.
  rw [etaForm_one_three_eq_dirac, Dirac.minkowskiInnerReal_def]
  -- The right side is `x^{00'} y^{11'} - x^{01'} y^{10'} - x^{10'} y^{01'} + x^{11'} y^{00'}`,
  -- with `x^{AA'}` the entries of `ι x = (1/√2) !![x⁰ + x³, x¹ + i x²; x¹ - i x², x⁰ - x³]`.
  simp only [Fin.isValue, ofReal_sub, ofReal_mul, epsMat, of_apply, cons_val', cons_val_fin_one,
    RCLike.star_def, iota, iotaFun, smul_of, smul_cons, smul_eq_mul, smul_empty,
    LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, Fin.sum_univ_two, cons_val_zero,
    cons_val_one, map_zero, mul_zero, zero_mul, map_one, mul_one, zero_add, map_neg, mul_neg,
    neg_mul, add_zero, neg_zero, one_mul, neg_neg]
  linear_combination
    (-((x 0 + x 3) * (y 0 - y 3) - (x 1 + x 2 * I) * (y 1 - y 2 * I)
      - (x 1 - x 2 * I) * (y 1 + y 2 * I) + (x 0 - x 3) * (y 0 + y 3) : ℂ)) * hsq
    - (x 2 * y 2 : ℂ) * Complex.I_sq

/-! ### Section 14: The Dirac equation -/

/-- The matrices `√2 γ^μ`: the thesis prints each gamma matrix as `1/√2` times one of these. -/
private def diracGammaRaw (μ : Fin 4) : Matrix (Fin 4) (Fin 4) ℂ :=
  match μ with
  | 0 => !![0, 0, 0, -1; 0, 0, 1, 0; 0, -1, 0, 0; 1, 0, 0, 0]
  | 1 => !![0, 0, 1, 0; 0, 0, 0, -1; 1, 0, 0, 0; 0, -1, 0, 0]
  | 2 => !![0, 0, -I, 0; 0, 0, 0, -I; I, 0, 0, 0; 0, I, 0, 0]
  | 3 => !![0, 0, 0, -1; 0, 0, -1, 0; 0, -1, 0, 0; -1, 0, 0, 0]

/-- The gamma matrices `γ¹, γ², γ³, γ⁴` of Section 14 (here indexed by `0, 1, 2, 3`):
```
γ¹ = (1/√2) !![0, 0, 0, -1; 0, 0, 1, 0; 0, -1, 0, 0; 1, 0, 0, 0]
γ² = (1/√2) !![0, 0, 1, 0; 0, 0, 0, -1; 1, 0, 0, 0; 0, -1, 0, 0]
γ³ = (1/√2) !![0, 0, -i, 0; 0, 0, 0, -i; i, 0, 0, 0; 0, i, 0, 0]
γ⁴ = (1/√2) !![0, 0, 0, -1; 0, 0, -1, 0; 0, -1, 0, 0; -1, 0, 0, 0]
```
They act on `ψ = (φ_0, φ_1, χ_{0'}, χ_{1'})`. -/
def diracGamma (μ : Fin 4) : Matrix (Fin 4) (Fin 4) ℂ :=
  (√2 : ℂ)⁻¹ • diracGammaRaw μ

private lemma diracGammaRaw_anticomm (μ ν : Fin 4) :
    diracGammaRaw μ * diracGammaRaw ν + diracGammaRaw ν * diracGammaRaw μ =
      (2 * (-(etaMatrix 1 3 μ ν : ℝ) : ℂ)) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
  fin_cases μ <;> fin_cases ν <;>
    simp [diracGammaRaw, etaMatrix, etaDiag, ← Matrix.ext_iff, Fin.forall_fin_succ,
      Matrix.one_apply] <;>
    norm_num

/-- **Equation (14.2)**, the Clifford-Dirac relations, in the form satisfied by the gamma
matrices of the thesis: `γ^μ γ^ν + γ^ν γ^μ = -η^{μν}`, that is `0` for `μ ≠ ν`, `-1` for
`μ = ν = 1` and `1` for `μ = ν = 2, 3, 4`.

The thesis prints these values for `½ (γ^μ γ^ν + γ^ν γ^μ)`. Because of the prefactor `1/√2` in
the matrices, the printed relation is off by a factor of `2`: the right-hand sides are attained
by `γ^μ γ^ν + γ^ν γ^μ` itself. Proposition 14.1 does not use the relation. -/
theorem diracGamma_anticomm (μ ν : Fin 4) :
    diracGamma μ * diracGamma ν + diracGamma ν * diracGamma μ =
      (-(etaMatrix 1 3 μ ν : ℝ) : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
  have hsq : (√2 : ℂ)⁻¹ * (√2 : ℂ)⁻¹ = 2⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num), Complex.ofReal_ofNat]
  simp only [diracGamma, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hsq, ← smul_add,
    diracGammaRaw_anticomm]
  congr 1
  ring

/-- The spinor derivative `∂^{AA'}`, obtained from the coordinate derivatives
`d = (∂_1, ∂_2, ∂_3, ∂_4)` by raising the world index (`∂^1 = ∂_1`, `∂^i = -∂_i` for
`i = 2, 3, 4`) and applying Equation (12.6):
`∂^{00'} = (∂^1 + ∂^4)/√2`, `∂^{01'} = (∂^2 + i ∂^3)/√2`, `∂^{10'} = (∂^2 - i ∂^3)/√2`,
`∂^{11'} = (∂^1 - ∂^4)/√2`. -/
def spinorDerivUp (d : Fin 4 → ℂ) (A A' : Fin 2) : ℂ :=
  match A, A' with
  | 0, 0 => (√2 : ℂ)⁻¹ * (d 0 - d 3)
  | 0, 1 => (√2 : ℂ)⁻¹ * (-d 1 - I * d 2)
  | 1, 0 => (√2 : ℂ)⁻¹ * (-d 1 + I * d 2)
  | 1, 1 => (√2 : ℂ)⁻¹ * (d 0 + d 3)

/-- The operator `∇^A{}_{A'} = ∂^{AB'} ε_{B'A'}` of Equation (14.4a), in flat Minkowski space. -/
def spinorDerivUpDown (d : Fin 4 → ℂ) (A A' : Fin 2) : ℂ :=
  ∑ B' : Fin 2, spinorDerivUp d A B' * epsMat B' A'

/-- The operator `∇_A{}^{A'} = ∂^{BA'} ε_{BA}` of Equation (14.4b), in flat Minkowski space. -/
def spinorDerivDownUp (d : Fin 4 → ℂ) (A A' : Fin 2) : ℂ :=
  ∑ B : Fin 2, spinorDerivUp d B A' * epsMat B A

/-- The local connection difference `L_μ{}^B{}_C` between the two spinor structures on
`ℝ³ × S¹` (Subsection 14.1). Its only nonzero components are `L_4{}^0{}_0 = i/2` and
`L_4{}^1{}_1 = -i/2`; the world index `4` of the thesis is `3 : Fin 4` here. -/
def s1ExampleL (μ : Fin 4) (B C : Fin 2) : ℂ :=
  if μ = 3 then
    if B = 0 ∧ C = 0 then I / 2
    else if B = 1 ∧ C = 1 then -I / 2
    else 0
  else 0

/-- Component formula for `s1ExampleL`. -/
theorem s1ExampleL_apply (μ : Fin 4) (B C : Fin 2) :
    s1ExampleL μ B C =
      if μ = 3 then
        if B = 0 ∧ C = 0 then I / 2
        else if B = 1 ∧ C = 1 then -I / 2
        else 0
      else 0 := by
  rfl

/-- The components `L_{AA'}{}^B{}_C` with spinor indices in place of the world index `μ`
(Subsection 14.1): raise `μ` and pass to `L^{EE'}{}^B{}_C` by Equation (12.6) (`spinorDerivUp`),
then lower both spinor indices by Equation (12.3), `z_A = z^E ε_{EA}`. This gives
`L_{00'} = L_4/√2` and `L_{11'} = -L_4/√2`.

The thesis prints the opposite signs, `L_{00'}{}^0{}_0 = -i/(2√2)` and so on: those are the
values of the raised components `L^{00'}`, `L^{11'}`, written with lower indices without
applying Equation (12.3). The slip changes the sign of the tensor `D` below. -/
def s1ExampleLSpinor (A A' B C : Fin 2) : ℂ :=
  ∑ E : Fin 2, ∑ E' : Fin 2,
    spinorDerivUp (fun μ ↦ s1ExampleL μ B C) E E' * epsMat E A * epsMat E' A'

/-- The contraction `D_{A'}{}^B = L^A{}_{A'}{}^B{}_A = ε^{AE} L_{EA'}{}^B{}_A`, the extra term in
the two-spinor Dirac equation for the nontrivial spinor structure on `ℝ³ × S¹`
(Subsection 14.1). -/
def s1ExampleContractedD (A' B : Fin 2) : ℂ :=
  ∑ A : Fin 2, ∑ E : Fin 2, epsUpMat A E * s1ExampleLSpinor E A' B A

/-- `dirac_simp` unfolds the gamma matrices, the spinor derivative operators, `ε` and the
tensors of the `ℝ³ × S¹` example, and expands matrix-vector products and sums over `Fin 2` and
`Fin 4`. It reduces each identity below to an identity in a commutative ring. -/
local macro "dirac_simp" : tactic =>
  `(tactic| simp [diracGamma, diracGammaRaw, spinorDerivUp, spinorDerivUpDown, spinorDerivDownUp,
    s1ExampleL, s1ExampleLSpinor, s1ExampleContractedD, epsMat, epsUpMat, Matrix.mulVec,
    dotProduct, Finset.sum_apply, Fin.sum_univ_two, Fin.sum_univ_four])

/-! #### Proposition 14.1 -/

/-- **Equation (14.5)**: in terms of the components `ψ = (φ_0, φ_1, χ_{0'}, χ_{1'})`, the
operator `∑_μ γ^μ ∂_μ` of the Dirac equation is
`(∇_0{}^{A'} χ_{A'}, ∇_1{}^{A'} χ_{A'}, ∇^A{}_{0'} φ_A, ∇^A{}_{1'} φ_A)`. -/
private lemma sum_diracGamma_mulVec (dφ dχ : Fin 4 → Fin 2 → ℂ) :
    ∑ μ : Fin 4, diracGamma μ *ᵥ ![dφ μ 0, dφ μ 1, dχ μ 0, dχ μ 1] =
      ![∑ A' : Fin 2, spinorDerivDownUp (fun μ ↦ dχ μ A') 0 A',
        ∑ A' : Fin 2, spinorDerivDownUp (fun μ ↦ dχ μ A') 1 A',
        ∑ A : Fin 2, spinorDerivUpDown (fun μ ↦ dφ μ A) A 0,
        ∑ A : Fin 2, spinorDerivUpDown (fun μ ↦ dφ μ A) A 1] := by
  funext i
  fin_cases i <;> dirac_simp <;> ring

/-- **Proposition 14.1**: in flat Minkowski space the gamma-matrix Dirac equation
`∑_μ γ^μ ∂_μ ψ = ψ` (Equation (14.1)) is equivalent to the pair of spinor equations
`∇^A{}_{A'} φ_A = χ_{A'}` (Equation (14.4a)) and `∇_A{}^{A'} χ_{A'} = φ_A` (Equation (14.4b)).

This is the pointwise statement: `ψ = (φ_0, φ_1, χ_{0'}, χ_{1'})` is the value of the Dirac
spinor at a point and `dφ μ`, `dχ μ` are the values of `∂_μ φ`, `∂_μ χ` there. See
`dirac_gamma_iff_spinor_fderiv` for the statement about a differentiable field. -/
theorem dirac_gamma_iff_spinor (φ χ : Fin 2 → ℂ)
    (dφ dχ : Fin 4 → Fin 2 → ℂ) :
    let ψ : Fin 4 → ℂ := ![φ 0, φ 1, χ 0, χ 1]
    let dψ : Fin 4 → Fin 4 → ℂ := fun μ ↦ ![dφ μ 0, dφ μ 1, dχ μ 0, dχ μ 1]
    (∑ μ : Fin 4, diracGamma μ *ᵥ dψ μ = ψ) ↔
      (∀ A' : Fin 2, ∑ A : Fin 2, spinorDerivUpDown (fun μ ↦ dφ μ A) A A' = χ A') ∧
      (∀ A : Fin 2, ∑ A' : Fin 2, spinorDerivDownUp (fun μ ↦ dχ μ A') A A' = φ A) := by
  dsimp only
  rw [sum_diracGamma_mulVec]
  constructor
  · intro h
    exact ⟨Fin.forall_fin_two.mpr ⟨congrFun h 2, congrFun h 3⟩,
      Fin.forall_fin_two.mpr ⟨congrFun h 0, congrFun h 1⟩⟩
  · rintro ⟨hφ, hχ⟩
    funext i
    fin_cases i
    exacts [hχ 0, hχ 1, hφ 0, hφ 1]

/-- **Proposition 14.1**, for a spinor field `ψ : ℝ⁴ → ℂ⁴` with partial derivatives
`∂_μ ψ(x) = fderiv ℝ ψ x e_μ`: at each point `x`, the Dirac equation
`∑_μ γ^μ ∂_μ ψ(x) = ψ(x)` (Equation (14.1)) is equivalent to the two-spinor equations (14.4a)
and (14.4b) for the components `φ = (ψ_0, ψ_1)` and `χ = (ψ_2, ψ_3)`. -/
theorem dirac_gamma_iff_spinor_fderiv (ψ : (Fin 4 → ℝ) → (Fin 4 → ℂ)) (x : Fin 4 → ℝ) :
    let φ : Fin 2 → ℂ := ![ψ x 0, ψ x 1]
    let χ : Fin 2 → ℂ := ![ψ x 2, ψ x 3]
    let dφ : Fin 4 → Fin 2 → ℂ := fun μ ↦
      ![fderiv ℝ ψ x (Pi.single μ 1) 0, fderiv ℝ ψ x (Pi.single μ 1) 1]
    let dχ : Fin 4 → Fin 2 → ℂ := fun μ ↦
      ![fderiv ℝ ψ x (Pi.single μ 1) 2, fderiv ℝ ψ x (Pi.single μ 1) 3]
    (∑ μ : Fin 4, diracGamma μ *ᵥ fderiv ℝ ψ x (Pi.single μ 1) = ψ x) ↔
      (∀ A' : Fin 2, ∑ A : Fin 2, spinorDerivUpDown (fun μ ↦ dφ μ A) A A' = χ A') ∧
      (∀ A : Fin 2, ∑ A' : Fin 2, spinorDerivDownUp (fun μ ↦ dχ μ A') A A' = φ A) := by
  intro φ χ dφ dχ
  have hψ : ψ x = ![φ 0, φ 1, χ 0, χ 1] := by
    funext i; fin_cases i <;> rfl
  have hdψ : ∀ μ : Fin 4, fderiv ℝ ψ x (Pi.single μ 1) =
      ![dφ μ 0, dφ μ 1, dχ μ 0, dχ μ 1] := fun μ ↦ by
    funext i; fin_cases i <;> rfl
  simp_rw [hdψ, hψ]
  exact dirac_gamma_iff_spinor φ χ dφ dχ

/-! #### Subsection 14.1: the nontrivial spinor structure on `ℝ³ × S¹` -/

/-- `D_{A'}{}^B = ∑_A ∇^A{}_{A'} (L_·{}^B{}_A)`: the tensor `D` is the contraction of the operator
`∇^A{}_{A'}` with the connection difference `L`. -/
theorem s1ExampleContractedD_eq_sum_spinorDerivUpDown (A' B : Fin 2) :
    s1ExampleContractedD A' B =
      ∑ A : Fin 2, spinorDerivUpDown (fun μ ↦ s1ExampleL μ B A) A A' := by
  fin_cases A' <;> fin_cases B <;> dirac_simp

/-- The values of the tensor `D` of Subsection 14.1:
`D_{0'}{}^0 = D_{1'}{}^1 = 0`, `D_{1'}{}^0 = -i/(2√2)` and `D_{0'}{}^1 = i/(2√2)`.

The thesis prints `D_{1'}{}^0 = -D_{0'}{}^1 = i/(2√2)`, with the opposite sign. The difference
comes from the index lowering in `L_{AA'}{}^B{}_C` (see `s1ExampleLSpinor`); the values here are
the ones for which the two-spinor equations agree with the gamma-matrix Dirac equation, as
`s1Example_twisted_dirac_iff_spinor` checks. -/
theorem s1Example_contractedD_vals :
    s1ExampleContractedD 0 0 = 0 ∧
    s1ExampleContractedD 1 1 = 0 ∧
    s1ExampleContractedD 1 0 = -I / (2 * (√2 : ℂ)) ∧
    s1ExampleContractedD 0 1 = I / (2 * (√2 : ℂ)) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> dirac_simp <;> ring

/-- Replacing `∂_μ φ_A` by `∂_μ φ_A - L_μ{}^B{}_A φ_B` changes `∇^A{}_{A'} φ_A` by
`-D_{A'}{}^B φ_B`. -/
private lemma sum_spinorDerivUpDown_twisted (φ : Fin 2 → ℂ) (pφ : Fin 4 → Fin 2 → ℂ)
    (A' : Fin 2) :
    ∑ A : Fin 2, spinorDerivUpDown
        (fun μ ↦ pφ μ A - ∑ B : Fin 2, s1ExampleL μ B A * φ B) A A' =
      (∑ A : Fin 2, spinorDerivUpDown (fun μ ↦ pφ μ A) A A') -
        ∑ B : Fin 2, s1ExampleContractedD A' B * φ B := by
  fin_cases A' <;> dirac_simp <;> ring

/-- Replacing `∂_μ χ_{A'}` by `∂_μ χ_{A'} - L̄_μ{}^{B'}{}_{A'} χ_{B'}` changes
`∇_A{}^{A'} χ_{A'}` by `-D̄_A{}^{B'} χ_{B'}`. -/
private lemma sum_spinorDerivDownUp_twisted (χ : Fin 2 → ℂ) (pχ : Fin 4 → Fin 2 → ℂ)
    (A : Fin 2) :
    ∑ A' : Fin 2, spinorDerivDownUp
        (fun μ ↦ pχ μ A' - ∑ B' : Fin 2, star (s1ExampleL μ B' A') * χ B') A A' =
      (∑ A' : Fin 2, spinorDerivDownUp (fun μ ↦ pχ μ A') A A') -
        ∑ B' : Fin 2, star (s1ExampleContractedD A B') * χ B' := by
  have htwo : (starRingEnd ℂ) (2 : ℂ) = 2 := map_ofNat (starRingEnd ℂ) 2
  fin_cases A <;> dirac_simp <;> simp only [htwo] <;> ring

/-- **Subsection 14.1**, the Dirac equation for the nontrivial spinor structure on `ℝ³ × S¹`.
With the covariant derivatives `∇'_μ φ_A = ∂_μ φ_A - L_μ{}^B{}_A φ_B` and
`∇'_μ χ_{A'} = ∂_μ χ_{A'} - L̄_μ{}^{B'}{}_{A'} χ_{B'}` in place of `∂_μ`, the gamma-matrix Dirac
equation is equivalent to the modified two-spinor equations
`∇^A{}_{A'} φ_A - D_{A'}{}^B φ_B = χ_{A'}` and `∇_A{}^{A'} χ_{A'} - D̄_A{}^{B'} χ_{B'} = φ_A`.

Here `D` is `s1ExampleContractedD`, whose values differ in sign from those printed in the
thesis (see `s1Example_contractedD_vals`); with the printed values the equivalence fails.
As in `dirac_gamma_iff_spinor`, `pφ μ` and `pχ μ` are the values of `∂_μ φ` and `∂_μ χ` at a
point. -/
theorem s1Example_twisted_dirac_iff_spinor (φ χ : Fin 2 → ℂ)
    (pφ pχ : Fin 4 → Fin 2 → ℂ) :
    let dφ : Fin 4 → Fin 2 → ℂ := fun μ A ↦ pφ μ A - ∑ B : Fin 2, s1ExampleL μ B A * φ B
    let dχ : Fin 4 → Fin 2 → ℂ := fun μ A' ↦
      pχ μ A' - ∑ B' : Fin 2, star (s1ExampleL μ B' A') * χ B'
    let ψ : Fin 4 → ℂ := ![φ 0, φ 1, χ 0, χ 1]
    let dψ : Fin 4 → Fin 4 → ℂ := fun μ ↦ ![dφ μ 0, dφ μ 1, dχ μ 0, dχ μ 1]
    (∑ μ : Fin 4, diracGamma μ *ᵥ dψ μ = ψ) ↔
      (∀ A' : Fin 2,
        (∑ A : Fin 2, spinorDerivUpDown (fun μ ↦ pφ μ A) A A') -
          ∑ B : Fin 2, s1ExampleContractedD A' B * φ B = χ A') ∧
      (∀ A : Fin 2,
        (∑ A' : Fin 2, spinorDerivDownUp (fun μ ↦ pχ μ A') A A') -
          ∑ B' : Fin 2, star (s1ExampleContractedD A B') * χ B' = φ A) := by
  intro dφ dχ ψ dψ
  have hdir := dirac_gamma_iff_spinor φ χ dφ dχ
  dsimp only at hdir
  rw [hdir]
  simp only [dφ, dχ, sum_spinorDerivUpDown_twisted, sum_spinorDerivDownUp_twisted]

end Papers.arxiv_math_ph_0106007
