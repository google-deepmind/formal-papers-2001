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

public import Papers.arxiv_math_ph_0106007.SO4Covering

import TauCeti.AlgebraicTopology.FundamentalGroup.Basic
import TauCeti.Topology.Homotopy.Covering
import TauCeti.Topology.Homotopy.HomotopyGroup.HomotopyEquiv
import TauCeti.Topology.Homotopy.Monodromy.Functoriality

/-!
# The inclusion `SO₀(1, 3) → GL⁺(4, ℝ)` is an isomorphism on `π₁`

The Corollary of Section 8 of `arXiv:math-ph/0106007v2` applies Propositions 8.3 and 8.4 to the
reduction of the oriented frame bundle `F⁺M` to a Lorentz structure. Those propositions need
the inclusion of structure groups `SO₀(1, 3) → GL⁺(4, ℝ)` to induce an isomorphism of
fundamental groups. The thesis obtains this from the maximal compact subgroups (Appendix B):
both groups deformation retract onto `SO(3)` and `SO(4)` respectively, and
`π₁(SO(3)) → π₁(SO(4))` is an isomorphism `ℤ₂ → ℤ₂` (Appendix A).

This module proves that statement, `lorentzToGLPos_pi1_bijective`, along the square

```
SO(3) ────────→ SO(4)
  │               │
  ↓               ↓
SO₀(1, 3) ───→ GL⁺(4, ℝ)
```

in three steps.

* `blkSO3_SO4_pi1_bijective`: the block inclusion `SO(3) → SO(4)` is an isomorphism on `π₁`,
  because it is covered by the diagonal `SU(2) → SU(2) × SU(2)`, which is a bijection between
  the fibres `{±1}` and `{±(1, 1)}` of the two universal covers.
* `blkSO3ToLorentz_pi1_bijective`: the block inclusion `SO(3) → SO₀(1, 3)` is an isomorphism
  on `π₁`, because it is covered by `SU(2) → SL(2, ℂ)`, a bijection between the fibres `{±1}`.
* `so4ToGLPosHomotopyEquiv`: the inclusion `SO(4) → GL⁺(4, ℝ)` is a homotopy equivalence, by
  the polar decomposition of Proposition B.1.

The first two steps share the criterion `mapOfEq_bijective_of_bijOn_fibre`: a map of simply
connected covering spaces that is a bijection between the fibres over the base points induces
a bijection of the fundamental groups of the bases.
-/

public section

noncomputable section

open Matrix Set

namespace Papers.arxiv_math_ph_0106007

/-! ### A criterion for bijectivity on `π₁` -/

/-- Let `p : E → X` and `q : F → Y` be covering maps with `E` and `F` simply connected, and let
`g : E → F` cover `f : X → Y`. If `g` restricts to a bijection from the fibre of `p` over `x` to
the fibre of `q` over `y = f x`, then `f` induces a bijection `π₁(X, x) → π₁(Y, y)`.

Indeed monodromy identifies `π₁(X, x)` with the fibre over `x` and `π₁(Y, y)` with the fibre
over `y`, and under these identifications `f_*` becomes the restriction of `g`. -/
private lemma mapOfEq_bijective_of_bijOn_fibre {E F X Y : Type*}
    [TopologicalSpace E] [TopologicalSpace F] [TopologicalSpace X] [TopologicalSpace Y]
    [SimplyConnectedSpace E] [SimplyConnectedSpace F] {p : E → X} {q : F → Y}
    (hp : IsCoveringMap p) (hq : IsCoveringMap q) {g : C(E, F)} {f : C(X, Y)}
    (hgf : q ∘ g = f ∘ p) {x : X} {y : Y} (h : f x = y) (e : p ⁻¹' {x})
    (hfib : BijOn g (p ⁻¹' {x}) (q ⁻¹' {y})) :
    Function.Bijective (FundamentalGroup.mapOfEq f h) := by
  let e' : q ⁻¹' {y} := ⟨g e, hfib.mapsTo e.property⟩
  let φ := hp.fundamentalGroupEquivFiber e
  let ψ := hq.fundamentalGroupEquivFiber e'
  -- Under the monodromy identifications `φ` and `ψ`, the map `f_*` is the restriction of `g`.
  have hcomm : ∀ α : π₁(X, x), (ψ (FundamentalGroup.mapOfEq f h α) : F) = g (φ α) := fun α ↦ by
    simp only [φ, ψ, IsCoveringMap.fundamentalGroupEquivFiber_apply]
    exact hp.coe_monodromy_mapOfEq hq hgf h α e e' rfl
  constructor
  · intro α β hαβ
    have hg : g (φ α) = g (φ β) := by rw [← hcomm, ← hcomm, hαβ]
    exact φ.injective (Subtype.ext (hfib.injOn (φ α).property (φ β).property hg))
  · intro β
    obtain ⟨a, ha, hga⟩ := hfib.surjOn (ψ β).property
    refine ⟨φ.symm ⟨a, ha⟩, ψ.injective (Subtype.ext ?_)⟩
    rw [hcomm, Equiv.apply_symm_apply, hga]

/-! ### The block inclusion `SO(3) → SO(4)` -/

/-- The diagonal `SU(2) → SU(2) × SU(2)`, which covers the block inclusion `SO(3) → SO(4)`. -/
private def su2Diag : C(Matrix.specialUnitaryGroup (Fin 2) ℂ,
    Matrix.specialUnitaryGroup (Fin 2) ℂ × Matrix.specialUnitaryGroup (Fin 2) ℂ) :=
  ⟨fun u ↦ (u, u), continuous_id.prodMk continuous_id⟩

/-- The diagonal is a bijection from the fibre `{1, -1}` of `SU(2) → SO(3)` over `1` to the
fibre `{(1, 1), (-1, -1)}` of `SU(2) × SU(2) → SO(4)` over `1`. -/
private lemma su2Diag_bijOn_fibre : BijOn su2Diag (rhoSU2 ⁻¹' {1}) (rhoSU2Prod ⁻¹' {1}) := by
  refine ⟨fun u hu ↦ ?_, fun u _ v _ huv ↦ congrArg Prod.fst huv, fun uv huv ↦ ?_⟩
  · -- Unfold the fibre of `rhoSU2Prod` at the diagonal point `(u, u)`.
    change rhoSU2Prod (u, u) = 1
    rw [rhoSU2Prod_diag, mem_singleton_iff.mp hu, map_one]
  · rcases (rhoSU2Prod_ker uv).mp (mem_singleton_iff.mp huv) with rfl | rfl
    · exact ⟨1, map_one rhoSU2, rfl⟩
    · exact ⟨negOneSU2, (rhoSU2_ker negOneSU2).mpr (Or.inr rfl), rfl⟩

/-- The block inclusion `SO(3) → SO(4)` induces an isomorphism `π₁(SO(3), 1) → π₁(SO(4), 1)`. -/
theorem blkSO3_SO4_pi1_bijective :
    Function.Bijective
      (FundamentalGroup.mapOfEq blkSO3ToSO4.toContinuousMap (map_one blkSO3ToSO4)) :=
  mapOfEq_bijective_of_bijOn_fibre rhoSU2_isCoveringMap rhoSU2Prod_isCoveringMap
    (g := su2Diag) (f := blkSO3ToSO4.toContinuousMap) (funext rhoSU2Prod_diag)
    (map_one blkSO3ToSO4) ⟨1, map_one rhoSU2⟩ su2Diag_bijOn_fibre

/-! ### The inclusion of structure groups -/

/-- The inclusion of structure groups `SO₀(1, 3) →ₜ* GL⁺(4, ℝ)`, as a continuous group
homomorphism. -/
def lorentzToGLPos : LorentzSO0 →ₜ* GLPos 4 where
  toFun A := ⟨Matrix.SpecialLinearGroup.toGL A.val, by
    rw [mem_glPos_iff]
    -- Unfold determinant of `A.val ∈ SL(4, ℝ)`.
    change 0 < A.val.val.det
    rw [A.val.property]
    norm_num⟩
  map_one' := Subtype.ext (map_one Matrix.SpecialLinearGroup.toGL)
  map_mul' A B := Subtype.ext (map_mul Matrix.SpecialLinearGroup.toGL A.val B.val)
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    rw [Units.continuous_iff]
    have hcoe : Continuous fun A : LorentzSO0 ↦ (A.val.val : Matrix (Fin 4) (Fin 4) ℝ) :=
      continuous_induced_dom.comp continuous_induced_dom
    refine ⟨hcoe, ?_⟩
    have hinv_eq : (fun A : LorentzSO0 ↦ (Matrix.SpecialLinearGroup.toGL A.val).inv) =
        fun A ↦ Matrix.adjugate A.val.val := by
      funext A
      exact Matrix.SpecialLinearGroup.coe_inv A.val
    -- Unfold `Units.inv` component for continuity.
    change Continuous fun A : LorentzSO0 ↦ (Matrix.SpecialLinearGroup.toGL A.val).inv
    rw [hinv_eq]
    exact hcoe.matrix_adjugate


/-! ### The block inclusion `SO(3) → SO₀(1, 3)` -/

/-- The block matrix `diag(1, R)` of a rotation `R` preserves the Lorentz metric
`η = diag(1, -1, -1, -1)`. -/
private lemma blkSO3_transpose_eta_mul (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    (blkSO3 R.val)ᵀ * etaMatrix 1 3 * blkSO3 R.val = etaMatrix 1 3 := by
  have h0 : ∀ j : Fin 4, blkSO3 R.val 0 j = if j = 0 then 1 else 0 := fun j ↦ by
    fin_cases j <;> simp [blkSO3]
  have hc0 : ∀ i : Fin 4, blkSO3 R.val i 0 = if i = 0 then 1 else 0 := fun i ↦ by
    fin_cases i <;> simp [blkSO3]
  have hss : ∀ i j : Fin 3, blkSO3 R.val i.succ j.succ = R.val i j := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> rfl
  have hR : R.valᵀ * R.val = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using
      Matrix.mem_unitaryGroup_iff'.mp (Matrix.mem_specialOrthogonalGroup_iff.mp R.property).left
  have heta0 : etaDiag 1 3 0 = 1 := by simp [etaDiag]
  have hetas : ∀ k : Fin 3, etaDiag 1 3 k.succ = -1 := fun k ↦ by simp [etaDiag]
  ext i j
  rw [etaMatrix, Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.transpose_apply, Matrix.diagonal_apply,
    Fin.sum_univ_succ (n := 3), h0, heta0, hetas]
  refine Fin.cases ?_ (fun i ↦ ?_) i
  · refine Fin.cases ?_ (fun j ↦ ?_) j
    · simp [hc0, heta0]
    · simp [hc0, (Fin.succ_ne_zero j).symm, Fin.succ_ne_zero]
  · refine Fin.cases ?_ (fun j ↦ ?_) j
    · simp [hc0, Fin.succ_ne_zero]
    · -- The spatial block: the `(i, j)` entry is `-(Rᵀ R) i j = -δ i j`.
      simp only [Fin.succ_ne_zero, ↓reduceIte, zero_mul, zero_add, hss, mul_neg, mul_one,
        neg_mul, Finset.sum_neg_distrib, Fin.succ_inj, hetas]
      have hij := congrFun (congrFun hR i) j
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] at hij
      rw [hij]
      split_ifs <;> ring

/-- The block inclusion `SO(3) →ₜ* SO₀(1, 3)`, `R ↦ diag(1, R)`, as a continuous group
homomorphism. -/
def blkSO3ToLorentz : Matrix.specialOrthogonalGroup (Fin 3) ℝ →ₜ* LorentzSO0 where
  toFun R :=
    let M : Matrix.SpecialLinearGroup (Fin 4) ℝ := ⟨blkSO3 R.val,
      blkSO3ToSO4_val R ▸
        (Matrix.mem_specialOrthogonalGroup_iff.mp (blkSO3ToSO4 R).property).right⟩
    ⟨M, mem_lorentzSO0_iff.mpr ⟨blkSO3_transpose_eta_mul R, by
      -- Expose `(0, 0)` entry of `blkSO3 R.val`.
      change 0 < blkSO3 R.val 0 0
      simp [blkSO3]⟩⟩
  map_one' := by
    apply Subtype.ext; apply Subtype.ext; ext i j
    fin_cases i <;> fin_cases j <;> simp [blkSO3]
  map_mul' A B := by
    apply Subtype.ext; apply Subtype.ext
    -- Unfold matrix multiplication in `LorentzSO0`.
    change blkSO3 (A.val * B.val) = blkSO3 A.val * blkSO3 B.val
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [blkSO3, Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_four]
  continuous_toFun := by
    have hcoe : Continuous fun A : Matrix.specialOrthogonalGroup (Fin 3) ℝ ↦
        (A.val : Matrix (Fin 3) (Fin 3) ℝ) := continuous_induced_dom
    refine Continuous.subtype_mk (Continuous.subtype_mk (continuous_matrix fun i j ↦ ?_) _) _
    fin_cases i <;> fin_cases j <;>
      first
      | exact continuous_const
      | ( -- Expose matrix entry projection on `SO(3)`.
          change Continuous fun A : Matrix.specialOrthogonalGroup (Fin 3) ℝ ↦ A.val _ _;
          exact (continuous_apply_apply _ _).comp hcoe)

/-- The inclusion `SU(2) → SL(2, ℂ)` covers the block inclusion `SO(3) → SO₀(1, 3)`. -/
private lemma rhoLorentz_su2ToSL2 (u : Matrix.specialUnitaryGroup (Fin 2) ℂ) :
    rhoLorentz (su2ToSL2 u) = blkSO3ToLorentz (rhoSU2 u) := by
  apply Subtype.ext; apply Subtype.ext
  -- Compare the underlying matrices of `rhoLorentz (su2ToSL2 u)` and `blkSO3 (rhoSU2 u)`.
  change (rhoLorentz (su2ToSL2 u)).val.val = blkSO3 (rhoSU2 u).val
  rw [coe_rhoLorentz, rhoMatrix_su2_eq_blkSO3]

/-- The inclusion `SU(2) → SL(2, ℂ)` is injective. -/
private lemma su2ToSL2_injective : Function.Injective su2ToSL2 := fun _ _ h ↦
  Subtype.ext (congrArg (fun x : Matrix.SpecialLinearGroup (Fin 2) ℂ ↦
    (x : Matrix (Fin 2) (Fin 2) ℂ)) h)

/-- The two points `1` and `-1` of the fibre of `SU(2) → SO(3)` over `1` are distinct, because
that fibre has two elements. -/
private lemma negOneSU2_ne_one_of_fiber_card : negOneSU2 ≠ 1 := by
  intro h
  have hsub : (rhoSU2 ⁻¹' {1} : Set (Matrix.specialUnitaryGroup (Fin 2) ℂ)) = {1} := by
    ext u
    simp [rhoSU2_ker, h]
  have hcard := rhoSU2_fiber_card 1
  rw [hsub, Nat.card_unique] at hcard
  omega

/-- The inclusion `SU(2) → SL(2, ℂ)` sends `-1` to `-1`: the image lies in the kernel `{1, -1}`
of `SL(2, ℂ) → SO₀(1, 3)` and is not `1`. -/
private lemma su2ToSL2_negOneSU2 : su2ToSL2 negOneSU2 = -1 := by
  have hker : rhoLorentz (su2ToSL2 negOneSU2) = 1 := by
    rw [rhoLorentz_su2ToSL2, (rhoSU2_ker negOneSU2).mpr (Or.inr rfl), map_one]
  rcases (rhoLorentz_ker _).mp hker with h1 | hneg
  · exact absurd (su2ToSL2_injective (h1.trans (map_one su2ToSL2).symm))
      negOneSU2_ne_one_of_fiber_card
  · exact hneg

/-- The inclusion `SU(2) → SL(2, ℂ)` is a bijection from the fibre `{1, -1}` of `SU(2) → SO(3)`
over `1` to the fibre `{1, -1}` of `SL(2, ℂ) → SO₀(1, 3)` over `1`. -/
private lemma su2ToSL2_bijOn_fibre :
    BijOn su2ToSL2.toContinuousMap (rhoSU2 ⁻¹' {1}) (rhoLorentz ⁻¹' {1}) := by
  refine ⟨fun u hu ↦ ?_, fun u _ v _ huv ↦ su2ToSL2_injective huv, fun s hs ↦ ?_⟩
  · -- Unfold the fibre of `rhoLorentz` at `su2ToSL2 u`.
    change rhoLorentz (su2ToSL2 u) = 1
    rw [rhoLorentz_su2ToSL2, mem_singleton_iff.mp hu, map_one]
  · rcases (rhoLorentz_ker s).mp (mem_singleton_iff.mp hs) with rfl | rfl
    · exact ⟨1, map_one rhoSU2, map_one su2ToSL2⟩
    · exact ⟨negOneSU2, (rhoSU2_ker negOneSU2).mpr (Or.inr rfl), su2ToSL2_negOneSU2⟩

/-- The block inclusion `SO(3) → SO₀(1, 3)` induces an isomorphism
`π₁(SO(3), 1) → π₁(SO₀(1, 3), 1)`. -/
private lemma blkSO3ToLorentz_pi1_bijective :
    Function.Bijective
      (FundamentalGroup.mapOfEq blkSO3ToLorentz.toContinuousMap (map_one blkSO3ToLorentz)) :=
  mapOfEq_bijective_of_bijOn_fibre rhoSU2_isCoveringMap rhoLorentz_isCoveringMap
    (g := su2ToSL2.toContinuousMap) (f := blkSO3ToLorentz.toContinuousMap)
    (funext rhoLorentz_su2ToSL2) (map_one blkSO3ToLorentz) ⟨1, map_one rhoSU2⟩
    su2ToSL2_bijOn_fibre

/-! ### The inclusion `SO(4) → GL⁺(4, ℝ)` is a homotopy equivalence -/

/-- The inclusion `SL(4, ℝ) → SL(4, ℝ) × ℝ_{>0}`, `A ↦ (A, 1)`, is a homotopy equivalence: the
second factor contracts linearly to `1`. -/
private def slProdPosHomotopyEquiv :
    ContinuousMap.HomotopyEquiv (Matrix.SpecialLinearGroup (Fin 4) ℝ)
      (Matrix.SpecialLinearGroup (Fin 4) ℝ × {t : ℝ // 0 < t}) where
  toFun := ⟨fun A ↦ (A, ⟨1, one_pos⟩), continuous_id.prodMk continuous_const⟩
  invFun := ⟨Prod.fst, continuous_fst⟩
  left_inv := ContinuousMap.Homotopic.refl _
  right_inv := ⟨{
    toFun := fun ⟨s, p⟩ ↦
      (p.fst, ⟨(1 - (s : ℝ)) * 1 + (s : ℝ) * p.snd.val, by
        by_cases hs : (s : ℝ) = 0
        · simp [hs]
        · have hs' : 0 < (s : ℝ) := lt_of_le_of_ne s.property.left (Ne.symm hs)
          nlinarith [s.property.right, p.snd.property, mul_pos hs' p.snd.property]⟩)
    continuous_toFun := by
      refine (continuous_fst.comp continuous_snd).prodMk (Continuous.subtype_mk ?_ _)
      fun_prop
    map_zero_left := fun p ↦ by ext <;> simp
    map_one_left := fun p ↦ by ext <;> simp }⟩

/-- The inclusion `SO(4) → GL⁺(4, ℝ)` as a homotopy equivalence, composed of the polar
decomposition `SO(4) ≃ₕ SL(4, ℝ)` of Proposition B.1, the inclusion
`SL(4, ℝ) → SL(4, ℝ) × ℝ_{>0}` and the homeomorphism `SL(4, ℝ) × ℝ_{>0} ≃ₜ GL⁺(4, ℝ)`. -/
private def so4ToGLPosHomotopyEquiv :
    ContinuousMap.HomotopyEquiv (Matrix.specialOrthogonalGroup (Fin 4) ℝ) (GLPos 4) :=
  ((soHomotopyEquivSLReal (Fin 4)).trans slProdPosHomotopyEquiv).trans
    (slRealProdPosHomeomorphGLPos 4 (by norm_num)).toHomotopyEquiv

/-- The homotopy equivalence `so4ToGLPosHomotopyEquiv` is the inclusion on underlying matrices. -/
private lemma so4ToGLPosHomotopyEquiv_val (A : Matrix.specialOrthogonalGroup (Fin 4) ℝ) :
    (so4ToGLPosHomotopyEquiv.toFun A).val.val = A.val := by
  -- Unfold `so4ToGLPosHomotopyEquiv.toFun` through Cartan/polar embeddings.
  change (slRealProdPosHomeomorphGLPos 4 (by norm_num)
    ((soHomotopyEquivSLReal (Fin 4)).toFun A, ⟨1, one_pos⟩)).val.val = A.val
  rw [slRealProdPosHomeomorphGLPos_apply_val, one_smul, soHomotopyEquivSLReal_apply]

/-- The homotopy equivalence `so4ToGLPosHomotopyEquiv` preserves the base point `1`. -/
private lemma so4ToGLPosHomotopyEquiv_one : so4ToGLPosHomotopyEquiv.toFun 1 = 1 := by
  apply Subtype.ext; apply Units.ext
  rw [so4ToGLPosHomotopyEquiv_val]
  rfl

/-- A homotopy equivalence `e : X ≃ₕ Y` induces a bijection `π₁(X, x) → π₁(Y, e x)`. -/
private lemma homotopyEquiv_pi1_bijective {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : ContinuousMap.HomotopyEquiv X Y) (x : X) {y : Y} (h : e.toFun x = y) :
    Function.Bijective (FundamentalGroup.mapOfEq e.toFun h) := by
  subst h
  exact (HomotopyGroup.bijective_map_iff_bijective_mapOfEq e.toFun rfl).mp
    (HomotopyGroup.map_bijective_of_homotopyEquiv e x)

/-- The inclusion `SO(4) → GL⁺(4, ℝ)` induces an isomorphism `π₁(SO(4), 1) → π₁(GL⁺(4, ℝ), 1)`,
because it is a homotopy equivalence. -/
private lemma so4ToGLPos_pi1_bijective :
    Function.Bijective
      (FundamentalGroup.mapOfEq so4ToGLPosHomotopyEquiv.toFun so4ToGLPosHomotopyEquiv_one) :=
  homotopyEquiv_pi1_bijective so4ToGLPosHomotopyEquiv 1 so4ToGLPosHomotopyEquiv_one

/-! ### The inclusion `SO₀(1, 3) → GL⁺(4, ℝ)` -/

/-- The square of inclusions commutes: `SO(3) → SO₀(1, 3) → GL⁺(4, ℝ)` equals
`SO(3) → SO(4) → GL⁺(4, ℝ)`. -/
private lemma lorentzToGLPos_comp_blkSO3ToLorentz :
    lorentzToGLPos.toContinuousMap.comp blkSO3ToLorentz.toContinuousMap =
      so4ToGLPosHomotopyEquiv.toFun.comp blkSO3ToSO4.toContinuousMap := by
  apply ContinuousMap.ext; intro R
  apply Subtype.ext; apply Units.ext
  -- Compare matrix values of both composites on `R ∈ SO(3)`.
  change blkSO3 R.val = (so4ToGLPosHomotopyEquiv.toFun (blkSO3ToSO4 R)).val.val
  rw [so4ToGLPosHomotopyEquiv_val, blkSO3ToSO4_val]

/-- The inclusion `SO₀(1, 3) → GL⁺(4, ℝ)` induces an isomorphism
`π₁(SO₀(1, 3), 1) → π₁(GL⁺(4, ℝ), 1)`. This is the hypothesis on structure groups needed to
apply Propositions 8.3 and 8.4 in the Corollary of Section 8.

In the commutative square of inclusions of `SO(3)`, `SO(4)`, `SO₀(1, 3)` and `GL⁺(4, ℝ)` the
other three maps induce isomorphisms on `π₁`, hence so does the fourth. -/
theorem lorentzToGLPos_pi1_bijective :
    Function.Bijective
      (FundamentalGroup.mapOfEq lorentzToGLPos.toContinuousMap (map_one lorentzToGLPos)) := by
  -- On `π₁`, the composite through `SO₀(1, 3)` equals the composite through `SO(4)`.
  have hsquare :
      FundamentalGroup.mapOfEq lorentzToGLPos.toContinuousMap (map_one lorentzToGLPos) ∘
        FundamentalGroup.mapOfEq blkSO3ToLorentz.toContinuousMap (map_one blkSO3ToLorentz) =
      FundamentalGroup.mapOfEq so4ToGLPosHomotopyEquiv.toFun so4ToGLPosHomotopyEquiv_one ∘
        FundamentalGroup.mapOfEq blkSO3ToSO4.toContinuousMap (map_one blkSO3ToSO4) := by
    funext α
    simp only [Function.comp_apply, FundamentalGroup.mapOfEq_comp]
    exact FundamentalGroup.mapOfEq_congr lorentzToGLPos_comp_blkSO3ToLorentz _ _ α
  refine (Function.Bijective.of_comp_iff _ blkSO3ToLorentz_pi1_bijective).mp ?_
  rw [hsquare]
  exact so4ToGLPos_pi1_bijective.comp blkSO3_SO4_pi1_bijective

end Papers.arxiv_math_ph_0106007
