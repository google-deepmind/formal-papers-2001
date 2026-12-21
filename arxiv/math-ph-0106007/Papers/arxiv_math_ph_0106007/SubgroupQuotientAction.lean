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

public import Papers.arxiv_math_ph_0106007.SpinorStructures

import Mathlib.Topology.Homotopy.Lifting
import TauCeti.Topology.Covering.Homeomorph
import TauCeti.Topology.Covering.Prod

/-!
# The action of `G̃` on the covering space of `P` attached to a subgroup of `π₁(P)`

This module carries out the first half of the proof of Proposition 7.9 of
`arXiv:math-ph/0106007v2` (Subsection 7.2, sufficient conditions).

Let `P → M` be a principal `G`-bundle, `ρ : G̃ → G` a covering homomorphism from a simply
connected group, `p₀ ∈ P`, and `K ≤ π₁(P, p₀)`. The thesis takes `Q` to be the covering space of
`P` with `u_*(π₁(Q)) = K`, realised as homotopy classes of paths in `P` from `p₀` modulo `K`;
here `Q` is `TauCeti.UniversalCover.SubgroupQuotient p₀ K` and `u` is `subgroupQuotientProj p₀ K`.
The thesis defines the action of `G̃` on `Q` by `[γ] · g̃ = [γ ⋆ (γ(1) · ρ ∘ τ)]`, where `τ` is any
path in `G̃` from `1` to `g̃`.

## Main declarations

* `coverAct ρ p₀ K g̃ : Q → Q`: the right action of `g̃` on `Q`, with `coverAct_one` and
  `coverAct_mul`.
* `subgroupQuotientProj_coverAct`: `u(q · g̃) = u(q) · ρ(g̃)`.
* `coverAct_free`: if `i_*` is injective and `K ∩ i_*(π₁(G, 1))` is trivial, the action is free.
* `coverAct_transitive`: if `K` and `i_*(π₁(G, 1))` generate `π₁(P, p₀)`, the action is
  transitive on each fibre of `Q → M`.
* `continuous_coverAct`: the action `Q × G̃ → Q` is continuous.

The module also provides `exists_localSection_of_isLocalHomeomorph`, a continuous local section
with open image through any point of the source of a local homeomorphism.
-/

public section

noncomputable section

open Bundle MulOpposite Set Topology
open TauCeti TauCeti.PrincipalBundle TauCeti.UniversalCover
open scoped unitInterval

namespace Papers.arxiv_math_ph_0106007

/-! ### Local sections of local homeomorphisms -/

/-- A local homeomorphism `p : E → X` has, through every point `e`, a continuous local section
`s` defined on an open neighbourhood `W` of `p e`, with open image. -/
theorem exists_localSection_of_isLocalHomeomorph {E X : Type*} [TopologicalSpace E]
    [TopologicalSpace X] {p : E → X} (hp : IsLocalHomeomorph p) (e : E) :
    ∃ (W : Set X) (s : W → E) (hW : p e ∈ W), IsOpen W ∧ Continuous s ∧
      (∀ w, p (s w) = w) ∧ s ⟨p e, hW⟩ = e ∧ IsOpen (Set.range s) := by
  obtain ⟨φ, he, rfl⟩ := hp e
  refine ⟨φ.target, fun w ↦ φ.symm w, φ.map_source he, φ.open_target,
    φ.continuousOn_symm.comp_continuous continuous_subtype_val fun w ↦ w.property,
    fun w ↦ φ.right_inv w.property, φ.left_inv he, ?_⟩
  have hrange : Set.range (fun w : φ.target ↦ φ.symm w) = φ.source := by
    ext x
    constructor
    · rintro ⟨w, rfl⟩
      exact φ.map_target w.property
    · exact fun hx ↦ ⟨⟨φ x, φ.map_source hx⟩, φ.left_inv hx⟩
  rw [hrange]
  exact φ.open_source

/-! ### Endpoints of lifted paths in the covering space attached to a subgroup -/

section LiftedPaths

variable {X : Type*} [TopologicalSpace X] [LocallyPathConnectedSpace X]
  [SemilocallySimplyConnectedSpace X]

/-- The lift to the universal cover of a path `γ` in `X`, starting at the class `e`, ends at the
class of the path of `e` followed by `γ`. -/
private lemma universalCover_liftPath_one (x₀ : X) (e : UniversalCover x₀) {y : X}
    (γ : Path e.proj y) (hγ0 : γ.toContinuousMap 0 = e.proj) :
    (UniversalCover.isCoveringMap x₀).liftPath γ.toContinuousMap e hγ0 1 =
      UniversalCover.mk y (e.path.trans (Path.Homotopic.Quotient.mk γ)) := by
  obtain ⟨α, rfl⟩ := UniversalCover.surjective_ofBasedPath x₀ e
  let γ' : Path (BasedPath.endpoint α) y := γ.cast (proj_ofBasedPath x₀ α).symm rfl
  have hlift : (UniversalCover.isCoveringMap x₀).liftPath γ.toContinuousMap (ofBasedPath x₀ α) hγ0 =
      (UniversalCover.isCoveringMap x₀).liftPath (γ' : C(I, X)) (ofBasedPath x₀ α)
        (by simp [γ']) := by
    apply ((UniversalCover.isCoveringMap x₀).eq_liftPath_iff' _).mpr
    exact ⟨(UniversalCover.isCoveringMap x₀).liftPath_lifts _ _ hγ0,
      (UniversalCover.isCoveringMap x₀).liftPath_zero _ _ hγ0⟩
  rw [hlift, UniversalCover.liftPath_apply_one_eq_ofBasedPath_append γ', BasedPath.append,
    UniversalCover.ofBasedPath_ofPath]
  -- It remains to compare `α ⋆ γ'` with `(path of [α]) ⋆ γ`, which differ by a cast.
  have hα_mk : ofBasedPath x₀ α =
      UniversalCover.mk α.endpoint (Path.Homotopic.Quotient.mk α.toPath) :=
    UniversalCover.ofBasedPath_ofPath α.toPath
  suffices ∀ (e' : UniversalCover x₀) (he' : e' = UniversalCover.mk α.endpoint
      (Path.Homotopic.Quotient.mk α.toPath)) (γ₀ : Path e'.proj y),
      UniversalCover.mk y (Path.Homotopic.Quotient.mk (α.toPath.trans (γ₀.cast
        (congrArg UniversalCover.proj he').symm rfl))) =
      UniversalCover.mk y (e'.path.trans (Path.Homotopic.Quotient.mk γ₀)) from
    this (ofBasedPath x₀ α) hα_mk γ
  rintro _ rfl γ₀
  exact congrArg (UniversalCover.mk y)
    (congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun _ ↦ rfl)))

/-- Let `Γ` be a path in `Q = SubgroupQuotient x₀ K` starting at the class of `e` and lifting
the path `γ` in `X`. Then `Γ` ends at the class of the path of `e` followed by `γ`. -/
private lemma subgroupQuotient_liftPath_one (x₀ : X) (K : Subgroup π₁(X, x₀))
    {e : UniversalCover x₀} {y : X} {q : SubgroupQuotient x₀ K}
    (γ : Path e.proj y) (Γ : Path (Quotient.mk'' e) q)
    (hΓ : ∀ t, subgroupQuotientProj x₀ K (Γ t) = γ t) :
    q = Quotient.mk'' (UniversalCover.mk y (e.path.trans (Path.Homotopic.Quotient.mk γ))) := by
  have hγ0 : γ.toContinuousMap 0 = e.proj := γ.source
  have hcov : IsCoveringMap (subgroupQuotientProj x₀ K) := isCoveringMap_subgroupQuotientProj x₀ K
  -- `Γ'` is the image in `Q` of the lift of `γ` to the universal cover.
  let γuc : C(I, UniversalCover x₀) :=
    (UniversalCover.isCoveringMap x₀).liftPath γ.toContinuousMap e hγ0
  let Γ' : C(I, SubgroupQuotient x₀ K) :=
    ⟨subgroupQuotientMap x₀ K ∘ γuc,
      (isQuotientCoveringMap_subgroupQuotientMap x₀ K).isCoveringMap.continuous.comp γuc.continuous⟩
  have hΓ0 : γ.toContinuousMap 0 = subgroupQuotientProj x₀ K (Quotient.mk'' e) := by
    rw [subgroupQuotientProj_mk]
    exact hγ0
  -- Both `Γ` and `Γ'` are the lift of `γ` to `Q` starting at the class of `e`.
  have h1 : Γ.toContinuousMap = hcov.liftPath γ.toContinuousMap (Quotient.mk'' e) hΓ0 :=
    (hcov.eq_liftPath_iff' hΓ0).mpr ⟨funext hΓ, Γ.source⟩
  have h2 : Γ' = hcov.liftPath γ.toContinuousMap (Quotient.mk'' e) hΓ0 := by
    refine (hcov.eq_liftPath_iff' hΓ0).mpr ⟨funext fun t ↦ ?_, ?_⟩
    · have h := congrFun (subgroupQuotientProj_comp_subgroupQuotientMap x₀ K) (γuc t)
      -- Unfold `Γ' t` via `subgroupQuotientMap`.
      change subgroupQuotientProj x₀ K (subgroupQuotientMap x₀ K (γuc t)) = γ.toContinuousMap t
      rw [show subgroupQuotientProj x₀ K (subgroupQuotientMap x₀ K (γuc t)) =
        UniversalCover.proj (γuc t) from h]
      exact congrFun ((UniversalCover.isCoveringMap x₀).liftPath_lifts _ _ hγ0) t
    -- Unfold `Γ' 0`.
    · change subgroupQuotientMap x₀ K (γuc 0) = _
      rw [subgroupQuotientMap_apply, (UniversalCover.isCoveringMap x₀).liftPath_zero]
  have h12 : Γ 1 = Γ' 1 := congrArg (fun f : C(I, SubgroupQuotient x₀ K) ↦ f 1) (h1.trans h2.symm)
  rw [← Γ.target, h12]
  -- Unfold `Γ' 1`.
  change subgroupQuotientMap x₀ K (γuc 1) = _
  rw [subgroupQuotientMap_apply, universalCover_liftPath_one x₀ e γ hγ0]

end LiftedPaths

/-- Appending a class whose endpoint has been cast along `z' = z` gives, up to that cast, the
class obtained by appending the original. -/
private lemma trans_cast_heq {X : Type*} [TopologicalSpace X] {x y z z' : X}
    (q : Path.Homotopic.Quotient x y) (r : Path.Homotopic.Quotient y z) (h : z' = z) :
    q.trans (r.cast rfl h) ≍ q.trans r := by
  subst h
  rw [Path.Homotopic.Quotient.cast_rfl_rfl]

/-! ### Orbit paths

For `p ∈ P` and `g̃ ∈ G̃`, any path `τ` in `G̃` from `1` to `g̃` gives the path `p · ρ ∘ τ` in `P`
from `p` to `p · ρ(g̃)`. As `G̃` is simply connected, its homotopy class does not depend on `τ`. -/

section OrbitPaths

variable {M G Gtilde : Type*} [TopologicalSpace M]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group Gtilde] [TopologicalSpace Gtilde] {ρ : Gtilde →ₜ* G}
  {P : M → Type*} [TopologicalSpace (TotalSpace G P)] [∀ m, TopologicalSpace (P m)]
  [FiberBundle G P] [∀ m, MulAction Gᵐᵒᵖ (P m)] [PrincipalBundle G P]

/-- The orbit map `g̃ ↦ p · ρ(g̃)` from `G̃` to `P`. -/
private def orbitMap (ρ : Gtilde →ₜ* G) (p : TotalSpace G P) : C(Gtilde, TotalSpace G P) :=
  ⟨fun g ↦ op (ρ g) • p,
    Continuous.totalSpaceMk_smul (f := fun _ : Gtilde ↦ p.proj) continuous_const ρ.continuous⟩

private lemma orbitMap_one (ρ : Gtilde →ₜ* G) (p : TotalSpace G P) : orbitMap ρ p 1 = p := by
  simp [orbitMap]

/-- The path `t ↦ p · ρ(τ(t))` in `P`, for a path `τ` in `G̃` starting at `1`. -/
private def orbitPathOf (ρ : Gtilde →ₜ* G) (p : TotalSpace G P) {g : Gtilde}
    (τ : Path (1 : Gtilde) g) : Path p (op (ρ g) • p) :=
  (τ.map (orbitMap ρ p).continuous).cast (orbitMap_one ρ p).symm rfl

/-- The map `(s, t) ↦ γ(s) · ρ(τ(t))` from the unit square to `P`. -/
private def orbitSquare (ρ : Gtilde →ₜ* G) {x y : TotalSpace G P} (γ : Path x y) {g : Gtilde}
    (τ : Path (1 : Gtilde) g) : C(I × I, TotalSpace G P) where
  toFun st := op (ρ (τ st.snd)) • γ st.fst
  continuous_toFun := Continuous.totalSpaceMk_smul (f := fun st : I × I ↦ (γ st.fst).proj)
    (γ.continuous.comp continuous_fst) ((ρ.continuous.comp τ.continuous).comp continuous_snd)

/-- The path `t ↦ γ(t) · ρ(β(t))` in `P`: the image of the diagonal under
`(s, t) ↦ γ(s) · ρ(β(t))`. -/
private def orbitDiagPath (ρ : Gtilde →ₜ* G) {x y : TotalSpace G P} (γ : Path x y)
    {g₀ g : Gtilde} (β : Path g₀ g) : Path (op (ρ g₀) • x) (op (ρ g) • y) where
  toFun t := op (ρ (β t)) • γ t
  continuous_toFun := Continuous.totalSpaceMk_smul (f := fun t : I ↦ (γ t).proj) γ.continuous
    (ρ.continuous.comp β.continuous)
  source' := by simp [β.source, γ.source]
  target' := by simp [β.target, γ.target]

/-- The path in the unit square along the bottom edge and then up the right edge. -/
private def squareBottomRight : Path ((0 : I), (0 : I)) ((1 : I), (1 : I)) :=
  (Path.mk ⟨fun t ↦ (t, 0), continuous_id.prodMk continuous_const⟩ rfl rfl).trans
    (Path.mk ⟨fun t ↦ (1, t), continuous_const.prodMk continuous_id⟩ rfl rfl)

/-- The point `1/2` of the unit interval. -/
private def halfI : I := ⟨1 / 2, by norm_num, by norm_num⟩

/-- The path in the unit square up the left edge to height `1/2` and then along the straight
line to the top right corner. -/
private def squareLeftDiag : Path ((0 : I), (0 : I)) ((1 : I), (1 : I)) :=
  (show Path ((0 : I), (0 : I)) ((0 : I), halfI) from
    { toFun := fun t ↦ (0, ⟨(t : ℝ) / 2, by linarith [t.property.left],
        by linarith [t.property.right]⟩)
      continuous_toFun := by fun_prop
      source' := by ext <;> norm_num
      target' := by ext <;> norm_num [halfI] }).trans
    { toFun := fun t ↦ (t, ⟨1 / 2 + (t : ℝ) / 2, by linarith [t.property.left],
        by linarith [t.property.right]⟩)
      continuous_toFun := by fun_prop
      source' := by ext <;> norm_num [halfI]
      target' := by ext <;> norm_num }

/-- Along the bottom and right edges, `orbitSquare ρ γ τ` is `γ` followed by the orbit path of
`τ` at the endpoint of `γ`. -/
private lemma mk_orbitSquare_bottomRight (ρ : Gtilde →ₜ* G) {x y : TotalSpace G P}
    (γ : Path x y) {g : Gtilde} (τ : Path (1 : Gtilde) g) (h0 : x = orbitSquare ρ γ τ (0, 0))
    (h1 : op (ρ g) • y = orbitSquare ρ γ τ (1, 1)) :
    Path.Homotopic.Quotient.mk ((squareBottomRight.map (orbitSquare ρ γ τ).continuous).cast h0 h1) =
      (Path.Homotopic.Quotient.mk γ).trans (Path.Homotopic.Quotient.mk (orbitPathOf ρ y τ)) := by
  refine congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun t ↦ ?_))
  -- Unfold the mapped and cast path along `squareBottomRight`.
  change orbitSquare ρ γ τ (squareBottomRight t) = (γ.trans (orbitPathOf ρ y τ)) t
  simp only [squareBottomRight, Path.trans_apply]
  split_ifs
  -- Bottom edge `(·, 0)`.
  · change op (ρ (τ 0)) • γ _ = γ _
    simp
  -- Right edge `(1, ·)`.
  · change op (ρ (τ _)) • γ 1 = op (ρ (τ _)) • y
    simp

/-- Along `squareLeftDiag`, `orbitSquare ρ γ (τ₀ ⋆ β)` is the orbit path of `τ₀` at the start of
`γ`, followed by the diagonal path `t ↦ γ(t) · ρ(β(t))`. -/
private lemma mk_orbitSquare_leftDiag (ρ : Gtilde →ₜ* G) {x y : TotalSpace G P}
    (γ : Path x y) {g₀ g : Gtilde} (τ₀ : Path (1 : Gtilde) g₀) (β : Path g₀ g)
    (h0 : x = orbitSquare ρ γ (τ₀.trans β) (0, 0))
    (h1 : op (ρ g) • y = orbitSquare ρ γ (τ₀.trans β) (1, 1)) :
    Path.Homotopic.Quotient.mk
        ((squareLeftDiag.map (orbitSquare ρ γ (τ₀.trans β)).continuous).cast h0 h1) =
      (Path.Homotopic.Quotient.mk (orbitPathOf ρ x τ₀)).trans
        (Path.Homotopic.Quotient.mk (orbitDiagPath ρ γ β)) := by
  refine congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun t ↦ ?_))
  -- Unfold the mapped and cast path along `squareLeftDiag`.
  change orbitSquare ρ γ (τ₀.trans β) (squareLeftDiag t) =
    ((orbitPathOf ρ x τ₀).trans (orbitDiagPath ρ γ β)) t
  simp only [squareLeftDiag, Path.trans_apply]
  split_ifs with ht
  -- Left edge: `(τ₀ ⋆ β)(t) = τ₀(2t)` for `t ≤ 1/2`.
  · change op (ρ ((τ₀.trans β) ⟨(2 * (t : ℝ)) / 2, _⟩)) • γ 0 = op (ρ (τ₀ ⟨2 * (t : ℝ), _⟩)) • x
    rw [γ.source, show (τ₀.trans β) ⟨(2 * (t : ℝ)) / 2, _⟩ = τ₀ ⟨2 * (t : ℝ), _⟩ from by
      rw [Path.trans_apply, dite_eq_left (show ((2 * (t : ℝ)) / 2 : ℝ) ≤ 1 / 2 by linarith)]
      congr 1; ext; ring]
  -- Diagonal segment: `(τ₀ ⋆ β)(1/2 + s/2) = β(s)`.
  · change op (ρ ((τ₀.trans β) ⟨1 / 2 + (2 * (t : ℝ) - 1) / 2, _⟩)) • γ ⟨2 * (t : ℝ) - 1, _⟩ =
      op (ρ (β ⟨2 * (t : ℝ) - 1, _⟩)) • γ ⟨2 * (t : ℝ) - 1, _⟩
    rw [show (τ₀.trans β) ⟨1 / 2 + (2 * (t : ℝ) - 1) / 2, _⟩ = β ⟨2 * (t : ℝ) - 1, _⟩ from by
      rw [Path.trans_apply, dite_eq_right
        (show ¬ (1 / 2 + (2 * (t : ℝ) - 1) / 2 : ℝ) ≤ 1 / 2 by push Not; linarith)]
      congr 1; ext; ring]

variable [SimplyConnectedSpace Gtilde]

/-- The homotopy class of the path in `P` from `p` to `p · ρ(g̃)` given by `p · ρ ∘ τ`, for any
path `τ` in `G̃` from `1` to `g̃`. -/
private def orbitPath (ρ : Gtilde →ₜ* G) (p : TotalSpace G P) (g : Gtilde) :
    Path.Homotopic.Quotient p (op (ρ g) • p) :=
  Path.Homotopic.Quotient.mk (orbitPathOf ρ p (PathConnectedSpace.somePath 1 g))

/-- `orbitPath` may be computed with any path `τ` from `1` to `g̃`. -/
private lemma orbitPath_eq_of_path (ρ : Gtilde →ₜ* G) (p : TotalSpace G P) {g : Gtilde}
    (τ : Path (1 : Gtilde) g) :
    orbitPath ρ p g = Path.Homotopic.Quotient.mk (orbitPathOf ρ p τ) := by
  have hq : Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath (1 : Gtilde) g) =
      Path.Homotopic.Quotient.mk τ :=
    Quotient.sound (SimplyConnectedSpace.paths_homotopic _ _)
  exact congrArg (fun q ↦ (q.map (orbitMap ρ p)).cast (orbitMap_one ρ p).symm rfl) hq

private lemma orbitPath_one (ρ : Gtilde →ₜ* G) (p : TotalSpace G P) :
    orbitPath ρ p 1 = (Path.Homotopic.Quotient.refl p).cast rfl (by simp) := by
  rw [orbitPath_eq_of_path ρ p (Path.refl 1)]
  exact congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun _ ↦ orbitMap_one ρ p))

private lemma orbitPath_mul [IsTopologicalGroup Gtilde] (ρ : Gtilde →ₜ* G) (p : TotalSpace G P)
    (g₁ g₂ : Gtilde) :
    orbitPath ρ p (g₁ * g₂) =
      ((orbitPath ρ p g₁).trans (orbitPath ρ (op (ρ g₁) • p) g₂)).cast rfl
        (by rw [map_mul, op_mul, mul_smul]) := by
  let τ₁ : Path (1 : Gtilde) g₁ := PathConnectedSpace.somePath 1 g₁
  let τ₂ : Path (1 : Gtilde) g₂ := PathConnectedSpace.somePath 1 g₂
  -- The path `τ₁` followed by the left translate `g₁ · τ₂` runs from `1` to `g₁ * g₂`.
  let τ₂' : Path g₁ (g₁ * g₂) :=
    (τ₂.map (continuous_const.mul continuous_id)).cast (mul_one g₁).symm rfl
  rw [orbitPath_eq_of_path ρ p (τ₁.trans τ₂'), orbitPath_eq_of_path ρ p τ₁,
    orbitPath_eq_of_path ρ (op (ρ g₁) • p) τ₂]
  refine congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun t ↦ ?_))
  -- Unfold mapped and cast path evaluations.
  change op (ρ ((τ₁.trans τ₂') t)) • p =
    ((orbitPathOf ρ p τ₁).trans (orbitPathOf ρ (op (ρ g₁) • p) τ₂)) t
  simp only [Path.trans_apply]
  split_ifs
  · rfl
  -- Unfold `τ₂'` multiplication in `Gtilde`.
  · change op (ρ (g₁ * τ₂ _)) • p = op (ρ (τ₂ _)) • op (ρ g₁) • p
    rw [map_mul, op_mul, mul_smul]

/-- The square `(s, t) ↦ γ(s) · ρ(τ(t))` shows that the orbit path at the start of `γ` followed
by the diagonal path `t ↦ γ(t) · ρ(β(t))` is homotopic to `γ` followed by the orbit path at its
end. -/
private lemma orbitPath_trans_diag_eq (ρ : Gtilde →ₜ* G) {x y : TotalSpace G P}
    {g₀ g : Gtilde} (γ : Path x y) (β : Path g₀ g) :
    (orbitPath ρ x g₀).trans (Path.Homotopic.Quotient.mk (orbitDiagPath ρ γ β)) =
      (Path.Homotopic.Quotient.mk γ).trans (orbitPath ρ y g) := by
  let τ₀ : Path (1 : Gtilde) g₀ := PathConnectedSpace.somePath 1 g₀
  have h0 : x = orbitSquare ρ γ (τ₀.trans β) (0, 0) := by simp [orbitSquare]
  have h1 : op (ρ g) • y = orbitSquare ρ γ (τ₀.trans β) (1, 1) := by simp [orbitSquare]
  have hsq : Path.Homotopic.Quotient.mk squareLeftDiag =
      Path.Homotopic.Quotient.mk squareBottomRight :=
    Quotient.sound (path_homotopic_unitSquare squareLeftDiag squareBottomRight)
  rw [orbitPath_eq_of_path ρ x τ₀, orbitPath_eq_of_path ρ y (τ₀.trans β),
    ← mk_orbitSquare_leftDiag ρ γ τ₀ β h0 h1, ← mk_orbitSquare_bottomRight ρ γ (τ₀.trans β) h0 h1]
  exact congrArg (fun z ↦ (z.map (orbitSquare ρ γ (τ₀.trans β))).cast h0 h1) hsq

/-- For `g̃ ∈ ker ρ`, the orbit path of `g̃` is a loop, and following a path `γ` by the loop at its
end is homotopic to following the loop at its start by `γ`. -/
private lemma trans_orbitPath_of_ker (ρ : Gtilde →ₜ* G) {p₀ p : TotalSpace G P}
    (γ : Path p₀ p) {g : Gtilde} (hg : ρ g = 1) :
    ((Path.Homotopic.Quotient.mk γ).trans (orbitPath ρ p g)).cast rfl (by simp [hg]) =
      ((orbitPath ρ p₀ g).cast rfl (by simp [hg])).trans (Path.Homotopic.Quotient.mk γ) := by
  let τ : Path (1 : Gtilde) g := PathConnectedSpace.somePath 1 g
  have h1p₀ : p₀ = op (ρ g) • p₀ := by simp [hg]
  have h1p : p = op (ρ g) • p := by simp [hg]
  rw [← orbitPath_trans_diag_eq ρ γ (Path.refl g), orbitPath_eq_of_path ρ p₀ τ]
  refine congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun t ↦ ?_))
  -- Unfold both concatenations; the casts do not change the underlying functions.
  change ((orbitPathOf ρ p₀ τ).trans (orbitDiagPath ρ γ (Path.refl g))) t =
    (((orbitPathOf ρ p₀ τ).cast rfl h1p₀).trans γ) t
  simp only [Path.trans_apply]
  split_ifs
  · rfl
  -- The diagonal path is `γ` translated by `ρ(g̃) = 1`.
  · change op (ρ g) • γ _ = γ _
    simp [hg]

end OrbitPaths

/-! ### Loops in `G` covered by paths from `1` into `ker ρ` -/

section KernelLoops

variable {G Gtilde : Type*} [Group G] [TopologicalSpace G]
  [Group Gtilde] [TopologicalSpace Gtilde] {ρ : Gtilde →ₜ* G}

/-- The class in `π₁(G, 1)` of the loop `ρ ∘ τ`, for a path `τ` in `G̃` from `1` to a point of
`ker ρ`. -/
private def kerLoop (ρ : Gtilde →ₜ* G) {g : Gtilde} (hg : ρ g = 1) (τ : Path (1 : Gtilde) g) :
    π₁(G, 1) :=
  FundamentalGroup.fromPath
    (Path.Homotopic.Quotient.mk ((τ.map ρ.continuous).cast (map_one ρ).symm hg.symm))

/-- If the loop `ρ ∘ τ` is null-homotopic, then `τ` is a loop: its endpoint is `1`. -/
private lemma eq_one_of_kerLoop_eq_one (hρ : IsCoveringMap ρ) {g : Gtilde} (hg : ρ g = 1)
    (τ : Path (1 : Gtilde) g) (h : kerLoop ρ hg τ = 1) : g = 1 := by
  have h1 : Path.Homotopic.Quotient.mk ((τ.map ρ.continuous).cast (map_one ρ).symm hg.symm) =
      Path.Homotopic.Quotient.refl (1 : G) :=
    congrArg CategoryTheory.End.asHom h
  have hmap : (Path.Homotopic.Quotient.mk τ).map ρ.toContinuousMap =
      (Path.Homotopic.Quotient.refl (1 : G)).cast (map_one ρ) hg := by
    rw [← h1]
    exact congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun _ ↦ rfl))
  -- The monodromy of the constant loop sends `1` both to `g` and to `1`.
  have hmono1 : hρ.monodromy (Path.Homotopic.Quotient.refl (1 : G)) ⟨1, map_one ρ⟩ = ⟨g, hg⟩ :=
    hρ.monodromy_eq_of_map_eq (ex := ⟨1, map_one ρ⟩) (ey := ⟨g, hg⟩)
      (Path.Homotopic.Quotient.mk τ) hmap
  have hmono2 :
      hρ.monodromy (Path.Homotopic.Quotient.refl (1 : G)) ⟨1, map_one ρ⟩ = ⟨1, map_one ρ⟩ :=
    congrFun hρ.monodromy_refl ⟨1, map_one ρ⟩
  exact congrArg Subtype.val (hmono1.symm.trans hmono2)

/-- Every class in `π₁(G, 1)` is `kerLoop ρ hz τ` for the lift `τ` of a representative loop. -/
private lemma exists_kerLoop_eq (hρ : IsCoveringMap ρ) (β : π₁(G, 1)) :
    ∃ (z : Gtilde) (hz : ρ z = 1) (τ : Path (1 : Gtilde) z), kerLoop ρ hz τ = β := by
  obtain ⟨γ, hγ⟩ := Quotient.exists_rep β.asHom
  have hγ0 : γ.toContinuousMap 0 = ρ 1 := by rw [Path.coe_toContinuousMap, γ.source, map_one]
  let τC : C(I, Gtilde) := hρ.liftPath γ.toContinuousMap 1 hγ0
  have hτ_proj : ∀ t, ρ (τC t) = γ t := fun t ↦ congrFun (hρ.liftPath_lifts _ _ hγ0) t
  have hz : ρ (τC 1) = 1 := (hτ_proj 1).trans γ.target
  let τ : Path (1 : Gtilde) (τC 1) := ⟨τC, hρ.liftPath_zero _ _ hγ0, rfl⟩
  have heq : (τ.map ρ.continuous).cast (map_one ρ).symm hz.symm = γ :=
    Path.ext (funext fun t ↦ hτ_proj t)
  refine ⟨τC 1, hz, τ, CategoryTheory.End.ext ?_⟩
  exact (congrArg Path.Homotopic.Quotient.mk heq).trans hγ

end KernelLoops

/-! ### The action of `G̃` on the cover `P̃ / K` (Equation 7.1) -/

section Action

variable {M G Gtilde : Type*} [TopologicalSpace M]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group Gtilde] [TopologicalSpace Gtilde] [SimplyConnectedSpace Gtilde] {ρ : Gtilde →ₜ* G}
  {P : M → Type*} [TopologicalSpace (TotalSpace G P)] [∀ m, TopologicalSpace (P m)]
  [FiberBundle G P] [∀ m, MulAction Gᵐᵒᵖ (P m)] [PrincipalBundle G P]

/-- The right action of `G̃` on the universal cover of `P`: `g̃` sends the class of a path `γ`
from `p₀` to `p` to the class of `γ` followed by the orbit path from `p` to `p · ρ(g̃)`. -/
private def ucAct (ρ : Gtilde →ₜ* G) (p₀ : TotalSpace G P) (g : Gtilde)
    (e : UniversalCover p₀) : UniversalCover p₀ :=
  UniversalCover.mk (op (ρ g) • e.proj) (e.path.trans (orbitPath ρ e.proj g))

private lemma ucAct_one (ρ : Gtilde →ₜ* G) (p₀ : TotalSpace G P) (e : UniversalCover p₀) :
    ucAct ρ p₀ 1 e = e := by
  rcases e with ⟨p, q⟩
  have h1 : op (ρ 1) • p = p := by simp
  refine UniversalCover.ext h1 ?_
  -- Unfold the path component of `ucAct`.
  change q.trans (orbitPath ρ p 1) ≍ q
  rw [orbitPath_one]
  exact (trans_cast_heq q _ h1).trans (heq_of_eq (Path.Homotopic.Quotient.trans_refl q))

private lemma ucAct_mul [IsTopologicalGroup Gtilde] (ρ : Gtilde →ₜ* G) (p₀ : TotalSpace G P)
    (g₁ g₂ : Gtilde) (e : UniversalCover p₀) :
    ucAct ρ p₀ (g₁ * g₂) e = ucAct ρ p₀ g₂ (ucAct ρ p₀ g₁ e) := by
  rcases e with ⟨p, q⟩
  have hmul : op (ρ (g₁ * g₂)) • p = op (ρ g₂) • op (ρ g₁) • p := by
    rw [map_mul, op_mul, mul_smul]
  refine UniversalCover.ext hmul ?_
  -- Unfold the path components of `ucAct`.
  change q.trans (orbitPath ρ p (g₁ * g₂)) ≍
    (q.trans (orbitPath ρ p g₁)).trans (orbitPath ρ (op (ρ g₁) • p) g₂)
  rw [orbitPath_mul]
  exact (trans_cast_heq q _ hmul).trans
    (heq_of_eq (Path.Homotopic.Quotient.trans_assoc q _ _).symm)

/-- The action of `G̃` on the universal cover commutes with the deck action of `π₁(P, p₀)`. -/
private lemma ucAct_smul (ρ : Gtilde →ₜ* G) (p₀ : TotalSpace G P)
    (α : π₁(TotalSpace G P, p₀)) (g : Gtilde) (e : UniversalCover p₀) :
    ucAct ρ p₀ g (α • e) = α • ucAct ρ p₀ g e := by
  rcases e with ⟨p, q⟩
  simp [ucAct, UniversalCover.smul_mk, Path.Homotopic.Quotient.trans_assoc]

/-- An element `g̃ ∈ ker ρ` acts on the universal cover of `P` as the deck transformation
`i_*([ρ ∘ τ])⁻¹`, for any path `τ` in `G̃` from `1` to `g̃`. -/
private lemma ucAct_of_ker (ρ : Gtilde →ₜ* G) (p₀ : TotalSpace G P)
    {g : Gtilde} (hg : ρ g = 1) (τ : Path (1 : Gtilde) g) (e : UniversalCover p₀) :
    ucAct ρ p₀ g e = (fibreInclusionStar p₀ (kerLoop ρ hg τ))⁻¹ • e := by
  rcases e with ⟨p, q⟩
  induction q using Path.Homotopic.Quotient.ind
  rename_i γ
  have hp : op (ρ g) • p = p := by simp [hg]
  have h1p₀ : p₀ = op (ρ g) • p₀ := by simp [hg]
  have hloop : (fibreInclusionStar p₀ (kerLoop ρ hg τ)).toPath =
      (Path.Homotopic.Quotient.mk (orbitPathOf ρ p₀ τ)).cast rfl h1p₀ := by
    rw [FundamentalGroup.mapOfEq_apply]
    exact congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun _ ↦ rfl))
  rw [UniversalCover.inv_smul_mk]
  refine UniversalCover.ext hp ?_
  -- Unfold the path component of `ucAct`.
  change (Path.Homotopic.Quotient.mk γ).trans (orbitPath ρ p g) ≍ _
  rw [hloop, ← orbitPath_eq_of_path ρ p₀ τ, ← trans_orbitPath_of_ker ρ γ hg]
  exact (Path.Homotopic.Quotient.cast_heq rfl hp.symm).symm

/-- Two points of the universal cover of `P` over the same point of `M` can be moved, by the
action of `G̃`, over the same point of `P`. -/
private lemma exists_ucAct_proj_eq (hρ : Function.Surjective ρ) (p₀ : TotalSpace G P)
    (e₁ e₂ : UniversalCover p₀) (hm : e₁.proj.proj = e₂.proj.proj) :
    ∃ g : Gtilde, (ucAct ρ p₀ g e₁).proj = e₂.proj := by
  obtain ⟨g, hg⟩ := hρ (division G e₁.proj.snd (cast (congrArg P hm.symm) e₂.proj.snd))
  have hmk : TotalSpace.mk' G e₁.proj.proj (cast (congrArg P hm.symm) e₂.proj.snd) = e₂.proj :=
    TotalSpace.ext hm (cast_heq _ _)
  refine ⟨g, ?_⟩
  -- Unfold the endpoint of `ucAct`.
  change op (ρ g) • e₁.proj = e₂.proj
  rw [hg]
  refine Eq.trans ?_ hmk
  exact TotalSpace.ext rfl (heq_of_eq (smul_division e₁.proj.snd _))

/-- **Equation (7.1)**: the right action of `G̃` on the covering space `Q = P̃ / K` of `P`, for a
subgroup `K ≤ π₁(P, p₀)`. The element `g̃` sends the class of a path `γ` from `p₀` to `p` to the
class of `γ` followed by `p · ρ ∘ τ`, where `τ` is any path in `G̃` from `1` to `g̃`. -/
def coverAct (ρ : Gtilde →ₜ* G) (p₀ : TotalSpace G P) (K : Subgroup π₁(TotalSpace G P, p₀))
    (g : Gtilde) : SubgroupQuotient p₀ K → SubgroupQuotient p₀ K :=
  Quotient.map' (ucAct ρ p₀ g) fun e₁ e₂ h ↦ by
    rcases h with ⟨k, rfl⟩
    exact ⟨k, (ucAct_smul ρ p₀ k.val g e₂).symm⟩

/-- The identity of `G̃` acts trivially on `P̃ / K`. -/
theorem coverAct_one (ρ : Gtilde →ₜ* G) (p₀ : TotalSpace G P)
    (K : Subgroup π₁(TotalSpace G P, p₀)) (q : SubgroupQuotient p₀ K) :
    coverAct ρ p₀ K 1 q = q := by
  refine Quotient.inductionOn' q fun e ↦ ?_
  -- Unfold `coverAct` on a quotient representative.
  change Quotient.mk'' (ucAct ρ p₀ 1 e) = Quotient.mk'' e
  rw [ucAct_one]

/-- `coverAct` is a right action: `g̃₁ * g̃₂` acts as `g̃₁` followed by `g̃₂`. -/
theorem coverAct_mul [IsTopologicalGroup Gtilde] (ρ : Gtilde →ₜ* G) (p₀ : TotalSpace G P)
    (K : Subgroup π₁(TotalSpace G P, p₀)) (g₁ g₂ : Gtilde) (q : SubgroupQuotient p₀ K) :
    coverAct ρ p₀ K (g₁ * g₂) q = coverAct ρ p₀ K g₂ (coverAct ρ p₀ K g₁ q) := by
  refine Quotient.inductionOn' q fun e ↦ ?_
  -- Unfold `coverAct` on a quotient representative.
  change Quotient.mk'' (ucAct ρ p₀ (g₁ * g₂) e) = Quotient.mk'' (ucAct ρ p₀ g₂ (ucAct ρ p₀ g₁ e))
  rw [ucAct_mul]

/-- The covering projection `u : P̃ / K → P` intertwines the action of `G̃` with the action of
`G` on `P` through `ρ`: `u(q · g̃) = u(q) · ρ(g̃)`. -/
theorem subgroupQuotientProj_coverAct (ρ : Gtilde →ₜ* G) (p₀ : TotalSpace G P)
    (K : Subgroup π₁(TotalSpace G P, p₀)) (g : Gtilde) (q : SubgroupQuotient p₀ K) :
    subgroupQuotientProj p₀ K (coverAct ρ p₀ K g q) =
      op (ρ g) • subgroupQuotientProj p₀ K q := by
  refine Quotient.inductionOn' q fun e ↦ ?_
  -- Unfold `coverAct` on a quotient representative.
  change subgroupQuotientProj p₀ K (Quotient.mk'' (ucAct ρ p₀ g e)) =
    op (ρ g) • subgroupQuotientProj p₀ K (Quotient.mk'' e)
  rw [subgroupQuotientProj_mk, subgroupQuotientProj_mk]
  rfl

/-- **Proposition 7.9**, freeness: if `i_*` is injective and `K ∩ i_*(π₁(G)) = 1`, then the
action of `G̃` on `P̃ / K` is free. -/
theorem coverAct_free (hρ : IsCoveringMap ρ) (p₀ : TotalSpace G P)
    (hi_inj : Function.Injective (fibreInclusionStar p₀))
    {K : Subgroup π₁(TotalSpace G P, p₀)} (hdisj : Disjoint K (fibreInclusionStar p₀).range)
    (q : SubgroupQuotient p₀ K) {g : Gtilde} (h : coverAct ρ p₀ K g q = q) : g = 1 := by
  refine Quotient.inductionOn' q (fun e h ↦ ?_) h
  -- The element `g` fixes a point of `P`, so it lies in `ker ρ`.
  have hproj : op (ρ g) • e.proj = e.proj := by
    simpa [subgroupQuotientProj_coverAct] using congrArg (subgroupQuotientProj p₀ K) h
  have hg : ρ g = 1 := (PrincipalBundle.smul_eq_self_iff (G := G)).mp
    (eq_of_heq ((TotalSpace.mk.injEq _ _ _ _).mp hproj).right)
  let τ : Path (1 : Gtilde) g := PathConnectedSpace.somePath 1 g
  -- So `g` acts as the deck transformation `i_*(α)⁻¹`, which must then lie in `K`.
  obtain ⟨k, hk⟩ : MulAction.orbitRel K (UniversalCover p₀) (ucAct ρ p₀ g e) e :=
    Quotient.exact' h
  rw [ucAct_of_ker ρ p₀ hg τ] at hk
  have hkeq : k.val = (fibreInclusionStar p₀ (kerLoop ρ hg τ))⁻¹ :=
    IsCancelSMul.right_cancel' k.val _ e hk
  have hmemK : fibreInclusionStar p₀ (kerLoop ρ hg τ) ∈ K := by
    have : (fibreInclusionStar p₀ (kerLoop ρ hg τ))⁻¹ ∈ K := hkeq ▸ k.property
    simpa using K.inv_mem this
  have hi1 : fibreInclusionStar p₀ (kerLoop ρ hg τ) = 1 :=
    Subgroup.disjoint_def.mp hdisj hmemK ⟨_, rfl⟩
  exact eq_one_of_kerLoop_eq_one hρ hg τ (hi_inj (hi1.trans (map_one _).symm))

/-- **Proposition 7.9**, transitivity: if `K · i_*(π₁(G)) = π₁(P)`, then `G̃` acts transitively
on each fibre of `π_P ∘ u : P̃ / K → M`. -/
theorem coverAct_transitive [IsTopologicalGroup Gtilde] [PathConnectedSpace G]
    (hρ : IsCoveringMap ρ) (p₀ : TotalSpace G P) {K : Subgroup π₁(TotalSpace G P, p₀)}
    (hsup : K ⊔ (fibreInclusionStar p₀).range = ⊤) (q₁ q₂ : SubgroupQuotient p₀ K)
    (hm : (subgroupQuotientProj p₀ K q₁).proj = (subgroupQuotientProj p₀ K q₂).proj) :
    ∃ g : Gtilde, coverAct ρ p₀ K g q₁ = q₂ := by
  refine Quotient.inductionOn₂' q₁ q₂ (fun e₁ e₂ hm ↦ ?_) hm
  rw [subgroupQuotientProj_mk, subgroupQuotientProj_mk] at hm
  -- Move `e₁` over the endpoint of `e₂`; the two then differ by a deck transformation `α`.
  obtain ⟨g₁, hproj_eq⟩ := exists_ucAct_proj_eq (isCoveringMap_surjective hρ) p₀ e₁ e₂ hm
  obtain ⟨α, hα⟩ : ∃ α : π₁(TotalSpace G P, p₀), α • ucAct ρ p₀ g₁ e₁ = e₂ :=
    (UniversalCover.proj_eq_iff_mem_orbit (p₁ := e₂) (p₂ := ucAct ρ p₀ g₁ e₁)).mp hproj_eq.symm
  -- Write `α = k * i_*(β)` with `k ∈ K`, using that `i_*(π₁(G))` is central (Lemma 7.6).
  have : (fibreInclusionStar p₀).range.Normal :=
    Subgroup.normal_of_le_center (fibreInclusionStar_range_le_center p₀)
  have hmem : α ∈ K ⊔ (fibreInclusionStar p₀).range := hsup.symm ▸ Subgroup.mem_top α
  obtain ⟨k, hk, _, ⟨β, rfl⟩, hα_eq⟩ := Subgroup.mem_sup_of_normal_right.mp hmem
  -- Some `z ∈ ker ρ` acts as the deck transformation `i_*(β)`.
  obtain ⟨z, hz, τ, hτ⟩ := exists_kerLoop_eq hρ β⁻¹
  refine ⟨g₁ * z, ?_⟩
  -- Unfold `coverAct` on a quotient representative.
  change Quotient.mk'' (ucAct ρ p₀ (g₁ * z) e₁) = Quotient.mk'' e₂
  rw [ucAct_mul, ucAct_of_ker ρ p₀ hz τ, hτ, map_inv, inv_inv]
  refine Quotient.sound' ⟨⟨k⁻¹, K.inv_mem hk⟩, ?_⟩
  -- Unfold the subgroup action of `⟨k⁻¹, _⟩`.
  change k⁻¹ • e₂ = _
  rw [← hα, ← hα_eq, smul_smul, inv_mul_cancel_left]

end Action

/-! ### Continuity of the action

Near a point `q₀ · g̃₀`, the action is computed by a local section of the covering projection
`u : P̃ / K → P` applied to `u(q) · ρ(g̃)`, because both sides are endpoints of lifts of the same
path in `P`. -/

section Continuity

variable {M G Gtilde : Type*} [TopologicalSpace M]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group Gtilde] [TopologicalSpace Gtilde] [SimplyConnectedSpace Gtilde] {ρ : Gtilde →ₜ* G}
  {P : M → Type*} [TopologicalSpace (TotalSpace G P)] [∀ m, TopologicalSpace (P m)]
  [FiberBundle G P] [∀ m, MulAction Gᵐᵒᵖ (P m)] [PrincipalBundle G P]
  [LocallyPathConnectedSpace (TotalSpace G P)] [SemilocallySimplyConnectedSpace (TotalSpace G P)]

/-- Let `s` be a continuous local section of `u : P̃ / K → P` over `W` through `q₀ · g̃₀`. If
paths `Γ` from `q₀` to `q` and `β` from `g̃₀` to `g̃` satisfy `u(Γ(t)) · ρ(β(t)) ∈ W` for all `t`,
then `q · g̃ = s(u(q) · ρ(g̃))`. -/
private lemma coverAct_eq_section_of_paths (ρ : Gtilde →ₜ* G) (p₀ : TotalSpace G P)
    (K : Subgroup π₁(TotalSpace G P, p₀)) {W : Set (TotalSpace G P)}
    {s : W → SubgroupQuotient p₀ K} (hs_cont : Continuous s)
    (hs_proj : ∀ w : W, subgroupQuotientProj p₀ K (s w) = w)
    {q₀ q : SubgroupQuotient p₀ K} {g₀ g : Gtilde}
    (hW_mem : subgroupQuotientProj p₀ K (coverAct ρ p₀ K g₀ q₀) ∈ W)
    (hs₀ : s ⟨subgroupQuotientProj p₀ K (coverAct ρ p₀ K g₀ q₀), hW_mem⟩ = coverAct ρ p₀ K g₀ q₀)
    (Γ : Path q₀ q) (β : Path g₀ g)
    (hW : ∀ t, op (ρ (β t)) • subgroupQuotientProj p₀ K (Γ t) ∈ W)
    (hmemW : op (ρ g) • subgroupQuotientProj p₀ K q ∈ W) :
    coverAct ρ p₀ K g q = s ⟨op (ρ g) • subgroupQuotientProj p₀ K q, hmemW⟩ := by
  obtain ⟨e₀, rfl⟩ := Quotient.mk''_surjective q₀
  -- The path `γ = u ∘ Γ` in `P` lifts to `Γ`, which identifies `q`.
  let γ : Path e₀.proj (subgroupQuotientProj p₀ K q) :=
    (Γ.map (isCoveringMap_subgroupQuotientProj p₀ K).continuous).cast
      (subgroupQuotientProj_mk p₀ K e₀).symm rfl
  have hq : q = Quotient.mk'' (UniversalCover.mk (subgroupQuotientProj p₀ K q)
      (e₀.path.trans (Path.Homotopic.Quotient.mk γ))) :=
    subgroupQuotient_liftPath_one p₀ K γ Γ (fun _ ↦ rfl)
  -- The path `δ(t) = γ(t) · ρ(β(t))` in `P` lifts to `s ∘ δ`, which identifies the right side.
  let δ : Path (op (ρ g₀) • e₀.proj) (op (ρ g) • subgroupQuotientProj p₀ K q) :=
    orbitDiagPath ρ γ β
  have hsrc : op (ρ g₀) • e₀.proj =
      subgroupQuotientProj p₀ K (coverAct ρ p₀ K g₀ (Quotient.mk'' e₀)) := by
    rw [subgroupQuotientProj_coverAct, subgroupQuotientProj_mk]
  let Δ : Path (Quotient.mk'' (ucAct ρ p₀ g₀ e₀) : SubgroupQuotient p₀ K)
      (s ⟨op (ρ g) • subgroupQuotientProj p₀ K q, hmemW⟩) :=
    { toFun := fun t ↦ s ⟨δ t, hW t⟩
      continuous_toFun := hs_cont.comp (Continuous.subtype_mk δ.continuous hW)
      source' := (congrArg s (Subtype.ext (δ.source.trans hsrc))).trans hs₀
      target' := congrArg s (Subtype.ext δ.target) }
  have hs : s ⟨op (ρ g) • subgroupQuotientProj p₀ K q, hmemW⟩ =
      Quotient.mk'' (UniversalCover.mk (op (ρ g) • subgroupQuotientProj p₀ K q)
        ((e₀.path.trans (orbitPath ρ e₀.proj g₀)).trans (Path.Homotopic.Quotient.mk δ))) :=
    subgroupQuotient_liftPath_one p₀ K δ Δ (fun _ ↦ hs_proj _)
  rw [hs]
  nth_rw 1 [hq]
  -- Unfold `coverAct` on the quotient representative.
  change Quotient.mk'' (ucAct ρ p₀ g (UniversalCover.mk (subgroupQuotientProj p₀ K q)
      (e₀.path.trans (Path.Homotopic.Quotient.mk γ)))) = _
  dsimp only [ucAct]
  rw [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_assoc,
    orbitPath_trans_diag_eq ρ γ β]

/-- Let `s` be a continuous local section of `u : P̃ / K → P` over an open set `W`, through
`q₀ · g̃₀`. Then `q · g̃ = s(u(q) · ρ(g̃))` for all `(q, g̃)` in a neighbourhood of `(q₀, g̃₀)`. -/
private lemma exists_nhds_coverAct_eq_section [LocallyPathConnectedSpace Gtilde]
    (ρ : Gtilde →ₜ* G) (p₀ : TotalSpace G P) (K : Subgroup π₁(TotalSpace G P, p₀))
    {W : Set (TotalSpace G P)} (hW_open : IsOpen W)
    {s : W → SubgroupQuotient p₀ K} (hs_cont : Continuous s)
    (hs_proj : ∀ w : W, subgroupQuotientProj p₀ K (s w) = w)
    (q₀ : SubgroupQuotient p₀ K) (g₀ : Gtilde)
    (hW_mem : subgroupQuotientProj p₀ K (coverAct ρ p₀ K g₀ q₀) ∈ W)
    (hs₀ : s ⟨subgroupQuotientProj p₀ K (coverAct ρ p₀ K g₀ q₀), hW_mem⟩ =
      coverAct ρ p₀ K g₀ q₀) :
    ∃ N ∈ 𝓝 (q₀, g₀), ∃ hN : ∀ x ∈ N, op (ρ x.snd) • subgroupQuotientProj p₀ K x.fst ∈ W,
      ∀ (x : SubgroupQuotient p₀ K × Gtilde) (hx : x ∈ N),
        coverAct ρ p₀ K x.snd x.fst = s ⟨_, hN x hx⟩ := by
  have hu : IsCoveringMap (subgroupQuotientProj p₀ K) := isCoveringMap_subgroupQuotientProj p₀ K
  -- A product neighbourhood `U₁ ×ˢ U₂` of `(u(q₀), g̃₀)` that the action of `P` maps into `W`.
  have hact : Continuous fun x : TotalSpace G P × Gtilde ↦ op (ρ x.snd) • x.fst :=
    Continuous.totalSpaceMk_smul (f := fun x : TotalSpace G P × Gtilde ↦ x.fst.proj)
      continuous_fst (ρ.continuous.comp continuous_snd)
  have hpre : (fun x : TotalSpace G P × Gtilde ↦ op (ρ x.snd) • x.fst) ⁻¹' W ∈
      𝓝 (subgroupQuotientProj p₀ K q₀, g₀) :=
    hact.continuousAt.preimage_mem_nhds
      (hW_open.mem_nhds (subgroupQuotientProj_coverAct ρ p₀ K g₀ q₀ ▸ hW_mem))
  rw [nhds_prod_eq, Filter.mem_prod_iff] at hpre
  obtain ⟨U₁, hU₁, U₂, hU₂, hU⟩ := hpre
  -- A local section `s₁` through `q₀`, and path connected neighbourhoods `VP` and `VG`.
  obtain ⟨W₁, s₁, hW₁_mem, hW₁_open, hs₁_cont, hs₁_proj, hs₁₀, hs₁_range⟩ :=
    exists_localSection_of_isLocalHomeomorph hu.isLocalHomeomorph q₀
  obtain ⟨VP, ⟨hVP_open, hVP_mem, hVP_pc⟩, hVP_sub⟩ :=
    (isOpen_isPathConnected_basis (subgroupQuotientProj p₀ K q₀)).mem_iff.mp
      (Filter.inter_mem hU₁ (hW₁_open.mem_nhds hW₁_mem))
  obtain ⟨VG, ⟨hVG_open, hVG_mem, hVG_pc⟩, hVG_sub⟩ :=
    (isOpen_isPathConnected_basis g₀).mem_iff.mp hU₂
  have hN : ∀ x ∈ (Set.range s₁ ∩ subgroupQuotientProj p₀ K ⁻¹' VP) ×ˢ VG,
      op (ρ x.snd) • subgroupQuotientProj p₀ K x.fst ∈ W := fun x hx ↦
    hU (Set.mk_mem_prod (hVP_sub hx.left.right).left (hVG_sub hx.right))
  refine ⟨(Set.range s₁ ∩ subgroupQuotientProj p₀ K ⁻¹' VP) ×ˢ VG, ?_, hN, ?_⟩
  · exact prod_mem_nhds ((hs₁_range.inter (hVP_open.preimage hu.continuous)).mem_nhds
      ⟨⟨⟨_, hW₁_mem⟩, hs₁₀⟩, hVP_mem⟩) (hVG_open.mem_nhds hVG_mem)
  -- Join `(q₀, g̃₀)` to `(q, g̃)` inside the neighbourhood, lifting the path in `VP` by `s₁`.
  rintro ⟨q, g⟩ ⟨⟨⟨w, hw⟩, hqVP⟩, hg⟩
  obtain rfl : s₁ w = q := hw
  obtain ⟨γ, hγ⟩ := hVP_pc.joinedIn _ hVP_mem _ hqVP
  obtain ⟨β, hβ⟩ := hVG_pc.joinedIn g₀ hVG_mem g hg
  let Γ : Path q₀ (s₁ w) :=
    { toFun := fun t ↦ s₁ ⟨γ t, (hVP_sub (hγ t)).right⟩
      continuous_toFun := hs₁_cont.comp (Continuous.subtype_mk γ.continuous _)
      source' := (congrArg s₁ (Subtype.ext γ.source)).trans hs₁₀
      target' := congrArg s₁ (Subtype.ext (γ.target.trans (hs₁_proj w))) }
  have hΓ : ∀ t, subgroupQuotientProj p₀ K (Γ t) = γ t := fun t ↦ hs₁_proj _
  refine coverAct_eq_section_of_paths ρ p₀ K hs_cont hs_proj hW_mem hs₀ Γ β (fun t ↦ ?_) _
  rw [hΓ t]
  exact hU (Set.mk_mem_prod (hVP_sub (hγ t)).left (hVG_sub (hβ t)))

/-- **Proposition 7.9**, continuity: the action `(q, g̃) ↦ q · g̃` of `G̃` on `P̃ / K` is jointly
continuous. -/
theorem continuous_coverAct [LocallyPathConnectedSpace Gtilde] (ρ : Gtilde →ₜ* G)
    (p₀ : TotalSpace G P) (K : Subgroup π₁(TotalSpace G P, p₀)) :
    Continuous fun x : SubgroupQuotient p₀ K × Gtilde ↦ coverAct ρ p₀ K x.snd x.fst := by
  have hu : IsCoveringMap (subgroupQuotientProj p₀ K) := isCoveringMap_subgroupQuotientProj p₀ K
  rw [continuous_iff_continuousAt]
  rintro ⟨q₀, g₀⟩
  -- Near `(q₀, g̃₀)` the action is a local section of `u` applied to `u(q) · ρ(g̃)`.
  obtain ⟨W, s, hW_mem, hW_open, hs_cont, hs_proj, hs₀, -⟩ :=
    exists_localSection_of_isLocalHomeomorph hu.isLocalHomeomorph (coverAct ρ p₀ K g₀ q₀)
  obtain ⟨N, hN_nhds, hN, hN_eq⟩ :=
    exists_nhds_coverAct_eq_section ρ p₀ K hW_open hs_cont hs_proj q₀ g₀ hW_mem hs₀
  have hact : Continuous fun x : SubgroupQuotient p₀ K × Gtilde ↦
      op (ρ x.snd) • subgroupQuotientProj p₀ K x.fst :=
    Continuous.totalSpaceMk_smul
      (f := fun x : SubgroupQuotient p₀ K × Gtilde ↦ (subgroupQuotientProj p₀ K x.fst).proj)
      (hu.continuous.comp continuous_fst) (ρ.continuous.comp continuous_snd)
  have hres : Continuous (N.domRestrict fun x : SubgroupQuotient p₀ K × Gtilde ↦
      coverAct ρ p₀ K x.snd x.fst) :=
    (hs_cont.comp ((hact.comp continuous_subtype_val).subtype_mk
      fun x ↦ hN x x.property)).congr fun x ↦ (hN_eq x x.property).symm
  exact (continuousOn_iff_continuous_domRestrict.mpr hres).continuousAt hN_nhds

end Continuity

end Papers.arxiv_math_ph_0106007
