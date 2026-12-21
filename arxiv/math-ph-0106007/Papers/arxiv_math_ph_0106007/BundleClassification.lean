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

public import PaperLib.Topology.FiberBundle.PrincipalEquiv.Basic
public import Papers.arxiv_math_ph_0106007.SpinorClassification

import Mathlib.Topology.Homotopy.Lifting
import TauCeti.Topology.Covering.Homeomorph

/-!
# Classifying spinor structures as bundles (Section 10)

Section 7 of `arXiv:math-ph/0106007v2` classifies spinor structures `u : Q → P` up to
equivalence of spinor structures. Section 10 asks a coarser question: when are the spinor
bundles `Q` of two spinor structures equivalent as principal `G̃`-bundles, forgetting the maps
to `P`? This module covers the start of Section 10 and Subsection 10.1. Subsection 10.2
(Proposition 10.4) is in `SpinorConnections`.

## Main definitions

* `PrincipalBundleEquiv`: equivalence of principal bundles over `M` (the Definition at the
  start of Section 10). It is an abbreviation for `TauCeti.PrincipalBundle.Equiv`.
* `IsTrivialPrincipalBundle`: equivalence to the product bundle `M × G`.
* `IsRealisable`: a homomorphism `π₁(M, m₀) → π₁(G, 1)` is realisable if it is induced by a
  continuous map `M → G` (the Definition in Subsection 10.1).
* `twistedTrivialSpinorStructure`: the spinor structure `u_ζ(m, g̃) = (m, ζ(m) ρ(g̃))` on the
  trivial bundle, from Proposition 10.3.
* `SpinorBundleTrivialityConjecture`: the Conjecture of Subsection 10.1, stated as a `Prop`.
* `twistSpinorStructureByCenter`: the twist of a spinor structure by a map into the centre of
  `G`, from the remark following the Conjecture.

## Main results

* `isTrivialPrincipalBundle_iff_globalSection`: a principal bundle is trivial if and only if
  it has a continuous global section.
* `geroch_trivial_of_spinorStructure`, `geroch_lorentz_iff_parallelisable`: the Corollary in
  Subsection 10.1 (Geroch). If every principal `G̃`-bundle over `M` is trivial, then `P` admits
  a spinor structure if and only if `P` is trivial. The thesis obtains the hypothesis for
  `G̃ = SL(2, ℂ)` over a noncompact 4-manifold from Propositions 10.1 and 10.2 and cited
  results of algebraic topology; these are not formalized, so the hypothesis is explicit.
* `isRealisable_one`, `isRealisable_mul`, `isRealisable_inv`: realisable homomorphisms are
  closed under pointwise products and inverses.
* `trivialBundle_spinorStructure_trivial_iff_realisable`: Proposition 10.3. For the trivial
  bundle `M × G`, the spinor bundle of the spinor structure corresponding to `φ` is trivial if
  and only if `φ` is realisable, and a realisation `ζ` identifies the spinor structure with
  `u_ζ`. The freedom in the choice of `ζ` is `realisable_diff_lifts_iff`.
* `realisable_center_bundleEquiv`: the remark following the Conjecture. If `φ` is realised by
  a map into the centre of `G`, the spinor structure corresponding to `φ` relative to `S₀` has
  the same spinor bundle as `S₀`.

## Method

Everything after the Corollary is a computation in `π₁(P)`. A spinor structure `u : Q → P`
with connected `Q` determines the subgroup `u_*(π₁(Q))`, a complement of the central subgroup
`i_*(π₁(G, 1))` (Proposition 7.8), and two such spinor structures are equivalent if and only
if they determine the same subgroup (Proposition 7.12). Since a complement contained in
another complement is equal to it, one inclusion of subgroups suffices
(`equiv_of_range_uStar_le`). The induced maps of the two twisted spinor structures are
computed by `twisted_uStar_constSection` and `twistSpinorStructureByCenter_uStar`. Both rest
on `quotient_mk_diag_eq_trans`: the diagonal of a square of loops is homotopic to the
composite of two of its edges.
-/

public section

noncomputable section

open Bundle CategoryTheory MulOpposite Set Topology
open TauCeti TauCeti.PrincipalBundle
open scoped ContDiff Manifold unitInterval

namespace Papers.arxiv_math_ph_0106007

/-! ### Section 10: Equivalence of principal bundles -/

section BundleEquivalence

variable {M G : Type*} [TopologicalSpace M] [Group G] [TopologicalSpace G]

/-- **Definition (start of Section 10)**: two principal `G`-bundles `Q → M` and `Q' → M` are
equivalent as bundles if there is a `G`-equivariant homeomorphism `Q ≃ Q'` covering the
identity of `M`. This is `TauCeti.PrincipalBundle.Equiv G Q Q'`. -/
abbrev PrincipalBundleEquiv (G : Type*) [Group G] [TopologicalSpace G] {M : Type*}
    (Q Q' : M → Type*) [TopologicalSpace (TotalSpace G Q)] [TopologicalSpace (TotalSpace G Q')]
    [∀ m, MulAction Gᵐᵒᵖ (Q m)] [∀ m, MulAction Gᵐᵒᵖ (Q' m)] :=
  TauCeti.PrincipalBundle.Equiv G Q Q'

/-- A point of a total space is unchanged when its fibre component is transported along a
proof that it lies over `m`. -/
private lemma totalSpace_mk_cast_snd {B F : Type*} {E : B → Type*} (x : TotalSpace F E) {m : B}
    (h : x.proj = m) : TotalSpace.mk' F m (cast (congrArg E h) x.snd) = x := by
  subst h
  rfl

/-- If `x = (m, q)` then the fibre component of `x`, transported to the fibre over `m`, is `q`. -/
private lemma cast_snd_eq_of_eq {B F : Type*} {E : B → Type*} {x : TotalSpace F E} {m : B}
    {q : E m} (hx : x = TotalSpace.mk' F m q) (h : x.proj = m) :
    cast (congrArg E h) x.snd = q := by
  subst hx
  rfl

/-- Equivalent spinor structures (Definition 7.3) are in particular equivalent as principal
`G̃`-bundles in the sense of the Definition at the start of Section 10: the homeomorphism
`Q₁ ≃ₜ Q₂` of an equivalence restricts to equivariant bijections of the fibres. -/
def SpinorStructure.Equiv.toPrincipalBundleEquiv {Gtilde : Type*} [Group Gtilde]
    [TopologicalSpace Gtilde] {ρ : Gtilde →ₜ* G}
    {P : M → Type*} [TopologicalSpace (TotalSpace G P)] [∀ m, TopologicalSpace (P m)]
    [FiberBundle G P] [∀ m, MulAction Gᵐᵒᵖ (P m)] [PrincipalBundle G P]
    {S₁ S₂ : SpinorStructure ρ P} (e : S₁.Equiv S₂) :
    PrincipalBundleEquiv Gtilde S₁.Q S₂.Q := by
  let _ := S₁.topTotal; let _ := S₁.topFiber; let _ := S₁.mulAction
  let _ := S₂.topTotal; let _ := S₂.topFiber; let _ := S₂.mulAction
  have hproj_symm : ∀ y : TotalSpace Gtilde S₂.Q, (e.toHomeomorph.symm y).proj = y.proj := by
    intro y
    have h := e.proj_eq (e.toHomeomorph.symm y)
    simpa using h.symm
  -- The fibre maps of `e` and of its inverse, as maps of total spaces, are `e` and `e⁻¹`.
  have hfwd : ∀ x : TotalSpace Gtilde S₁.Q,
      TotalSpace.mk' Gtilde x.proj (cast (congrArg S₂.Q (e.proj_eq x)) (e.toHomeomorph x).snd) =
        e.toHomeomorph x :=
    fun x ↦ totalSpace_mk_cast_snd _ (e.proj_eq x)
  have hbwd : ∀ y : TotalSpace Gtilde S₂.Q,
      TotalSpace.mk' Gtilde y.proj
          (cast (congrArg S₁.Q (hproj_symm y)) (e.toHomeomorph.symm y).snd) =
        e.toHomeomorph.symm y :=
    fun y ↦ totalSpace_mk_cast_snd _ (hproj_symm y)
  exact
    { equivAt := fun m ↦
        { toFun := fun q ↦ cast (congrArg S₂.Q (e.proj_eq ⟨m, q⟩)) (e.toHomeomorph ⟨m, q⟩).snd
          invFun := fun q' ↦
            cast (congrArg S₁.Q (hproj_symm ⟨m, q'⟩)) (e.toHomeomorph.symm ⟨m, q'⟩).snd
          left_inv := fun q ↦ cast_snd_eq_of_eq
            ((congrArg e.toHomeomorph.symm (hfwd ⟨m, q⟩)).trans
              (e.toHomeomorph.symm_apply_apply _)) (hproj_symm _)
          right_inv := fun q' ↦ cast_snd_eq_of_eq
            ((congrArg e.toHomeomorph (hbwd ⟨m, q'⟩)).trans
              (e.toHomeomorph.apply_symm_apply _)) (e.proj_eq _) }
      continuous_toFun := e.toHomeomorph.continuous.congr fun x ↦ (hfwd ⟨x.proj, x.snd⟩).symm
      continuous_invFun :=
        e.toHomeomorph.symm.continuous.congr fun y ↦ (hbwd ⟨y.proj, y.snd⟩).symm
      equivAt_op_smul' := fun m q g ↦ cast_snd_eq_of_eq
        ((e.equivariant ⟨m, q⟩ g).trans (congrArg (op g • ·) (hfwd ⟨m, q⟩).symm))
        (e.proj_eq ⟨m, op g • q⟩) }

/-- The underlying total-space homeomorphism of `e.toPrincipalBundleEquiv` equals
`e.toHomeomorph`. -/
theorem SpinorStructure.Equiv.toPrincipalBundleEquiv_toHomeomorph {Gtilde : Type*} [Group Gtilde]
    [TopologicalSpace Gtilde] {ρ : Gtilde →ₜ* G}
    {P : M → Type*} [TopologicalSpace (TotalSpace G P)] [∀ m, TopologicalSpace (P m)]
    [FiberBundle G P] [∀ m, MulAction Gᵐᵒᵖ (P m)] [PrincipalBundle G P]
    {S₁ S₂ : SpinorStructure ρ P} (e : S₁.Equiv S₂) (q : TotalSpace Gtilde S₁.Q) :
    e.toPrincipalBundleEquiv.toHomeomorph q = e.toHomeomorph q := by
  rw [TauCeti.PrincipalBundle.Equiv.toHomeomorph_apply]
  exact TotalSpace.ext (e.proj_eq q).symm (cast_heq _ _)

/-- A principal `G`-bundle `Q → M` is trivial if it is equivalent, in the sense of the
Definition at the start of Section 10, to the product bundle `M × G` (`Bundle.Trivial M G`). -/
def IsTrivialPrincipalBundle (G : Type*) {M : Type*} [TopologicalSpace M]
    [Group G] [TopologicalSpace G]
    (Q : M → Type*) [TopologicalSpace (TotalSpace G Q)] [∀ m, MulAction Gᵐᵒᵖ (Q m)] : Prop :=
  Nonempty (PrincipalBundleEquiv G (Bundle.Trivial M G) Q)

/-- A principal `G`-bundle `Q → M` is trivial if and only if it admits a continuous global
section, that is, a continuous map `s : M → Q` with `π(s(m)) = m`. This is the form of
triviality used for frame bundles in Subsection 10.1 (a global frame field). It restates
`TauCeti.PrincipalBundle.exists_continuous_section_iff_nonempty_equiv_trivial`. -/
theorem isTrivialPrincipalBundle_iff_globalSection [IsTopologicalGroup G]
    (Q : M → Type*) [TopologicalSpace (TotalSpace G Q)] [∀ m, TopologicalSpace (Q m)]
    [FiberBundle G Q] [∀ m, MulAction Gᵐᵒᵖ (Q m)] [PrincipalBundle G Q] :
    IsTrivialPrincipalBundle G Q ↔
      ∃ s : C(M, TotalSpace G Q), ∀ m, (s m).proj = m := by
  have hsec :=
    TauCeti.PrincipalBundle.exists_continuous_section_iff_nonempty_equiv_trivial (G := G) (P := Q)
  have hsymm : IsTrivialPrincipalBundle G Q ↔
      Nonempty (TauCeti.PrincipalBundle.Equiv G Q (Bundle.Trivial M G)) :=
    ⟨fun ⟨e⟩ ↦ ⟨e.symm⟩, fun ⟨e⟩ ↦ ⟨e.symm⟩⟩
  rw [hsymm, ← hsec]
  constructor
  · rintro ⟨sec, hsec⟩
    exact ⟨⟨fun m ↦ ⟨m, sec m⟩, hsec⟩, fun _ ↦ rfl⟩
  · rintro ⟨s, hs⟩
    refine ⟨fun m ↦ cast (congrArg Q (hs m)) (s m).snd, ?_⟩
    have heq : (fun m : M ↦ (⟨m, cast (congrArg Q (hs m)) (s m).snd⟩ : TotalSpace G Q)) = s := by
      funext m
      exact TotalSpace.ext (hs m).symm (cast_heq _ _)
    rw [heq]
    exact s.continuous

end BundleEquivalence

/-! ### Subsection 10.1: Geroch's Corollary -/

section GerochCorollary

universe u

/-- **Corollary (Subsection 10.1, Geroch)**, for a general group. Suppose every principal
`G̃`-bundle over `M` is trivial (hypothesis `hAllTriv`). Then for any homomorphism
`ρ : G̃ → G` and any principal `G`-bundle `P → M`:

1. if `u : Q → P` is a spinor structure, then `Q` is a trivial principal `G̃`-bundle and `P` is
   a trivial principal `G`-bundle (a section of `Q` composed with `u` is a section of `P`);
2. `P` admits a spinor structure if and only if `P` is trivial;
3. `P` admits a spinor structure if and only if `P` has a continuous global section.

The thesis proves `hAllTriv` for `G̃ = SL(2, ℂ)` over a noncompact 4-manifold, using
Propositions 10.1 and 10.2, the quaternionic Hopf bundle `S³ → S⁷ → S⁴` and Poincare duality
for locally finite homology (Steenrod, Husemoller). Those results are not formalized here,
which is why the triviality of all `G̃`-bundles is a hypothesis. -/
theorem geroch_trivial_of_spinorStructure
    {M G Gtilde : Type u} [TopologicalSpace M]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group Gtilde] [TopologicalSpace Gtilde] [IsTopologicalGroup Gtilde]
    {ρ : Gtilde →ₜ* G}
    (hAllTriv : ∀ (Q : M → Type u) [TopologicalSpace (TotalSpace Gtilde Q)]
      [∀ m, TopologicalSpace (Q m)] [FiberBundle Gtilde Q] [∀ m, MulAction Gtildeᵐᵒᵖ (Q m)]
      [PrincipalBundle Gtilde Q], IsTrivialPrincipalBundle Gtilde Q)
    (P : M → Type u) [TopologicalSpace (TotalSpace G P)] [∀ m, TopologicalSpace (P m)]
    [FiberBundle G P] [∀ m, MulAction Gᵐᵒᵖ (P m)] [PrincipalBundle G P] :
    (∀ S : SpinorStructure.{u, u, u, u, u} ρ P,
        IsTrivialPrincipalBundle Gtilde S.Q ∧ IsTrivialPrincipalBundle G P) ∧
      (Nonempty (SpinorStructure.{u, u, u, u, u} ρ P) ↔ IsTrivialPrincipalBundle G P) ∧
      (Nonempty (SpinorStructure.{u, u, u, u, u} ρ P) ↔
        ∃ s : C(M, TotalSpace G P), ∀ m, (s m).proj = m) := by
  have hspin : ∀ S : SpinorStructure.{u, u, u, u, u} ρ P,
      IsTrivialPrincipalBundle Gtilde S.Q ∧ IsTrivialPrincipalBundle G P := by
    intro S
    have hQ : IsTrivialPrincipalBundle Gtilde S.Q := hAllTriv S.Q
    refine ⟨hQ, ?_⟩
    obtain ⟨sQ, hsQ⟩ := (isTrivialPrincipalBundle_iff_globalSection S.Q).mp hQ
    refine (isTrivialPrincipalBundle_iff_globalSection P).mpr ?_
    refine ⟨⟨fun m ↦ S.uTotal (sQ m), S.continuous_uTotal.comp sQ.continuous⟩, fun m ↦ ?_⟩
    exact hsQ m
  have hiff : Nonempty (SpinorStructure.{u, u, u, u, u} ρ P) ↔ IsTrivialPrincipalBundle G P := by
    constructor
    · rintro ⟨S⟩
      exact (hspin S).right
    · rintro ⟨eP⟩
      refine ⟨{
        Q := Bundle.Trivial M Gtilde
        topTotal := Bundle.Trivial.topologicalSpace M Gtilde
        topFiber := inferInstance
        fiberBundle := inferInstance
        mulAction := inferInstance
        principalBundle := inferInstance
        u := fun m g ↦ eP.equivAt m (ρ g)
        continuous_u :=
          eP.continuous_toFun.comp
            ((Bundle.Trivial.homeomorphProd M G).symm.continuous.comp
              ((continuous_fst.prodMk (ρ.continuous.comp continuous_snd)).comp
                (Bundle.Trivial.homeomorphProd M Gtilde).continuous))
        equivariant := fun m x g ↦ by
          -- Unfold right multiplication on `Bundle.Trivial M Gtilde`.
          change eP.equivAt m (ρ (x * g)) = op (ρ g) • eP.equivAt m (ρ x)
          rw [map_mul]
          exact eP.equivAt_op_smul m (ρ x) (ρ g) }⟩
  exact ⟨hspin, hiff, hiff.trans (isTrivialPrincipalBundle_iff_globalSection P)⟩

/-- **Corollary (Subsection 10.1, Geroch)**, as stated in the thesis for the Lorentz group:
if every principal `SL(2, ℂ)`-bundle over `M` is trivial, then a principal `SO₀(1, 3)`-bundle
`P → M` (for instance the bundle of oriented, time-oriented orthonormal frames of a spacetime)
admits a spinor structure if and only if it has a continuous global section, that is, a
global frame field. See `geroch_trivial_of_spinorStructure` for the role of the hypothesis. -/
theorem geroch_lorentz_iff_parallelisable
    {M : Type} [TopologicalSpace M]
    (hAllTriv : ∀ (Q : M → Type)
      [TopologicalSpace (TotalSpace (Matrix.SpecialLinearGroup (Fin 2) ℂ) Q)]
      [∀ m, TopologicalSpace (Q m)]
      [FiberBundle (Matrix.SpecialLinearGroup (Fin 2) ℂ) Q]
      [∀ m, MulAction (Matrix.SpecialLinearGroup (Fin 2) ℂ)ᵐᵒᵖ (Q m)]
      [PrincipalBundle (Matrix.SpecialLinearGroup (Fin 2) ℂ) Q],
      IsTrivialPrincipalBundle (Matrix.SpecialLinearGroup (Fin 2) ℂ) Q)
    (P : M → Type) [TopologicalSpace (TotalSpace LorentzSO0 P)] [∀ m, TopologicalSpace (P m)]
    [FiberBundle LorentzSO0 P] [∀ m, MulAction LorentzSO0ᵐᵒᵖ (P m)] [PrincipalBundle LorentzSO0 P] :
    Nonempty (SpinorStructure.{0, 0, 0, 0, 0} rhoLorentz P) ↔
      ∃ s : C(M, TotalSpace LorentzSO0 P), ∀ m, (s m).proj = m :=
  (geroch_trivial_of_spinorStructure (ρ := rhoLorentz) hAllTriv P).right.right

end GerochCorollary

/-! ### Loops and induced maps on fundamental groups

General lemmas used throughout the rest of the module. -/

section LoopLemmas

/-- Every element of `π₁(X, x)` is the class of a loop at `x`. -/
private lemma exists_loop_rep {X : Type*} [TopologicalSpace X] {x : X} (α : π₁(X, x)) :
    ∃ γ : Path x x, FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) = α :=
  ⟨_, FundamentalGroup.fromPath_mk_out α⟩

/-- **The diagonal of a square.** Suppose a map `F` of the unit square into `X` restricts to
the loop `a` on the left edge, to the loop `b` on the top edge, and to the loop `d` on the
diagonal. Then `d` is homotopic to `a` followed by `b`. This is the argument, used twice in
Section 10, that a loop of the form `t ↦ F(t, t)` splits as a product. -/
private lemma quotient_mk_diag_eq_trans {X : Type*} [TopologicalSpace X] {p : X}
    (F : C(I × I, X)) (a b d : Path p p)
    (ha : ∀ t, F (0, t) = a t) (hb : ∀ t, F (t, 1) = b t) (hd : ∀ t, F (t, t) = d t) :
    Path.Homotopic.Quotient.mk d = Path.Homotopic.Quotient.mk (a.trans b) := by
  let qDiag : Path ((0 : I), (0 : I)) ((1 : I), (1 : I)) :=
    Path.mk ⟨fun t ↦ (t, t), continuous_id.prodMk continuous_id⟩ rfl rfl
  let qEdges : Path ((0 : I), (0 : I)) ((1 : I), (1 : I)) :=
    (Path.mk ⟨fun t ↦ (0, t), continuous_const.prodMk continuous_id⟩ rfl rfl).trans
      (Path.mk ⟨fun t ↦ (t, 1), continuous_id.prodMk continuous_const⟩ rfl rfl)
  have hF0 : p = F (0, 0) := ((hd 0).trans d.source).symm
  have hF1 : p = F (1, 1) := ((hd 1).trans d.target).symm
  have hdiag : (qDiag.map F.continuous).cast hF0 hF1 = d := Path.ext (funext hd)
  have hedges : (qEdges.map F.continuous).cast hF0 hF1 = a.trans b := by
    refine Path.ext (funext fun t ↦ ?_)
    -- Evaluate `F ∘ qEdges` and `a.trans b` on the two halves of the interval.
    change F (qEdges t) = (a.trans b) t
    simp only [qEdges, Path.trans_apply]
    split_ifs
    · exact ha _
    · exact hb _
  -- Any two paths in the square with the same endpoints are homotopic; apply `F`.
  rw [← hdiag, ← hedges]
  exact congrArg (fun x : Path.Homotopic.Quotient ((0 : I), (0 : I)) ((1 : I), (1 : I)) ↦
    (x.map F).cast hF0 hF1) (Quotient.sound (path_homotopic_unitSquare qDiag qEdges))

end LoopLemmas

/-! ### The exact sequence `π₁(G) → π₁(P) → π₁(M)` and complements of `i_*(π₁(G))` -/

section Complements

universe u

variable {M G Gtilde : Type u} [TopologicalSpace M]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group Gtilde] [TopologicalSpace Gtilde] {ρ : Gtilde →ₜ* G}
  {P : M → Type u} [TopologicalSpace (TotalSpace G P)] [∀ m, TopologicalSpace (P m)]
  [FiberBundle G P] [∀ m, MulAction Gᵐᵒᵖ (P m)] [PrincipalBundle G P]

omit [Group Gtilde] [TopologicalSpace Gtilde] in
/-- The composite `π_* ∘ i_* : π₁(G, 1) → π₁(P, p₀) → π₁(M)` is trivial. -/
private lemma projStar_fibreInclusionStar (p₀ : TotalSpace G P) (g : π₁(G, 1)) :
    projStar G P (rfl : projMap G P p₀ = p₀.proj) (fibreInclusionStar p₀ g) = 1 :=
  (principalBundle_mem_range_fibreInclusion_iff p₀ _).mp ⟨g, rfl⟩

omit [Group Gtilde] [TopologicalSpace Gtilde] in
/-- Two elements of a complement `K` of `i_*(π₁(G, 1))` in `π₁(P, p₀)` with the same image in
`π₁(M)` are equal: their quotient lies in `K ∩ i_*(π₁(G, 1)) = 1`. -/
private lemma eq_of_projStar_eq {p₀ : TotalSpace G P} {K : Subgroup π₁(TotalSpace G P, p₀)}
    (hK : IsSplittingSubgroup (fibreInclusionStar p₀).range K)
    {x y : π₁(TotalSpace G P, p₀)} (hx : x ∈ K) (hy : y ∈ K)
    (h : projStar G P (rfl : projMap G P p₀ = p₀.proj) x = projStar G P rfl y) : x = y := by
  have hmem : x⁻¹ * y ∈ (fibreInclusionStar p₀).range :=
    (principalBundle_mem_range_fibreInclusion_iff p₀ _).mpr (by
      rw [map_mul, map_inv, h, inv_mul_cancel])
  exact inv_mul_eq_one.mp
    (Subgroup.disjoint_def.mp hK.left (K.mul_mem (K.inv_mem hx) hy) hmem)

/-- **Proposition 7.8**, at an arbitrary base point `p = u(q)`: the subgroup `u_*(π₁(Q, q))` is
a complement of `i_*(π₁(G, 1))` in `π₁(P, p)`. -/
private lemma isSplittingSubgroup_range_uStar [IsTopologicalGroup Gtilde]
    [SimplyConnectedSpace Gtilde] (S : SpinorStructure.{u, u, u, u, u} ρ P)
    {q : TotalSpace Gtilde S.Q} {p : TotalSpace G P} (hq : S.uTotal q = p) :
    IsSplittingSubgroup (fibreInclusionStar p).range (S.uStar hq).range := by
  subst hq
  exact S.disjoint_and_sup_eq_top q

/-- **Proposition 7.7**, at an arbitrary base point `p = u(q)`: `i_*` is injective. -/
private lemma fibreInclusionStar_injective [IsTopologicalGroup Gtilde]
    [SimplyConnectedSpace Gtilde] (hρ : IsCoveringMap ρ) (S : SpinorStructure ρ P)
    {q : TotalSpace Gtilde S.Q} {p : TotalSpace G P} (hq : S.uTotal q = p) :
    Function.Injective (fibreInclusionStar p) := by
  subst hq
  exact S.fibreInclusion_injective hρ q

/-- A complement of a central subgroup `J` contained in another complement of `J` is equal to
it. -/
private lemma isSplittingSubgroup_eq_of_le {Γ : Type*} [Group Γ] {J K₁ K₂ : Subgroup Γ}
    (hJ : J ≤ Subgroup.center Γ) (h₁ : IsSplittingSubgroup J K₁) (h₂ : IsSplittingSubgroup J K₂)
    (hle : K₁ ≤ K₂) : K₁ = K₂ := by
  refine le_antisymm hle fun x hx ↦ ?_
  have : J.Normal := Subgroup.normal_of_le_center hJ
  -- Write `x = k * i` with `k ∈ K₁` and `i ∈ J`; then `i ∈ K₂ ∩ J` is trivial.
  obtain ⟨k, hk, i, hi, rfl⟩ :=
    Subgroup.mem_sup_of_normal_right.mp (h₁.right.symm ▸ Subgroup.mem_top x)
  have hi₂ : i ∈ K₂ := by
    have h := K₂.mul_mem (K₂.inv_mem (hle hk)) hx
    rwa [inv_mul_cancel_left] at h
  rw [Subgroup.disjoint_def.mp h₂.left hi₂ hi, mul_one]
  exact hk

/-- Two spinor structures `u₁ : Q₁ → P` and `u₂ : Q₂ → P` with connected total spaces are
equivalent as soon as `u₁_*(π₁(Q₁)) ≤ u₂_*(π₁(Q₂))`: both subgroups are complements of the
central subgroup `i_*(π₁(G, 1))`, so the inclusion is an equality and Proposition 7.12
applies. -/
private lemma equiv_of_range_uStar_le [IsTopologicalGroup Gtilde] [SimplyConnectedSpace Gtilde]
    (hρ : IsCoveringMap ρ) (S₁ S₂ : SpinorStructure.{u, u, u, u, u} ρ P)
    [PathConnectedSpace (TotalSpace Gtilde S₁.Q)]
    [LocallyPathConnectedSpace (TotalSpace Gtilde S₁.Q)]
    [PathConnectedSpace (TotalSpace Gtilde S₂.Q)]
    [LocallyPathConnectedSpace (TotalSpace Gtilde S₂.Q)]
    {p₀ : TotalSpace G P} {q₁ : TotalSpace Gtilde S₁.Q} {q₂ : TotalSpace Gtilde S₂.Q}
    (hq₁ : S₁.uTotal q₁ = p₀) (hq₂ : S₂.uTotal q₂ = p₀)
    (hle : (S₁.uStar hq₁).range ≤ (S₂.uStar hq₂).range) :
    Nonempty (SpinorStructure.Equiv S₁ S₂) :=
  (SpinorStructure.equiv_iff_range_eq hρ S₁ S₂ hq₁ hq₂).mpr
    (isSplittingSubgroup_eq_of_le (fibreInclusionStar_range_le_center p₀)
      (isSplittingSubgroup_range_uStar S₁ hq₁) (isSplittingSubgroup_range_uStar S₂ hq₂) hle)

omit [IsTopologicalGroup G] in
/-- If `u(q) = p` then `q` and `p` lie over the same point of `M`. -/
private lemma projMap_eq_of_uTotal_eq (S : SpinorStructure ρ P) {q : TotalSpace Gtilde S.Q}
    {p : TotalSpace G P} (hq : S.uTotal q = p) : projMap Gtilde S.Q q = p.proj :=
  congrArg TotalSpace.proj hq

omit [IsTopologicalGroup G] in
/-- The spinor structure map commutes with the projections: `π_{P*} ∘ u_* = π_{Q*}`. -/
private lemma projStar_uStar (S : SpinorStructure ρ P) {q : TotalSpace Gtilde S.Q}
    {p : TotalSpace G P} (hq : S.uTotal q = p) (β : π₁(TotalSpace Gtilde S.Q, q)) :
    projStar G P (rfl : projMap G P p = p.proj) (S.uStar hq β) =
      projStar Gtilde S.Q (projMap_eq_of_uTotal_eq S hq) β :=
  FundamentalGroup.mapOfEq_mapOfEq_eq_mapOfEq rfl hq rfl _ β

end Complements

/-! ### Subsection 10.1: realisable homomorphisms -/

section Realisable

variable {M G Gtilde : Type*} [TopologicalSpace M]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- **Definition (Subsection 10.1)**: a homomorphism `φ : π₁(M, m₀) → π₁(G, 1)` is
*realisable* if it is induced by a continuous map `ζ : M → G` with `ζ(m₀) = 1`. -/
def IsRealisable (m₀ : M) (φ : π₁(M, m₀) →* π₁(G, 1)) : Prop :=
  ∃ (ζ : C(M, G)) (hζ : ζ m₀ = 1), FundamentalGroup.mapOfEq ζ hζ = φ

omit [IsTopologicalGroup G] in
/-- The trivial homomorphism `π₁(M, m₀) → π₁(G, 1)` is realisable, by the constant map `1`. -/
theorem isRealisable_one (m₀ : M) :
    IsRealisable (G := G) m₀ 1 := by
  refine ⟨ContinuousMap.const M (1 : G), ContinuousMap.const_apply (1 : G) m₀, ?_⟩
  refine MonoidHom.ext fun α ↦ ?_
  obtain ⟨γ, rfl⟩ := exists_loop_rep α
  rw [FundamentalGroup.mapOfEq_apply]
  apply CategoryTheory.End.ext
  exact congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun _ ↦ rfl))

/-- The pointwise product `m ↦ ζ₁(m) ζ₂(m)` of two based maps `M → G` induces the product of
the induced homomorphisms on fundamental groups (by Lemma A.1). -/
theorem fundamentalGroup_mapOfEq_mul (m₀ : M) (ζ₁ ζ₂ : C(M, G))
    (h₁ : ζ₁ m₀ = 1) (h₂ : ζ₂ m₀ = 1) (α : π₁(M, m₀)) :
    FundamentalGroup.mapOfEq
        ⟨fun m ↦ ζ₁ m * ζ₂ m, ζ₁.continuous.mul ζ₂.continuous⟩
        (by simp [h₁, h₂]) α =
      FundamentalGroup.mapOfEq ζ₁ h₁ α * FundamentalGroup.mapOfEq ζ₂ h₂ α := by
  rw [← fundamentalGroup_pointwise_mul_eq_concat]
  obtain ⟨γ, rfl⟩ := exists_loop_rep α
  rw [FundamentalGroup.mapOfEq_apply, FundamentalGroup.mapOfEq_apply,
    FundamentalGroup.mapOfEq_apply]
  apply CategoryTheory.End.ext
  exact congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun _ ↦ rfl))

/-- The pointwise inverse `m ↦ ζ(m)⁻¹` of a based map `M → G` induces the inverse of the
induced homomorphism on fundamental groups. -/
theorem fundamentalGroup_mapOfEq_inv (m₀ : M) (ζ : C(M, G))
    (hζ : ζ m₀ = 1) (α : π₁(M, m₀)) :
    FundamentalGroup.mapOfEq
        ⟨fun m ↦ (ζ m)⁻¹, ζ.continuous.inv⟩ (by simp [hζ]) α =
      (FundamentalGroup.mapOfEq ζ hζ α)⁻¹ := by
  let ζinv : C(M, G) := ⟨fun m ↦ (ζ m)⁻¹, ζ.continuous.inv⟩
  have hmul := fundamentalGroup_mapOfEq_mul m₀ ζ ζinv hζ (by simp [ζinv, hζ]) α
  -- The product `ζ · ζ⁻¹` is the constant map `1`, which induces the trivial homomorphism.
  have hconst : FundamentalGroup.mapOfEq
      ⟨fun m ↦ ζ m * ζinv m, ζ.continuous.mul ζinv.continuous⟩ (y := (1 : G))
      (by simp [ζinv]) α = 1 := by
    obtain ⟨γ, rfl⟩ := exists_loop_rep α
    rw [FundamentalGroup.mapOfEq_apply]
    apply CategoryTheory.End.ext
    exact congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun _ ↦ mul_inv_cancel _))
  rw [hconst] at hmul
  exact eq_inv_of_mul_eq_one_right hmul.symm

/-- The pointwise product of two realisable homomorphisms is realisable (remark in
Subsection 10.1). -/
theorem isRealisable_mul (m₀ : M) {φ₁ φ₂ : π₁(M, m₀) →* π₁(G, 1)}
    (h₁ : IsRealisable m₀ φ₁) (h₂ : IsRealisable m₀ φ₂) :
    IsRealisable m₀
      { toFun := fun α ↦ φ₁ α * φ₂ α
        map_one' := by simp
        map_mul' := fun α β ↦ by
          rw [map_mul, map_mul, mul_assoc, ← mul_assoc (φ₁ β),
            fundamentalGroup_topologicalGroup_comm (φ₁ β) (φ₂ α), mul_assoc, ← mul_assoc] } := by
  rcases h₁ with ⟨ζ₁, hζ₁, rfl⟩
  rcases h₂ with ⟨ζ₂, hζ₂, rfl⟩
  refine ⟨⟨fun m ↦ ζ₁ m * ζ₂ m, ζ₁.continuous.mul ζ₂.continuous⟩, by simp [hζ₁, hζ₂], ?_⟩
  exact MonoidHom.ext fun α ↦ fundamentalGroup_mapOfEq_mul m₀ ζ₁ ζ₂ hζ₁ hζ₂ α

/-- The pointwise inverse of a realisable homomorphism is realisable (remark in
Subsection 10.1). -/
theorem isRealisable_inv (m₀ : M) {φ : π₁(M, m₀) →* π₁(G, 1)}
    (h : IsRealisable m₀ φ) :
    IsRealisable m₀
      { toFun := fun α ↦ (φ α)⁻¹
        map_one' := by simp
        map_mul' := fun α β ↦ by
          rw [map_mul, mul_inv_rev, fundamentalGroup_topologicalGroup_comm] } := by
  rcases h with ⟨ζ, hζ, rfl⟩
  refine ⟨⟨fun m ↦ (ζ m)⁻¹, ζ.continuous.inv⟩, by simp [hζ], ?_⟩
  exact MonoidHom.ext fun α ↦ fundamentalGroup_mapOfEq_inv m₀ ζ hζ α

/-- The map `m ↦ ζ₁(m)⁻¹ ζ₂(m)` induces `α ↦ (ζ₁_* α)⁻¹ (ζ₂_* α)` on fundamental groups. -/
private lemma fundamentalGroup_mapOfEq_inv_mul (m₀ : M) (ζ₁ ζ₂ : C(M, G))
    (h₁ : ζ₁ m₀ = 1) (h₂ : ζ₂ m₀ = 1) (α : π₁(M, m₀)) :
    FundamentalGroup.mapOfEq
        ⟨fun m ↦ (ζ₁ m)⁻¹ * ζ₂ m, ζ₁.continuous.inv.mul ζ₂.continuous⟩
        (by simp [h₁, h₂]) α =
      (FundamentalGroup.mapOfEq ζ₁ h₁ α)⁻¹ * FundamentalGroup.mapOfEq ζ₂ h₂ α := by
  have hmul := fundamentalGroup_mapOfEq_mul m₀ ⟨fun m ↦ (ζ₁ m)⁻¹, ζ₁.continuous.inv⟩ ζ₂
    (by simp [h₁]) h₂ α
  rw [fundamentalGroup_mapOfEq_inv m₀ ζ₁ h₁ α] at hmul
  exact hmul

/-- **The freedom in the choice of `ζ` (end of the proof of Proposition 10.3)**: two based
maps `ζ₁, ζ₂ : M → G` induce the same homomorphism `π₁(M, m₀) → π₁(G, 1)` if and only if
`m ↦ ζ₁(m)⁻¹ ζ₂(m)` lifts through the covering `ρ : G̃ → G` to a based map `ν : M → G̃`. -/
theorem realisable_diff_lifts_iff [PathConnectedSpace M] [LocallyPathConnectedSpace M]
    [Group Gtilde] [TopologicalSpace Gtilde] [SimplyConnectedSpace Gtilde]
    {ρ : Gtilde →ₜ* G} (hρ : IsCoveringMap ρ) (m₀ : M)
    (ζ₁ ζ₂ : C(M, G)) (h₁ : ζ₁ m₀ = 1) (h₂ : ζ₂ m₀ = 1) :
    FundamentalGroup.mapOfEq ζ₁ h₁ = FundamentalGroup.mapOfEq ζ₂ h₂ ↔
      ∃ ν : C(M, Gtilde), ν m₀ = 1 ∧ ∀ m, (ζ₁ m)⁻¹ * ζ₂ m = ρ (ν m) := by
  let μ : C(M, G) := ⟨fun m ↦ (ζ₁ m)⁻¹ * ζ₂ m, ζ₁.continuous.inv.mul ζ₂.continuous⟩
  have hμ : μ m₀ = 1 := by simp [μ, h₁, h₂]
  have hμ_val : ∀ α, FundamentalGroup.mapOfEq μ hμ α =
      (FundamentalGroup.mapOfEq ζ₁ h₁ α)⁻¹ * FundamentalGroup.mapOfEq ζ₂ h₂ α :=
    fundamentalGroup_mapOfEq_inv_mul m₀ ζ₁ ζ₂ h₁ h₂
  constructor
  · -- If `ζ₁_* = ζ₂_*` then `μ_*` is trivial, so `μ` lifts by the lifting criterion.
    intro heq
    have hμ_one : ∀ α, FundamentalGroup.map μ m₀ α = 1 := fun α ↦ by
      have h1 : FundamentalGroup.mapOfEq μ hμ α = 1 := by
        rw [hμ_val α, heq, inv_mul_cancel]
      have hgen : ∀ {x : G} (hx : μ m₀ = x),
          FundamentalGroup.mapOfEq μ hx α = 1 → FundamentalGroup.map μ m₀ α = 1 := by
        intro x hx h
        subst hx
        rwa [FundamentalGroup.mapOfEq_rfl] at h
      exact hgen hμ h1
    have hle : (FundamentalGroup.map μ m₀).range ≤
        (FundamentalGroup.mapOfEq ρ.toContinuousMap ((map_one ρ).trans hμ.symm)).range := by
      rintro _ ⟨α, rfl⟩
      exact ⟨1, by rw [map_one, hμ_one α]⟩
    obtain ⟨ν, ⟨hν0, hν_lifts⟩, _⟩ :=
      hρ.existsUnique_continuousMap_lifts_of_range_le (f := μ) (a₀ := m₀) (e₀ := (1 : Gtilde))
        ((map_one ρ).trans hμ.symm) hle
    exact ⟨ν, hν0, fun m ↦ (congrFun hν_lifts m).symm⟩
  · -- If `μ = ρ ∘ ν` then `μ_*` factors through `π₁(G̃) = 1`.
    rintro ⟨ν, hν0, hν_eq⟩
    refine MonoidHom.ext fun α ↦ ?_
    have hμ1 : FundamentalGroup.mapOfEq μ hμ α = 1 := by
      have hcomp : FundamentalGroup.mapOfEq ρ.toContinuousMap (map_one ρ)
          (FundamentalGroup.mapOfEq ν hν0 α) = FundamentalGroup.mapOfEq μ hμ α :=
        FundamentalGroup.mapOfEq_mapOfEq_eq_mapOfEq (f := ν) (g := ρ.toContinuousMap) (k := μ)
          (ContinuousMap.ext fun m ↦ (hν_eq m).symm) hν0 (map_one ρ) hμ α
      have hν1 : FundamentalGroup.mapOfEq ν hν0 α = 1 := Subsingleton.elim _ _
      rw [← hcomp, hν1, map_one]
    rw [hμ_val α] at hμ1
    exact inv_mul_eq_one.mp hμ1

end Realisable

/-! ### Subsection 10.1: Proposition 10.3 -/

section RealisableAndProp10_3

universe u

variable {M G Gtilde : Type*} [TopologicalSpace M]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- The twisted trivial spinor structure `u_ζ(m, g̃) = (m, ζ(m) * ρ(g̃))` on `Bundle.Trivial M G`
associated to a continuous map `ζ : C(M, G)` (Proposition 10.3). -/
@[expose] def twistedTrivialSpinorStructure {Gtilde : Type*} [Group Gtilde]
    [TopologicalSpace Gtilde] (ρ : Gtilde →ₜ* G) (ζ : C(M, G)) :
    SpinorStructure ρ (Bundle.Trivial M G) where
  Q := Bundle.Trivial M Gtilde
  topTotal := Bundle.Trivial.topologicalSpace M Gtilde
  topFiber := inferInstance
  fiberBundle := inferInstance
  mulAction := inferInstance
  principalBundle := inferInstance
  u m g := ζ m * ρ g
  continuous_u :=
    (Bundle.Trivial.homeomorphProd M G).symm.continuous.comp
      ((continuous_fst.prodMk
        ((ζ.continuous.comp continuous_fst).mul (ρ.continuous.comp continuous_snd))).comp
        (Bundle.Trivial.homeomorphProd M Gtilde).continuous)
  equivariant m x g := by
    -- Unfold right multiplication on `Bundle.Trivial M Gtilde`.
    change ζ m * ρ (x * g) = (ζ m * ρ x) * ρ g
    rw [map_mul, mul_assoc]

/-- The trivial connected spinor structure `M × Gtilde → M × G` on `Bundle.Trivial M G`. -/
def trivialConnectedSpinorStructure {M G Gtilde : Type u} [TopologicalSpace M]
    [PathConnectedSpace M] [LocallyPathConnectedSpace M]
    [Group G] [TopologicalSpace G]
    [Group Gtilde] [TopologicalSpace Gtilde]
    [SimplyConnectedSpace Gtilde] [LocallyPathConnectedSpace Gtilde]
    (ρ : Gtilde →ₜ* G) :
    ConnectedSpinorStructure ρ (Bundle.Trivial M G) where
  toSpinorStructure := trivialSpinorStructure ρ
  pathConnected := by
    let e := Bundle.Trivial.homeomorphProd M Gtilde
    refine ⟨⟨e.symm (Classical.arbitrary M, 1)⟩, fun x y ↦ ?_⟩
    obtain ⟨γ⟩ := PathConnectedSpace.joined (e x) (e y)
    exact ⟨(γ.map e.symm.continuous).cast (e.symm_apply_apply x).symm (e.symm_apply_apply y).symm⟩
  locallyPathConnected := by
    let e := Bundle.Trivial.homeomorphProd M Gtilde
    exact e.isOpenEmbedding.isLocalHomeomorph.locallyPathConnectedSpace

omit [IsTopologicalGroup G] in
/-- Path-connectedness of `TotalSpace G (Bundle.Trivial M G)` from `M` and `G`. -/
theorem trivialTotalSpace_pathConnected [PathConnectedSpace M] [PathConnectedSpace G] :
    PathConnectedSpace (TotalSpace G (Bundle.Trivial M G)) := by
  let e := Bundle.Trivial.homeomorphProd M G
  refine ⟨⟨e.symm (Classical.arbitrary M, 1)⟩, fun x y ↦ ?_⟩
  obtain ⟨γ⟩ := PathConnectedSpace.joined (e x) (e y)
  exact ⟨(γ.map e.symm.continuous).cast (e.symm_apply_apply x).symm (e.symm_apply_apply y).symm⟩

omit [Group G] [IsTopologicalGroup G] in
/-- Local path-connectedness of `TotalSpace G (Bundle.Trivial M G)` from `M` and `G`. -/
theorem trivialTotalSpace_locallyPathConnected [LocallyPathConnectedSpace M]
    [LocallyPathConnectedSpace G] :
    LocallyPathConnectedSpace (TotalSpace G (Bundle.Trivial M G)) :=
  (Bundle.Trivial.homeomorphProd M G).isOpenEmbedding.isLocalHomeomorph.locallyPathConnectedSpace

end RealisableAndProp10_3

/-! ### Subsection 10.1: the proof of Proposition 10.3

Write `s_g : M → M × G` for the constant section `m ↦ (m, g)`. The proof rests on two facts.

* Since `G̃` is simply connected, `(s_g̃)_*` is onto `π₁(M × G̃)`, and for the twisted trivial
  spinor structure `u_κ(m, g̃) = (m, κ(m) ρ(g̃))` one has
  `u_κ* ((s_g̃)_* α) = (s_1)_* α · i_*(ζ_* α)` with `ζ = κ · ρ(g̃)`
  (`twisted_uStar_constSection`).
* If `S'` corresponds to `φ` relative to the trivial spinor structure, then
  `(s_1)_* α · i_*(φ α)` lies in `K' = u'_*(π₁(Q'))` (`constSection_mul_classifyingHom_mem`).

Because `K'` is a complement of `i_*(π₁(G, 1))`, comparing the two gives both directions. -/

section Proposition10_3

universe u

/-- The constant section `s_g : m ↦ (m, g)` of the trivial bundle `M × G → M`. -/
private abbrev constSection (M : Type*) {G : Type*} [TopologicalSpace M] [TopologicalSpace G]
    (g : G) : C(M, TotalSpace G (Bundle.Trivial M G)) :=
  ⟨fun m ↦ TotalSpace.mk' G m g,
    (Bundle.Trivial.homeomorphProd M G).symm.continuous.comp
      (continuous_id.prodMk continuous_const)⟩

/-- The point `(m, g)` of the total space of the trivial bundle `M × G → M`. -/
private abbrev trivPt {M G : Type*} (m : M) (g : G) : TotalSpace G (Bundle.Trivial M G) :=
  ⟨m, g⟩

/-- The map `m ↦ κ(m) g`, for `κ : M → G` and a constant `g : G`. -/
private abbrev mulConst {M G : Type*} [TopologicalSpace M] [TopologicalSpace G] [Mul G]
    [ContinuousMul G] (κ : C(M, G)) (g : G) : C(M, G) :=
  ⟨fun m ↦ κ m * g, κ.continuous.mul continuous_const⟩

variable {M G Gtilde : Type u} [TopologicalSpace M]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group Gtilde] [TopologicalSpace Gtilde] [IsTopologicalGroup Gtilde]
  [SimplyConnectedSpace Gtilde] {ρ : Gtilde →ₜ* G}

omit [Group Gtilde] [IsTopologicalGroup Gtilde] in
/-- For simply connected `G̃`, every loop in `M × G̃` can be deformed into a constant section:
`(s_g̃)_* : π₁(M, m₀) → π₁(M × G̃, (m₀, g̃))` is surjective. -/
private lemma constSection_pi1_surjective (m₀ : M) (gt₀ : Gtilde) :
    Function.Surjective
      (FundamentalGroup.mapOfEq (constSection M gt₀) (y := trivPt m₀ gt₀) rfl) := by
  intro β
  obtain ⟨γ, rfl⟩ := exists_loop_rep β
  let eQ : TotalSpace Gtilde (Bundle.Trivial M Gtilde) ≃ₜ M × Gtilde :=
    Bundle.Trivial.homeomorphProd M Gtilde
  let γM : Path m₀ m₀ := γ.map (FiberBundle.continuous_proj Gtilde (Bundle.Trivial M Gtilde))
  let γG : Path gt₀ gt₀ := γ.map (continuous_snd.comp eQ.continuous)
  -- Contract the `G̃` component of the loop, keeping the `M` component fixed.
  obtain ⟨HG⟩ := SimplyConnectedSpace.paths_homotopic γG (Path.refl gt₀)
  let H : Path.Homotopy γ (γM.map (constSection M gt₀).continuous) :=
    { toFun := fun st ↦ eQ.symm (γM st.snd, HG st)
      continuous_toFun :=
        eQ.symm.continuous.comp ((γM.continuous.comp continuous_snd).prodMk HG.continuous)
      map_zero_left := fun t ↦ TotalSpace.ext rfl (heq_of_eq (HG.map_zero_left t))
      map_one_left := fun t ↦ TotalSpace.ext rfl (heq_of_eq (HG.map_one_left t))
      prop' := fun s t ht ↦ by
        rcases ht with rfl | rfl
        · exact TotalSpace.ext rfl (heq_of_eq (HG.prop' s 0 (Or.inl rfl)))
        · exact TotalSpace.ext rfl (heq_of_eq (HG.prop' s 1 (Or.inr rfl))) }
  refine ⟨FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γM), ?_⟩
  rw [FundamentalGroup.mapOfEq_apply]
  apply CategoryTheory.End.ext
  exact (Quotient.sound (⟨H⟩ : Path.Homotopic γ (γM.map (constSection M gt₀).continuous))).symm

omit [Group G] [IsTopologicalGroup G] in
/-- A constant section is a section: `π_* ∘ (s_g)_* = id` on `π₁(M, m₀)`. -/
private lemma projStar_constSection (m₀ : M) (g : G) (α : π₁(M, m₀)) :
    projStar G (Bundle.Trivial M G) (rfl : projMap G _ (trivPt m₀ g) = m₀)
      (FundamentalGroup.mapOfEq (constSection M g) (y := trivPt m₀ g) rfl α) = α :=
  FundamentalGroup.mapOfEq_mapOfEq_of_comp_eq_id (projMap G (Bundle.Trivial M G))
    (constSection M g) rfl rfl (ContinuousMap.ext fun _ ↦ rfl) α

omit [IsTopologicalGroup Gtilde] [SimplyConnectedSpace Gtilde] in
/-- **The twisted trivial spinor structure on `π₁`.** For `u_κ(m, g̃) = (m, κ(m) ρ(g̃))` with
`κ(m₀) ρ(g̃₀) = 1`, and `ζ = κ · ρ(g̃₀)`, the loop `u_κ ∘ s_g̃₀ ∘ γ = (γ, ζ ∘ γ)` is the diagonal
of the square `(s, t) ↦ (γ(s), ζ(γ(t)))`, so that
`u_κ* ((s_g̃₀)_* α) = (s_1)_* α · i_*(ζ_* α)`. -/
private lemma twisted_uStar_constSection (ρ : Gtilde →ₜ* G) (κ : C(M, G)) (m₀ : M)
    (gt₀ : Gtilde) (hbp : κ m₀ * ρ gt₀ = 1)
    (hq : (twistedTrivialSpinorStructure ρ κ).uTotal (trivPt m₀ gt₀) = trivPt m₀ 1)
    (α : π₁(M, m₀)) :
    (twistedTrivialSpinorStructure ρ κ).uStar hq
        (FundamentalGroup.mapOfEq (constSection M gt₀) (y := trivPt m₀ gt₀) rfl α) =
      FundamentalGroup.mapOfEq (constSection M (1 : G)) (y := trivPt m₀ 1) rfl α *
        fibreInclusionStar (trivPt m₀ 1)
          (FundamentalGroup.mapOfEq (mulConst κ (ρ gt₀)) hbp α) := by
  let ζ : C(M, G) := mulConst κ (ρ gt₀)
  let p₀ : TotalSpace G (Bundle.Trivial M G) := trivPt m₀ 1
  -- The composite `u_κ ∘ s_g̃₀` is the graph `m ↦ (m, ζ(m))` of `ζ`.
  let graph : C(M, TotalSpace G (Bundle.Trivial M G)) :=
    (⟨_, (twistedTrivialSpinorStructure ρ κ).continuous_uTotal⟩ :
      C(TotalSpace Gtilde (Bundle.Trivial M Gtilde), _)).comp (constSection M gt₀)
  refine (FundamentalGroup.mapOfEq_mapOfEq_eq_mapOfEq (k := graph) rfl rfl hq hq α).trans ?_
  obtain ⟨γ, rfl⟩ := exists_loop_rep α
  rw [FundamentalGroup.mapOfEq_apply, FundamentalGroup.mapOfEq_apply,
    FundamentalGroup.mapOfEq_apply, FundamentalGroup.mapOfEq_apply]
  let pM : Path p₀ p₀ := (γ.map (constSection M (1 : G)).continuous).cast rfl rfl
  let pG : Path p₀ p₀ :=
    (((γ.map ζ.continuous).cast hbp.symm hbp.symm).map (fibreInclusion p₀).continuous).cast
      (fibreInclusion_one p₀).symm (fibreInclusion_one p₀).symm
  let pDiag : Path p₀ p₀ := (γ.map graph.continuous).cast hq.symm hq.symm
  let F : C(I × I, TotalSpace G (Bundle.Trivial M G)) :=
    { toFun := fun st ↦ (Bundle.Trivial.homeomorphProd M G).symm (γ st.fst, ζ (γ st.snd))
      continuous_toFun :=
        (Bundle.Trivial.homeomorphProd M G).symm.continuous.comp
          ((γ.continuous.comp continuous_fst).prodMk
            ((ζ.continuous.comp γ.continuous).comp continuous_snd)) }
  have ha : ∀ t, F (0, t) = pG t := fun t ↦
    TotalSpace.ext γ.source (heq_of_eq (one_mul (ζ (γ t))).symm)
  have hb : ∀ t, F (t, 1) = pM t := fun t ↦
    TotalSpace.ext rfl (heq_of_eq ((congrArg ζ γ.target).trans hbp))
  exact CategoryTheory.End.ext (quotient_mk_diag_eq_trans F pG pM pDiag ha hb fun _ ↦ rfl)

omit [IsTopologicalGroup Gtilde] [SimplyConnectedSpace Gtilde] in
/-- A trivialisation `a : M × G̃ ≃ Q'` of the spinor bundle of a spinor structure
`u' : Q' → M × G` exhibits `u'` as a twisted trivial spinor structure `u_κ`, where
`κ(m)` is the `G` component of `u'(a(m, 1))`. -/
private lemma exists_twisted_equiv (S' : SpinorStructure ρ (Bundle.Trivial M G))
    (a : PrincipalBundleEquiv Gtilde (Bundle.Trivial M Gtilde) S'.Q) :
    ∃ κ : C(M, G), Nonempty (SpinorStructure.Equiv (twistedTrivialSpinorStructure ρ κ) S') := by
  let uA : TotalSpace Gtilde (Bundle.Trivial M Gtilde) → TotalSpace G (Bundle.Trivial M G) :=
    fun q ↦ S'.uTotal (a.toHomeomorph q)
  let κ : C(M, G) :=
    ⟨fun m ↦ (uA (trivPt m 1)).snd,
      (continuous_snd.comp (Bundle.Trivial.homeomorphProd M G).continuous).comp
        ((S'.continuous_uTotal.comp a.toHomeomorph.continuous).comp
          (constSection M (1 : Gtilde)).continuous)⟩
  have huA : ∀ q, uA q = (twistedTrivialSpinorStructure ρ κ).uTotal q := by
    intro q
    have h1 : q = op q.snd • TotalSpace.mk' Gtilde q.proj (1 : Gtilde) :=
      TotalSpace.ext rfl (heq_of_eq (one_mul q.snd).symm)
    have h2 : uA q = op (ρ q.snd) • uA ⟨q.proj, (1 : Gtilde)⟩ := by
      conv_lhs => rw [h1]
      -- Unfold `uA` on `(q.proj, 1) · q.snd` and use equivariance of `a` and of `u'`.
      change S'.uTotal (a.toHomeomorph (op q.snd • ⟨q.proj, (1 : Gtilde)⟩)) = _
      rw [a.toHomeomorph_op_smul, S'.uTotal_smul]
    rw [h2]
    refine TotalSpace.ext (a.proj_toHomeomorph ⟨q.proj, (1 : Gtilde)⟩) ?_
    -- Both fibre components are `κ(q.proj) ρ(q.snd)`.
    change op (ρ q.snd) • (uA ⟨q.proj, (1 : Gtilde)⟩).snd ≍ κ q.proj * ρ q.snd
    exact heq_of_eq rfl
  exact ⟨κ, ⟨{ toHomeomorph := a.toHomeomorph
               proj_eq := a.proj_toHomeomorph
               equivariant := a.toHomeomorph_op_smul
               comp_u := funext huA }⟩⟩

variable [PathConnectedSpace M] [LocallyPathConnectedSpace M] [PathConnectedSpace G]
  [LocallyPathConnectedSpace G]
  [SemilocallySimplyConnectedSpace (TotalSpace G (Bundle.Trivial M G))]
  [LocallyPathConnectedSpace Gtilde]

attribute [local instance] trivialTotalSpace_pathConnected trivialTotalSpace_locallyPathConnected

/-- The homomorphism `φ : π₁(M, m₀) → π₁(G, 1)` corresponding to a connected spinor structure
`S'` on the trivial bundle, relative to the trivial spinor structure `M × G̃ → M × G`. -/
private abbrev classifyingHom (hρ : IsCoveringMap ρ) (m₀ : M)
    (S' : ConnectedSpinorStructure ρ (Bundle.Trivial M G)) : π₁(M, m₀) →* π₁(G, 1) :=
  spinorStructuresEquivHom hρ (trivPt m₀ 1) (trivialConnectedSpinorStructure ρ)
    (Quotient.mk (ConnectedSpinorStructure.equivSetoid ρ (Bundle.Trivial M G)) S')

/-- If `S'` corresponds to `φ` relative to the trivial spinor structure, then
`(s_1)_* α · i_*(φ α)` lies in `K' = u'_*(π₁(Q'))` for every `α ∈ π₁(M, m₀)`. Indeed
`(s_1)_* α` lies in the subgroup of the trivial spinor structure and projects to `α`. -/
private lemma constSection_mul_classifyingHom_mem (hρ : IsCoveringMap ρ) (m₀ : M)
    (S' : ConnectedSpinorStructure ρ (Bundle.Trivial M G)) {q' : TotalSpace Gtilde S'.Q}
    (hq' : S'.uTotal q' = trivPt m₀ 1) (α : π₁(M, m₀)) :
    FundamentalGroup.mapOfEq (constSection M (1 : G)) (y := trivPt m₀ 1) rfl α *
        fibreInclusionStar (trivPt m₀ 1) (classifyingHom hρ m₀ S' α) ∈ (S'.uStar hq').range := by
  let S₀ := trivialConnectedSpinorStructure (M := M) ρ
  have hq₀ : S₀.uTotal (trivPt m₀ 1) = trivPt m₀ 1 := TotalSpace.ext rfl (heq_of_eq (map_one ρ))
  have hmem : FundamentalGroup.mapOfEq (constSection M (1 : G)) (y := trivPt m₀ 1) rfl α ∈
      (S₀.uStar hq₀).range :=
    ⟨FundamentalGroup.mapOfEq (constSection M (1 : Gtilde)) (y := trivPt m₀ 1) rfl α,
      FundamentalGroup.mapOfEq_mapOfEq_eq_mapOfEq (f := constSection M (1 : Gtilde))
        (g := ⟨S₀.uTotal, S₀.continuous_uTotal⟩) (k := constSection M (1 : G))
        (ContinuousMap.ext fun m ↦ TotalSpace.ext rfl (heq_of_eq (map_one ρ))) rfl hq₀ rfl α⟩
  have hres := spinorStructuresEquivHom_mul_mem_range hρ (trivPt m₀ 1) S₀ S' (trivPt m₀ 1) hq₀
    q' hq' _ hmem
  rwa [projStar_constSection m₀ (1 : G) α] at hres

/-- **Proposition 10.3**, second part: if `ζ` realises `φ`, then `u_ζ : M × G̃ → M × G` is a
spinor structure equivalent to `S'`. Its subgroup is contained in that of `S'` by
`twisted_uStar_constSection` and `constSection_mul_classifyingHom_mem`. -/
private lemma exists_bundleEquiv_of_realises (hρ : IsCoveringMap ρ) (m₀ : M)
    (S' : ConnectedSpinorStructure ρ (Bundle.Trivial M G)) {q' : TotalSpace Gtilde S'.Q}
    (hq' : S'.uTotal q' = trivPt m₀ 1) (ζ : C(M, G)) (hζ : ζ m₀ = 1)
    (hζφ : FundamentalGroup.mapOfEq ζ hζ = classifyingHom hρ m₀ S') :
    ∃ a : PrincipalBundleEquiv Gtilde (Bundle.Trivial M Gtilde) S'.Q,
      ∀ q, S'.uTotal (a.toHomeomorph q) = (twistedTrivialSpinorStructure ρ ζ).uTotal q := by
  let Sζ := twistedTrivialSpinorStructure ρ ζ
  have : PathConnectedSpace (TotalSpace Gtilde Sζ.Q) := trivialTotalSpace_pathConnected
  have : LocallyPathConnectedSpace (TotalSpace Gtilde Sζ.Q) :=
    trivialTotalSpace_locallyPathConnected
  have hbp : ζ m₀ * ρ 1 = 1 := by rw [hζ, map_one, mul_one]
  have hqζ : Sζ.uTotal (trivPt m₀ 1) = trivPt m₀ 1 := TotalSpace.ext rfl (heq_of_eq hbp)
  have hle : (Sζ.uStar hqζ).range ≤ (S'.uStar hq').range := by
    rintro _ ⟨β, rfl⟩
    obtain ⟨α, rfl⟩ := constSection_pi1_surjective m₀ (1 : Gtilde) β
    have hζ' : FundamentalGroup.mapOfEq (mulConst ζ (ρ 1)) hbp α =
        classifyingHom hρ m₀ S' α := by
      rw [← hζφ]
      exact FundamentalGroup.mapOfEq_congr (ContinuousMap.ext fun m ↦
        (congrArg (ζ m * ·) (map_one ρ)).trans (mul_one _)) hbp hζ α
    have hmem := constSection_mul_classifyingHom_mem hρ m₀ S' hq' α
    rw [← hζ', ← twisted_uStar_constSection ρ ζ m₀ 1 hbp hqζ α] at hmem
    exact hmem
  obtain ⟨e⟩ := equiv_of_range_uStar_le hρ Sζ S'.toSpinorStructure hqζ hq' hle
  refine ⟨e.toPrincipalBundleEquiv, fun q ↦ ?_⟩
  let q₁ : TotalSpace Gtilde Sζ.Q := q
  exact (congrArg S'.uTotal (e.toPrincipalBundleEquiv_toHomeomorph q₁)).trans
    (congrFun e.comp_u q₁)

/-- **Proposition 10.3**, first part, converse direction: if the spinor bundle `S'.Q` is
trivial, then `S'` is equivalent to some `u_κ`, and `ζ = κ · ρ(g̃₀)` realises `φ`. Both
`(s_1)_* α · i_*(ζ_* α)` and `(s_1)_* α · i_*(φ α)` lie in `K'` and have the same projection
to `π₁(M)`, so they are equal, and `i_*` is injective. -/
private lemma isRealisable_classifyingHom_of_trivial (hρ : IsCoveringMap ρ) (m₀ : M)
    (S' : ConnectedSpinorStructure ρ (Bundle.Trivial M G)) {q' : TotalSpace Gtilde S'.Q}
    (hq' : S'.uTotal q' = trivPt m₀ 1)
    (a : PrincipalBundleEquiv Gtilde (Bundle.Trivial M Gtilde) S'.Q) :
    IsRealisable m₀ (classifyingHom hρ m₀ S') := by
  obtain ⟨κ, ⟨e⟩⟩ := exists_twisted_equiv S'.toSpinorStructure a
  obtain ⟨gt₀, hgt₀⟩ := isCoveringMap_surjective hρ (κ m₀)⁻¹
  have hbp : κ m₀ * ρ gt₀ = 1 := by rw [hgt₀, mul_inv_cancel]
  let Sκ := twistedTrivialSpinorStructure ρ κ
  have : PathConnectedSpace (TotalSpace Gtilde Sκ.Q) := trivialTotalSpace_pathConnected
  have : LocallyPathConnectedSpace (TotalSpace Gtilde Sκ.Q) :=
    trivialTotalSpace_locallyPathConnected
  have hqκ : Sκ.uTotal (trivPt m₀ gt₀) = trivPt m₀ 1 := TotalSpace.ext rfl (heq_of_eq hbp)
  have hrange := (SpinorStructure.equiv_iff_range_eq hρ Sκ S'.toSpinorStructure hqκ hq').mp ⟨e⟩
  refine ⟨mulConst κ (ρ gt₀), hbp, MonoidHom.ext fun α ↦ ?_⟩
  have hζ : FundamentalGroup.mapOfEq (constSection M (1 : G)) (y := trivPt m₀ 1) rfl α *
      fibreInclusionStar (trivPt m₀ 1)
        (FundamentalGroup.mapOfEq (mulConst κ (ρ gt₀)) hbp α) ∈
      (S'.uStar hq').range := by
    rw [← hrange]
    exact ⟨_, twisted_uStar_constSection ρ κ m₀ gt₀ hbp hqκ α⟩
  have heq := eq_of_projStar_eq (isSplittingSubgroup_range_uStar S'.toSpinorStructure hq') hζ
    (constSection_mul_classifyingHom_mem hρ m₀ S' hq' α)
    (by simp only [map_mul, projStar_fibreInclusionStar])
  exact fibreInclusionStar_injective hρ S'.toSpinorStructure hq' (mul_left_cancel heq)

/-- **Proposition 10.3**: let `S'` be a connected spinor structure on the trivial principal
`G`-bundle `M × G`, and let `φ : π₁(M, m₀) → π₁(G, 1)` be the homomorphism corresponding to
`S'` under the Classification Theorem (`spinorStructuresEquivHom`), relative to the trivial
spinor structure `S₀ : M × G̃ → M × G` and the base point `p₀ = (m₀, 1)`. Then:

1. the spinor bundle `S'.Q` is trivial as a principal `G̃`-bundle if and only if `φ` is
   realisable;
2. if `ζ : M → G` with `ζ(m₀) = 1` realises `φ`, there is a trivialisation
   `a : M × G̃ ≃ S'.Q` under which the spinor map becomes
   `u_ζ(m, g̃) = (m, ζ(m) ρ(g̃))` (`twistedTrivialSpinorStructure`).

`spinorStructuresEquivHom` requires the total space `M × G` to be path-connected and locally
path-connected; these instances are `trivialTotalSpace_pathConnected` and
`trivialTotalSpace_locallyPathConnected`, which are local instances in this section. The
freedom in the choice of `ζ` is `realisable_diff_lifts_iff`. -/
theorem trivialBundle_spinorStructure_trivial_iff_realisable
    {M G Gtilde : Type u} [TopologicalSpace M] [PathConnectedSpace M]
    [LocallyPathConnectedSpace M]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [PathConnectedSpace G]
    [LocallyPathConnectedSpace G]
    [SemilocallySimplyConnectedSpace (TotalSpace G (Bundle.Trivial M G))]
    [Group Gtilde] [TopologicalSpace Gtilde] [IsTopologicalGroup Gtilde]
    [SimplyConnectedSpace Gtilde] [LocallyPathConnectedSpace Gtilde]
    {ρ : Gtilde →ₜ* G} (hρ : IsCoveringMap ρ) (m₀ : M)
    (S' : ConnectedSpinorStructure ρ (Bundle.Trivial M G)) :
    let p₀ : TotalSpace G (Bundle.Trivial M G) := ⟨m₀, 1⟩
    let S₀ := trivialConnectedSpinorStructure (M := M) ρ
    let φ := spinorStructuresEquivHom hρ p₀ S₀
      (Quotient.mk (ConnectedSpinorStructure.equivSetoid ρ (Bundle.Trivial M G)) S')
    (IsRealisable m₀ φ ↔ IsTrivialPrincipalBundle Gtilde S'.Q) ∧
      (∀ (ζ : C(M, G)) (hζ : ζ m₀ = 1), FundamentalGroup.mapOfEq ζ hζ = φ →
        ∃ a : PrincipalBundleEquiv Gtilde (Bundle.Trivial M Gtilde) S'.Q,
          ∀ q, S'.uTotal (a.toHomeomorph q) =
            (twistedTrivialSpinorStructure ρ ζ).uTotal q) := by
  intro p₀ S₀ φ
  have : Nonempty (TotalSpace Gtilde S'.Q) := S'.pathConnected.nonempty
  obtain ⟨q', hq'⟩ := isCoveringMap_surjective (S'.isCoveringMap_uTotal hρ) p₀
  have hpart2 : ∀ (ζ : C(M, G)) (hζ : ζ m₀ = 1), FundamentalGroup.mapOfEq ζ hζ = φ →
      ∃ a : PrincipalBundleEquiv Gtilde (Bundle.Trivial M Gtilde) S'.Q,
        ∀ q, S'.uTotal (a.toHomeomorph q) = (twistedTrivialSpinorStructure ρ ζ).uTotal q :=
    fun ζ hζ hζφ ↦ exists_bundleEquiv_of_realises hρ m₀ S' hq' ζ hζ hζφ
  refine ⟨⟨?_, fun ⟨a⟩ ↦ isRealisable_classifyingHom_of_trivial hρ m₀ S' hq' a⟩, hpart2⟩
  rintro ⟨ζ, hζ, hζφ⟩
  obtain ⟨a, -⟩ := hpart2 ζ hζ hζφ
  exact ⟨a⟩

end Proposition10_3

/-! ### Subsection 10.1: the Conjecture, and realisations with values in the centre -/

section ConjectureAndCenter

universe u

/-- **Conjecture (Subsection 10.1)**: let `M` be a Hausdorff `σ`-compact finite-dimensional
smooth manifold, `G` a connected finite-dimensional real Lie group with simply connected
covering Lie group `ρ : G̃ → G`, `P → M` a principal `G`-bundle, `S₀` a connected spinor
structure on `P`, and `S'` the connected spinor structure corresponding to
`φ : π₁(M) → π₁(G, 1)` relative to `S₀` under the Classification Theorem
(`spinorStructuresEquivHom`). The thesis conjectures that the spinor bundles of `S₀` and `S'`
are equivalent as principal `G̃`-bundles if and only if `φ` is realisable.

This is a `Prop`, stated but not proved. Proposition 10.3 is the case of a trivial bundle `P`
and the trivial spinor structure `S₀`, and `realisable_center_bundleEquiv` proves one direction
when the realising map takes values in the centre of `G`. -/
def SpinorBundleTrivialityConjecture : Prop :=
  ∀ {M G Gtilde : Type}
    {EM : Type} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
    {HM : Type} [TopologicalSpace HM] (IM : ModelWithCorners ℝ EM HM)
    [TopologicalSpace M] [T2Space M] [SigmaCompactSpace M]
    [ChartedSpace HM M] [IsManifold IM ∞ M]
    {EG : Type} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [FiniteDimensional ℝ EG]
    {HG : Type} [TopologicalSpace HG] (IG : ModelWithCorners ℝ EG HG)
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [ChartedSpace HG G] [LieGroup IG ∞ G]
    [PathConnectedSpace G]
    {EGtilde : Type} [NormedAddCommGroup EGtilde] [NormedSpace ℝ EGtilde]
    [FiniteDimensional ℝ EGtilde]
    {HGtilde : Type} [TopologicalSpace HGtilde] (IGtilde : ModelWithCorners ℝ EGtilde HGtilde)
    [Group Gtilde] [TopologicalSpace Gtilde] [IsTopologicalGroup Gtilde]
    [ChartedSpace HGtilde Gtilde]
    [LieGroup IGtilde ∞ Gtilde] [SimplyConnectedSpace Gtilde]
    [LocallyPathConnectedSpace Gtilde]
    {ρ : Gtilde →ₜ* G} (hρ : IsCoveringMap ρ)
    {P : M → Type} [TopologicalSpace (TotalSpace G P)] [∀ m, TopologicalSpace (P m)]
    [FiberBundle G P] [∀ m, MulAction Gᵐᵒᵖ (P m)] [PrincipalBundle G P]
    [PathConnectedSpace (TotalSpace G P)] [LocallyPathConnectedSpace (TotalSpace G P)]
    [SemilocallySimplyConnectedSpace (TotalSpace G P)]
    (p₀ : TotalSpace G P) (S₀ S' : ConnectedSpinorStructure ρ P),
    Nonempty (PrincipalBundleEquiv Gtilde S₀.Q S'.Q) ↔
      IsRealisable p₀.proj
        (spinorStructuresEquivHom hρ p₀ S₀
          (Quotient.mk (ConnectedSpinorStructure.equivSetoid ρ P) S'))

/-- Twisting a spinor structure `u₀ : Q → P` by a map `ζ : M → G` with values in the centre of
`G` gives the spinor structure `q ↦ u₀(q) · ζ(π(q))` on the same principal `G̃`-bundle `Q`
(remark following the Conjecture in Subsection 10.1). Centrality of `ζ` is what makes the new
map equivariant. -/
@[expose] def twistSpinorStructureByCenter {M G Gtilde : Type*} [TopologicalSpace M]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group Gtilde] [TopologicalSpace Gtilde] {ρ : Gtilde →ₜ* G}
    {P : M → Type*} [TopologicalSpace (TotalSpace G P)] [∀ m, TopologicalSpace (P m)]
    [FiberBundle G P] [∀ m, MulAction Gᵐᵒᵖ (P m)] [PrincipalBundle G P]
    (S₀ : SpinorStructure ρ P) (ζ : C(M, G)) (hZ : ∀ m, ζ m ∈ Subgroup.center G) :
    SpinorStructure ρ P where
  Q := S₀.Q
  topTotal := S₀.topTotal
  topFiber := S₀.topFiber
  fiberBundle := S₀.fiberBundle
  mulAction := S₀.mulAction
  principalBundle := S₀.principalBundle
  u m q := op (ζ m) • S₀.u m q
  continuous_u :=
    Continuous.totalSpaceMk_smul (f := fun q : TotalSpace Gtilde S₀.Q ↦ q.proj)
      S₀.continuous_uTotal (ζ.continuous.comp (FiberBundle.continuous_proj Gtilde S₀.Q))
  equivariant m q g := by
    rw [S₀.equivariant m q g, ← mul_smul, ← mul_smul, ← op_mul, ← op_mul]
    have hcomm : ρ g * ζ m = ζ m * ρ g := Subgroup.mem_center_iff.mp (hZ m) (ρ g)
    rw [hcomm]

variable {M G Gtilde : Type u} [TopologicalSpace M]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group Gtilde] [TopologicalSpace Gtilde] {ρ : Gtilde →ₜ* G}
  {P : M → Type u} [TopologicalSpace (TotalSpace G P)] [∀ m, TopologicalSpace (P m)]
  [FiberBundle G P] [∀ m, MulAction Gᵐᵒᵖ (P m)] [PrincipalBundle G P]

/-- The twisted spinor structure has the same value as `u₀` over a point where `ζ = 1`. -/
private lemma twistSpinorStructureByCenter_uTotal_eq (S₀ : SpinorStructure ρ P) (ζ : C(M, G))
    (hZ : ∀ m, ζ m ∈ Subgroup.center G) {p₀ : TotalSpace G P} (hζ : ζ p₀.proj = 1)
    {q₀ : TotalSpace Gtilde S₀.Q} (hq₀ : S₀.uTotal q₀ = p₀) :
    (twistSpinorStructureByCenter S₀ ζ hZ).uTotal q₀ = p₀ := by
  have hproj : (projMap Gtilde S₀.Q) q₀ = p₀.proj := congrArg TotalSpace.proj hq₀
  -- The twisted map is `q ↦ u₀(q) · ζ(π(q))`.
  change op (ζ ((projMap Gtilde S₀.Q) q₀)) • S₀.uTotal q₀ = p₀
  rw [hq₀, hproj, hζ, op_one, one_smul]

/-- **The twist by `ζ` on `π₁`.** For a loop `γ` in `Q`, the loop `t ↦ u₀(γ(t)) · ζ(π(γ(t)))`
is the diagonal of the square `(s, t) ↦ u₀(γ(s)) · ζ(π(γ(t)))`, so that
`u_ζ* β = u₀_* β · i_*(ζ_* (π_{Q*} β))`. -/
private lemma twistSpinorStructureByCenter_uStar (S₀ : SpinorStructure ρ P) (ζ : C(M, G))
    (hZ : ∀ m, ζ m ∈ Subgroup.center G) {p₀ : TotalSpace G P} (hζ : ζ p₀.proj = 1)
    {q₀ : TotalSpace Gtilde S₀.Q} (hq₀ : S₀.uTotal q₀ = p₀)
    (β : π₁(TotalSpace Gtilde S₀.Q, q₀)) :
    (twistSpinorStructureByCenter S₀ ζ hZ).uStar
        (twistSpinorStructureByCenter_uTotal_eq S₀ ζ hZ hζ hq₀) β =
      S₀.uStar hq₀ β *
        fibreInclusionStar p₀
          (FundamentalGroup.mapOfEq ζ hζ
            (projStar Gtilde S₀.Q (projMap_eq_of_uTotal_eq S₀ hq₀) β)) := by
  let Sζ := twistSpinorStructureByCenter S₀ ζ hZ
  have hq₀ζ : Sζ.uTotal q₀ = p₀ := twistSpinorStructureByCenter_uTotal_eq S₀ ζ hZ hζ hq₀
  have hζq₀ : (1 : G) = ζ ((projMap Gtilde S₀.Q) q₀) :=
    ((congrArg ζ (congrArg TotalSpace.proj hq₀)).trans hζ).symm
  obtain ⟨γ, rfl⟩ := exists_loop_rep β
  refine (FundamentalGroup.mapOfEq_apply
    (⟨Sζ.uTotal, Sζ.continuous_uTotal⟩ : C(TotalSpace Gtilde S₀.Q, TotalSpace G P))
    hq₀ζ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))).trans ?_
  rw [FundamentalGroup.mapOfEq_apply, FundamentalGroup.mapOfEq_apply,
    FundamentalGroup.mapOfEq_apply, FundamentalGroup.mapOfEq_apply]
  let αP : Path p₀ p₀ := (γ.map S₀.continuous_uTotal).cast hq₀.symm hq₀.symm
  let αG : Path (1 : G) 1 :=
    ((γ.map (FiberBundle.continuous_proj Gtilde S₀.Q)).map ζ.continuous).cast hζq₀ hζq₀
  let F : C(I × I, TotalSpace G P) :=
    { toFun := fun st ↦ op (αG st.snd) • αP st.fst
      continuous_toFun := Continuous.totalSpaceMk_smul
        (f := fun st : I × I ↦ (αP st.fst).proj)
        (αP.continuous.comp continuous_fst) (αG.continuous.comp continuous_snd) }
  have ha : ∀ t, F (0, t) = ((αG.map (fibreInclusion p₀).continuous).cast
      (fibreInclusion_one p₀).symm (fibreInclusion_one p₀).symm) t := fun t ↦
    congrArg (op (αG t) • ·) αP.source
  have hb : ∀ t, F (t, 1) = αP t := fun t ↦ by
    -- On the top edge `F(t, 1) = αP(t) · αG(1)` and `αG(1) = 1`.
    change op (αG 1) • αP t = αP t
    rw [αG.target, op_one, one_smul]
  have hdiag := quotient_mk_diag_eq_trans F _ αP
    ((γ.map Sζ.continuous_uTotal).cast hq₀ζ.symm hq₀ζ.symm) ha hb fun _ ↦ rfl
  exact CategoryTheory.End.ext hdiag

/-- **Remark following the Conjecture (Subsection 10.1)**: if `φ : π₁(M) → π₁(G, 1)` is
realised by a map `ζ : M → G` with values in the centre of `G`, then the spinor structure `S'`
corresponding to `φ` relative to `S₀` has spinor bundle equivalent to that of `S₀` as a
principal `G̃`-bundle.

The twist of `S₀` by `ζ` (`twistSpinorStructureByCenter`) has the same spinor bundle as `S₀`,
and its subgroup of `π₁(P, p₀)` is contained in that of `S'`, hence equal to it. -/
theorem realisable_center_bundleEquiv
    {M G Gtilde : Type u} [TopologicalSpace M]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [PathConnectedSpace G]
    [Group Gtilde] [TopologicalSpace Gtilde] [IsTopologicalGroup Gtilde]
    [SimplyConnectedSpace Gtilde] [LocallyPathConnectedSpace Gtilde]
    {ρ : Gtilde →ₜ* G} (hρ : IsCoveringMap ρ)
    {P : M → Type u} [TopologicalSpace (TotalSpace G P)] [∀ m, TopologicalSpace (P m)]
    [FiberBundle G P] [∀ m, MulAction Gᵐᵒᵖ (P m)] [PrincipalBundle G P]
    [PathConnectedSpace (TotalSpace G P)] [LocallyPathConnectedSpace (TotalSpace G P)]
    [SemilocallySimplyConnectedSpace (TotalSpace G P)]
    (p₀ : TotalSpace G P) (S₀ S' : ConnectedSpinorStructure ρ P)
    (ζ : C(M, G)) (hζ : ζ p₀.proj = 1) (hZ : ∀ m, ζ m ∈ Subgroup.center G)
    (hφ : FundamentalGroup.mapOfEq ζ hζ =
      spinorStructuresEquivHom hρ p₀ S₀
        (Quotient.mk (ConnectedSpinorStructure.equivSetoid ρ P) S')) :
    Nonempty
      (PrincipalBundleEquiv Gtilde S₀.Q S'.Q) := by
  let Sζ : SpinorStructure ρ P := twistSpinorStructureByCenter S₀.toSpinorStructure ζ hZ
  have : PathConnectedSpace (TotalSpace Gtilde Sζ.Q) := S₀.pathConnected
  have : LocallyPathConnectedSpace (TotalSpace Gtilde Sζ.Q) := S₀.locallyPathConnected
  have : Nonempty (TotalSpace Gtilde S₀.Q) := S₀.pathConnected.nonempty
  have : Nonempty (TotalSpace Gtilde S'.Q) := S'.pathConnected.nonempty
  obtain ⟨q₀, hq₀⟩ := isCoveringMap_surjective (S₀.isCoveringMap_uTotal hρ) p₀
  obtain ⟨q', hq'⟩ := isCoveringMap_surjective (S'.isCoveringMap_uTotal hρ) p₀
  have hq₀ζ : Sζ.uTotal q₀ = p₀ :=
    twistSpinorStructureByCenter_uTotal_eq S₀.toSpinorStructure ζ hZ hζ hq₀
  have hle : (Sζ.uStar hq₀ζ).range ≤ (S'.uStar hq').range := by
    rintro _ ⟨β, rfl⟩
    let β₀ : π₁(TotalSpace Gtilde S₀.Q, q₀) := β
    have hmem := spinorStructuresEquivHom_mul_mem_range hρ p₀ S₀ S' q₀ hq₀ q' hq' _ ⟨β₀, rfl⟩
    rw [projStar_uStar S₀.toSpinorStructure hq₀ β₀, ← hφ,
      ← twistSpinorStructureByCenter_uStar S₀.toSpinorStructure ζ hZ hζ hq₀ β₀] at hmem
    exact hmem
  obtain ⟨e⟩ := equiv_of_range_uStar_le hρ Sζ S'.toSpinorStructure hq₀ζ hq' hle
  exact ⟨e.toPrincipalBundleEquiv⟩

end ConjectureAndCenter

end Papers.arxiv_math_ph_0106007
