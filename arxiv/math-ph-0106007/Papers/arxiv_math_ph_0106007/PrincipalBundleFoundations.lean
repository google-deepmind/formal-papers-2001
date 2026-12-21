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

public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import Mathlib.Topology.FiberBundle.Basic
public import Mathlib.Topology.FiberBundle.Constructions
public import Mathlib.Topology.Compactness.Paracompact
public import TauCeti.Topology.FiberBundle.Associated.Basic
public import TauCeti.Topology.FiberBundle.Associated.Principal
public import TauCeti.Topology.FiberBundle.Principal.Basic
public import TauCeti.Topology.FiberBundle.Prod
public import TauCeti.Topology.VectorBundle.Associated.Basic

import Mathlib.Topology.Compactness.LocallyCompact

/-!
# Principal fibre bundles: local sections, products, reductions

This module collects the general facts about principal fibre bundles used in
`arXiv:math-ph/0106007v2`, in the topological category, on top of `TauCeti.PrincipalBundle`
(which plays the role of Definition 1.1) and `TauCeti.AssociatedBundle`.

* **Lemma 1.2** (`localSectionEquivTrivialization`): over an open set `U ⊆ M`, local sections
  `σ : U → P` correspond one to one to local trivialisations `φ : U × G → π⁻¹(U)` compatible
  with the `G` action, by `φ(m, g) = σ(m) g` and `σ(m) = φ(m, e)`.
* **Product bundle (Definition in Subsection 2.5)** (`instPrincipalBundleProd`,
  `prodBundle_action_free`, `prodBundle_action_transitive`): for principal bundles `P` and `Q`
  over the same base `M`, with groups `G` and `H`, the fibre product `P ×_M Q` (Mathlib's
  `P ×ᵇ Q`) is a principal `G × H` bundle under `(p, q)(g, h) = (p g, q h)`.
* **Reduction (Definition in Subsection 4.2)** (`PrincipalReduction`,
  `PrincipalReduction.injective_fiber`): a reduction of a `G` bundle to an `H` bundle is a
  bundle map `r` with `r(p h) = r(p) h`; it is injective.
* **Proposition 4.2** (`associatedBundleReductionHomeomorph`,
  `associatedBundleReductionLinearEquiv`): for a reduction `r : P → Q`, the map
  `[p, v] ↦ [r(p), v]` is an isomorphism of the associated vector bundles
  `P ×_H V → Q ×_G V`.
* **Lemma C.2** (`exists_locallyFinite_relativelyCompact_trivializing_cover`): a bundle over a
  paracompact base has a locally finite open cover by relatively compact trivialising sets.

The thesis states the reduction and Proposition 4.2 for a subgroup `H ≤ G`. Here the subgroup
inclusion is replaced by an arbitrary continuous homomorphism `ι : H →ₜ* G`, so that the same
definition also serves for the lifted reductions of Section 8.
-/

public section

noncomputable section

open Bundle MulOpposite Set Topology
open TauCeti TauCeti.PrincipalBundle

namespace Papers.arxiv_math_ph_0106007

/-! ### Lemma 1.2: local sections and compatible local trivialisations -/

/-- A continuous local section `σ : U → P` of a bundle `P → M` over a set `U ⊆ M`. -/
@[ext]
structure LocalSection (G : Type*) {M : Type*} [TopologicalSpace M] (P : M → Type*)
    [TopologicalSpace (TotalSpace G P)] (U : Set M) where
  /-- The point `σ(m)` of the fibre over each `m ∈ U`. -/
  toFun : ∀ m : U, P m.val
  /-- Continuity of `σ` as a map `U → P` into the total space. -/
  continuous_toFun : Continuous fun m : U ↦ TotalSpace.mk' G m.val (toFun m)

/-- A local trivialisation `φ : U × G → π⁻¹(U)` over `U ⊆ M` compatible with the `G` action, as
in part 4 of Definition 1.1: `π(φ(m, g)) = m` and `φ(m, g h) = φ(m, g) h`. -/
@[ext]
structure EquivariantLocalTriv (G : Type*) {M : Type*} [Group G] [TopologicalSpace G]
    [TopologicalSpace M] (P : M → Type*) [TopologicalSpace (TotalSpace G P)]
    [∀ m, MulAction Gᵐᵒᵖ (P m)] (U : Set M) where
  /-- The trivialising homeomorphism `φ : U × G ≃ₜ π⁻¹(U)`. -/
  toHomeomorph : (U × G) ≃ₜ {p : TotalSpace G P // p.proj ∈ U}
  /-- `φ` covers the identity of `U`: `π(φ(m, g)) = m`. -/
  proj_eq : ∀ (m : U) (g : G), (toHomeomorph (m, g)).val.proj = m.val
  /-- `φ` is compatible with the right action: `φ(m, g h) = φ(m, g) h`. -/
  equivariant : ∀ (m : U) (g h : G),
    (toHomeomorph (m, g * h)).val = op h • (toHomeomorph (m, g)).val

section LocalSections

variable {M G : Type*} [TopologicalSpace M] [Group G] [TopologicalSpace G] {P : M → Type*}
  [TopologicalSpace (TotalSpace G P)] {U : Set M}

/-- The local section `m ↦ φ(m, e)` defined by a local trivialisation `φ` (first half of the
proof of Lemma 1.2). -/
def EquivariantLocalTriv.toLocalSection [∀ m, MulAction Gᵐᵒᵖ (P m)]
    (φ : EquivariantLocalTriv G P U) : LocalSection G P U where
  toFun m := cast (congrArg P (φ.proj_eq m 1)) (φ.toHomeomorph (m, 1)).val.snd
  continuous_toFun :=
    (continuous_subtype_val.comp
      (φ.toHomeomorph.continuous.comp (continuous_id.prodMk continuous_const))).congr
      fun m ↦ (TotalSpace.mk_cast (φ.proj_eq m 1) _).symm

/-- As a point of the total space, `φ.toLocalSection m` is `φ(m, e)`. -/
theorem EquivariantLocalTriv.mk_toLocalSection [∀ m, MulAction Gᵐᵒᵖ (P m)]
    (φ : EquivariantLocalTriv G P U) (m : U) :
    TotalSpace.mk' G m.val (φ.toLocalSection.toFun m) = (φ.toHomeomorph (m, 1)).val :=
  TotalSpace.mk_cast (φ.proj_eq m 1) _

variable [∀ m, TopologicalSpace (P m)] [FiberBundle G P]

/-- Extend a local section on `U` to a choice of a point in every fibre, by picking an
arbitrary point outside `U`. Only its restriction to `U` matters. -/
private def LocalSection.extendGlobal (σ : LocalSection G P U) (m : M) : P m :=
  open Classical in
  if hm : m ∈ U then σ.toFun ⟨m, hm⟩ else (FiberBundle.homeomorphAt G P m).symm 1

private theorem LocalSection.extendGlobal_of_mem (σ : LocalSection G P U) {m : M}
    (hm : m ∈ U) : σ.extendGlobal m = σ.toFun ⟨m, hm⟩ := by
  classical
  exact dite_eq_left hm

private theorem LocalSection.continuousOn_extendGlobal (σ : LocalSection G P U) :
    ContinuousOn (fun m : M ↦ TotalSpace.mk' G m (σ.extendGlobal m)) U := by
  rw [continuousOn_iff_continuous_domRestrict]
  refine σ.continuous_toFun.congr fun m ↦ ?_
  exact congrArg (TotalSpace.mk' G m.val) (σ.extendGlobal_of_mem m.property).symm

variable [IsTopologicalGroup G] [∀ m, MulAction Gᵐᵒᵖ (P m)] [PrincipalBundle G P]

/-- The `Trivialization` with base set `U` defined by a local section `σ` on an open set `U`,
namely the inverse of `(m, g) ↦ σ(m) g`. -/
def LocalSection.toTrivialization (hU : IsOpen U) (σ : LocalSection G P U) :
    Trivialization G (π G P) :=
  trivializationOfSection σ.extendGlobal hU σ.continuousOn_extendGlobal

/-- The trivialisation defined by a local section is compatible with the `G` action. -/
theorem LocalSection.isEquivariant_toTrivialization (hU : IsOpen U) (σ : LocalSection G P U) :
    (σ.toTrivialization hU).IsEquivariant :=
  isEquivariant_trivializationOfSection σ.extendGlobal hU σ.continuousOn_extendGlobal

/-- The homeomorphism `U × G ≃ₜ π⁻¹(U)`, `(m, g) ↦ σ(m) g`, defined by a local section `σ` on an
open set `U`: the inverse of `σ.toTrivialization hU`, with its source and target rewritten. -/
private def LocalSection.homeomorph (hU : IsOpen U) (σ : LocalSection G P U) :
    (U × G) ≃ₜ {p : TotalSpace G P // p.proj ∈ U} :=
  let e := σ.toTrivialization hU
  have hbase : e.baseSet = U := baseSet_trivializationOfSection σ.extendGlobal hU _
  have htarget : e.target = U ×ˢ (univ : Set G) := by rw [e.target_eq, hbase]
  have hsource : e.source = {p : TotalSpace G P | p.proj ∈ U} := by
    rw [e.source_eq, hbase]; rfl
  let targetEquiv : (U × G) ≃ₜ e.target :=
    { toFun := fun x ↦ ⟨(x.fst.val, x.snd), htarget.symm ▸ ⟨x.fst.property, mem_univ _⟩⟩
      invFun := fun y ↦ (⟨y.val.fst, (htarget.subset y.property).left⟩, y.val.snd)
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      continuous_toFun := Continuous.subtype_mk
        ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd) _
      continuous_invFun :=
        (Continuous.subtype_mk (continuous_fst.comp continuous_subtype_val) _).prodMk
          (continuous_snd.comp continuous_subtype_val) }
  targetEquiv.trans
    (e.toOpenPartialHomeomorph.toHomeomorphSourceTarget.symm.trans (Homeomorph.setCongr hsource))

private theorem LocalSection.homeomorph_apply (hU : IsOpen U) (σ : LocalSection G P U)
    (m : U) (g : G) :
    (σ.homeomorph hU (m, g)).val = TotalSpace.mk' G m.val (op g • σ.toFun m) := by
  have h1 : (σ.homeomorph hU (m, g)).val =
      (σ.toTrivialization hU).toOpenPartialHomeomorph.symm (m.val, g) := rfl
  rw [h1]
  dsimp only [LocalSection.toTrivialization]
  rw [trivializationOfSection_symm_apply, σ.extendGlobal_of_mem m.property]

/-- The local trivialisation `φ(m, g) = σ(m) g` defined by a local section `σ` (second half of
the proof of Lemma 1.2). -/
private def LocalSection.toEquivariantLocalTriv (hU : IsOpen U) (σ : LocalSection G P U) :
    EquivariantLocalTriv G P U where
  toHomeomorph := σ.homeomorph hU
  proj_eq m g := by rw [σ.homeomorph_apply hU m g]
  equivariant m g h := by
    rw [σ.homeomorph_apply hU m (g * h), σ.homeomorph_apply hU m g, op_mul, mul_smul]
    rfl

variable (P) in
/-- **Lemma 1.2**: for a principal `G` bundle `P → M` and an open set `U ⊆ M`, there is a one to
one correspondence between local sections `σ : U → P` and local trivialisations
`φ : U × G → π⁻¹(U)` compatible with the `G` action. A section `σ` gives `φ(m, g) = σ(m) g`,
and a trivialisation `φ` gives `σ(m) = φ(m, e)`. -/
def localSectionEquivTrivialization (hU : IsOpen U) :
    LocalSection G P U ≃ EquivariantLocalTriv G P U where
  toFun σ := σ.toEquivariantLocalTriv hU
  invFun φ := φ.toLocalSection
  left_inv σ := by
    ext m
    -- Both sides are the point `σ(m) e = σ(m)` of the fibre over `m`.
    have h : TotalSpace.mk' G m.val ((σ.toEquivariantLocalTriv hU).toLocalSection.toFun m) =
        TotalSpace.mk' G m.val (op (1 : G) • σ.toFun m) :=
      ((σ.toEquivariantLocalTriv hU).mk_toLocalSection m).trans (σ.homeomorph_apply hU m 1)
    simpa only [TotalSpace.mk_inj, op_one, one_smul] using h
  right_inv φ := by
    apply EquivariantLocalTriv.ext
    apply Homeomorph.ext
    rintro ⟨m, g⟩
    apply Subtype.ext
    -- Both sides are `φ(m, e) g = φ(m, g)`.
    have hφ : (φ.toHomeomorph (m, g)).val = op g • (φ.toHomeomorph (m, 1)).val := by
      simpa only [one_mul] using φ.equivariant m 1 g
    exact (φ.toLocalSection.homeomorph_apply hU m g).trans
      ((congrArg (op g • ·) (φ.mk_toLocalSection m)).trans hφ.symm)

variable (P) in
/-- The trivialisation attached to `σ` by Lemma 1.2 is `φ(m, g) = σ(m) g`. -/
@[simp]
theorem localSectionEquivTrivialization_apply (hU : IsOpen U) (σ : LocalSection G P U)
    (m : U) (g : G) :
    ((localSectionEquivTrivialization P hU σ).toHomeomorph (m, g)).val =
      TotalSpace.mk' G m.val (op g • σ.toFun m) :=
  σ.homeomorph_apply hU m g

variable (P) in
/-- The section attached to `φ` by Lemma 1.2 is `σ(m) = φ(m, e)`. -/
@[simp]
theorem localSectionEquivTrivialization_symm_apply (hU : IsOpen U)
    (φ : EquivariantLocalTriv G P U) (m : U) :
    TotalSpace.mk' G m.val (((localSectionEquivTrivialization P hU).symm φ).toFun m) =
      (φ.toHomeomorph (m, 1)).val :=
  φ.mk_toLocalSection m

end LocalSections

/-! ### Subsection 2.5: the product of two principal bundles over a common base -/

/-- The right action of `G × H` on the fibres of `P ×ᵇ Q`: `(p, q)(g, h) = (p g, q h)`. It is
scoped so as not to put a global instance on `Bundle.Prod`. -/
scoped instance instMulActionProd {M G H : Type*} [Group G] [Group H]
    (P Q : M → Type*) [∀ m, MulAction Gᵐᵒᵖ (P m)] [∀ m, MulAction Hᵐᵒᵖ (Q m)] (m : M) :
    MulAction (G × H)ᵐᵒᵖ ((P ×ᵇ Q) m) where
  smul gh pq := (op gh.unop.fst • pq.fst, op gh.unop.snd • pq.snd)
  one_smul pq := Prod.ext (one_smul Gᵐᵒᵖ pq.fst) (one_smul Hᵐᵒᵖ pq.snd)
  mul_smul a b pq :=
    Prod.ext (mul_smul (op a.unop.fst) (op b.unop.fst) pq.fst)
      (mul_smul (op a.unop.snd) (op b.unop.snd) pq.snd)

section ProductBundle

variable {M G H : Type*} [TopologicalSpace M]
  [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H] {P Q : M → Type*}
  [TopologicalSpace (TotalSpace G P)] [∀ m, TopologicalSpace (P m)] [FiberBundle G P]
  [TopologicalSpace (TotalSpace H Q)] [∀ m, TopologicalSpace (Q m)] [FiberBundle H Q]

/-- The inverse of `prodPrincipalTriv e₁ e₂`: over the common base set it sends `(m, g, h)` to
`(e₁⁻¹(m, g), e₂⁻¹(m, h))`, and elsewhere it takes an arbitrary value. -/
private def prodPrincipalTrivInv (e₁ : Trivialization G (π G P)) (e₂ : Trivialization H (π H Q))
    (x : M × G × H) : TotalSpace (G × H) (P ×ᵇ Q) :=
  open Classical in
  if hx : x.fst ∈ e₁.baseSet ∩ e₂.baseSet then
    ⟨x.fst,
      cast (congrArg P (e₁.proj_symm_apply' hx.left))
        (e₁.toOpenPartialHomeomorph.symm (x.fst, x.snd.fst)).snd,
      cast (congrArg Q (e₂.proj_symm_apply' hx.right))
        (e₂.toOpenPartialHomeomorph.symm (x.fst, x.snd.snd)).snd⟩
  else
    ⟨x.fst, (FiberBundle.homeomorphAt G P x.fst).symm 1,
      (FiberBundle.homeomorphAt H Q x.fst).symm 1⟩

omit [Group G] [FiberBundle G P] [∀ m, TopologicalSpace (P m)] in
/-- A trivialisation recovers the fibre component of a point from its coordinates. -/
private theorem cast_symm_apply_snd (e : Trivialization G (π G P)) {m : M} (p : P m)
    (hm : m ∈ e.baseSet) :
    cast (congrArg P (e.proj_symm_apply' hm))
      (e.toOpenPartialHomeomorph.symm (m, (e ⟨m, p⟩).snd)).snd = p :=
  TotalSpace.mk_inj.mp ((TotalSpace.mk_cast (F := G) (e.proj_symm_apply' hm) _).trans
    (e.symm_apply_mk_proj (x := ⟨m, p⟩) (e.mem_source.mpr hm)))

private theorem prodPrincipalTriv_left_inv
    (e₁ : Trivialization G (π G P)) (e₂ : Trivialization H (π H Q))
    {x : TotalSpace (G × H) (P ×ᵇ Q)} (hx : x.proj ∈ e₁.baseSet ∩ e₂.baseSet) :
    prodPrincipalTrivInv e₁ e₂
      (x.proj, (e₁ ⟨x.proj, x.snd.fst⟩).snd, (e₂ ⟨x.proj, x.snd.snd⟩).snd) = x := by
  classical
  unfold prodPrincipalTrivInv
  rw [dite_eq_left hx]
  exact TotalSpace.ext rfl (heq_of_eq (Prod.ext (cast_symm_apply_snd e₁ x.snd.fst hx.left)
    (cast_symm_apply_snd e₂ x.snd.snd hx.right)))

private theorem prodPrincipalTriv_right_inv
    (e₁ : Trivialization G (π G P)) (e₂ : Trivialization H (π H Q))
    {x : M × G × H} (hx : x ∈ (e₁.baseSet ∩ e₂.baseSet) ×ˢ univ) :
    let p := prodPrincipalTrivInv e₁ e₂ x
    (p.proj, (e₁ ⟨p.proj, p.snd.fst⟩).snd, (e₂ ⟨p.proj, p.snd.snd⟩).snd) = x := by
  classical
  obtain ⟨m, g, h⟩ := x
  have hm : m ∈ e₁.baseSet ∩ e₂.baseSet := hx.left
  dsimp only [prodPrincipalTrivInv]
  rw [dite_eq_left hm]
  dsimp only
  have h1 : (⟨m, cast (congrArg P (e₁.proj_symm_apply' hm.left))
        (e₁.toOpenPartialHomeomorph.symm (m, g)).snd⟩ : TotalSpace G P) =
      e₁.toOpenPartialHomeomorph.symm (m, g) :=
    TotalSpace.mk_cast (e₁.proj_symm_apply' hm.left) _
  have h2 : (⟨m, cast (congrArg Q (e₂.proj_symm_apply' hm.right))
        (e₂.toOpenPartialHomeomorph.symm (m, h)).snd⟩ : TotalSpace H Q) =
      e₂.toOpenPartialHomeomorph.symm (m, h) :=
    TotalSpace.mk_cast (e₂.proj_symm_apply' hm.right) _
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · dsimp only; rw [h1, e₁.apply_symm_apply' hm.left]
  · dsimp only; rw [h2, e₂.apply_symm_apply' hm.right]

private theorem prodPrincipalTriv_continuousOn_invFun
    (e₁ : Trivialization G (π G P)) (e₂ : Trivialization H (π H Q)) :
    ContinuousOn (prodPrincipalTrivInv e₁ e₂) ((e₁.baseSet ∩ e₂.baseSet) ×ˢ univ) := by
  classical
  rw [(FiberBundle.Prod.isInducing_diag G P H Q).continuousOn_iff]
  have h1 : ContinuousOn
      (fun x : M × G × H ↦ e₁.toOpenPartialHomeomorph.symm (x.fst, x.snd.fst))
      ((e₁.baseSet ∩ e₂.baseSet) ×ˢ univ) :=
    e₁.toOpenPartialHomeomorph.continuousOn_symm.comp
      (continuous_fst.prodMk (continuous_fst.comp continuous_snd)).continuousOn
      fun x hx ↦ e₁.mem_target.mpr hx.left.left
  have h2 : ContinuousOn
      (fun x : M × G × H ↦ e₂.toOpenPartialHomeomorph.symm (x.fst, x.snd.snd))
      ((e₁.baseSet ∩ e₂.baseSet) ×ˢ univ) :=
    e₂.toOpenPartialHomeomorph.continuousOn_symm.comp
      (continuous_fst.prodMk (continuous_snd.comp continuous_snd)).continuousOn
      fun x hx ↦ e₂.mem_target.mpr hx.left.right
  refine (h1.prodMk h2).congr fun x hx ↦ ?_
  dsimp only [Function.comp_def, prodPrincipalTrivInv]
  rw [dite_eq_left hx.left]
  exact Prod.ext (TotalSpace.mk_cast (e₁.proj_symm_apply' hx.left.left) _)
    (TotalSpace.mk_cast (e₂.proj_symm_apply' hx.left.right) _)

omit [Group G] [Group H] [∀ m, TopologicalSpace (Q m)] [FiberBundle H Q] in
private theorem prodPrincipalTriv_continuousOn_toFun
    (e₁ : Trivialization G (π G P)) (e₂ : Trivialization H (π H Q)) :
    ContinuousOn
      (fun p : TotalSpace (G × H) (P ×ᵇ Q) ↦
        (p.proj, (e₁ ⟨p.proj, p.snd.fst⟩).snd, (e₂ ⟨p.proj, p.snd.snd⟩).snd))
      (π (G × H) (P ×ᵇ Q) ⁻¹' (e₁.baseSet ∩ e₂.baseSet)) := by
  have hfst : Continuous fun p : TotalSpace (G × H) (P ×ᵇ Q) ↦
      (⟨p.proj, p.snd.fst⟩ : TotalSpace G P) :=
    FiberBundle.Prod.continuous_totalSpaceFst
  have hsnd : Continuous fun p : TotalSpace (G × H) (P ×ᵇ Q) ↦
      (⟨p.proj, p.snd.snd⟩ : TotalSpace H Q) :=
    FiberBundle.Prod.continuous_totalSpaceSnd
  have hproj : Continuous fun p : TotalSpace (G × H) (P ×ᵇ Q) ↦ p.proj :=
    (FiberBundle.continuous_proj G P).comp hfst
  have hc1 : ContinuousOn (fun p : TotalSpace (G × H) (P ×ᵇ Q) ↦ (e₁ ⟨p.proj, p.snd.fst⟩).snd)
      (π (G × H) (P ×ᵇ Q) ⁻¹' (e₁.baseSet ∩ e₂.baseSet)) :=
    continuous_snd.comp_continuousOn <| e₁.continuousOn.comp hfst.continuousOn fun p hp ↦
      e₁.mem_source.mpr hp.left
  have hc2 : ContinuousOn (fun p : TotalSpace (G × H) (P ×ᵇ Q) ↦ (e₂ ⟨p.proj, p.snd.snd⟩).snd)
      (π (G × H) (P ×ᵇ Q) ⁻¹' (e₁.baseSet ∩ e₂.baseSet)) :=
    continuous_snd.comp_continuousOn <| e₂.continuousOn.comp hsnd.continuousOn fun p hp ↦
      e₂.mem_source.mpr hp.right
  exact hproj.continuousOn.prodMk (hc1.prodMk hc2)

/-- The product of a trivialisation `e₁` of `P` and a trivialisation `e₂` of `Q`, as a
trivialisation of `P ×ᵇ Q` with fibre `G × H` over the intersection of their base sets:
`(p, q) ↦ (m, e₁(p), e₂(q))`. Mathlib's `Trivialization.prod` cannot be used because it needs
a `Zero` on the fibres. -/
def prodPrincipalTriv (e₁ : Trivialization G (π G P)) (e₂ : Trivialization H (π H Q)) :
    Trivialization (G × H) (π (G × H) (P ×ᵇ Q)) where
  toFun p := (p.proj, (e₁ ⟨p.proj, p.snd.fst⟩).snd, (e₂ ⟨p.proj, p.snd.snd⟩).snd)
  invFun := prodPrincipalTrivInv e₁ e₂
  source := π (G × H) (P ×ᵇ Q) ⁻¹' (e₁.baseSet ∩ e₂.baseSet)
  baseSet := e₁.baseSet ∩ e₂.baseSet
  target := (e₁.baseSet ∩ e₂.baseSet) ×ˢ univ
  map_source' _ h := ⟨h, mem_univ _⟩
  map_target' _ h := by
    classical
    simpa only [mem_preimage, prodPrincipalTrivInv, dite_eq_left h.left] using h.left
  left_inv' _ hx := prodPrincipalTriv_left_inv e₁ e₂ hx
  right_inv' _ hx := prodPrincipalTriv_right_inv e₁ e₂ hx
  open_source := by
    have hpre : π (G × H) (P ×ᵇ Q) ⁻¹' (e₁.baseSet ∩ e₂.baseSet) =
        (fun p : TotalSpace (G × H) (P ×ᵇ Q) ↦
          ((⟨p.proj, p.snd.fst⟩ : TotalSpace G P),
            (⟨p.proj, p.snd.snd⟩ : TotalSpace H Q))) ⁻¹'
          (e₁.source ×ˢ e₂.source) := by
      ext p
      simp only [mem_preimage, mem_prod, e₁.mem_source, e₂.mem_source, mem_inter_iff]
    rw [hpre]
    exact (e₁.open_source.prod e₂.open_source).preimage
      (FiberBundle.Prod.isInducing_diag G P H Q).continuous
  open_target := (e₁.open_baseSet.inter e₂.open_baseSet).prod isOpen_univ
  open_baseSet := e₁.open_baseSet.inter e₂.open_baseSet
  continuousOn_toFun := prodPrincipalTriv_continuousOn_toFun e₁ e₂
  continuousOn_invFun := prodPrincipalTriv_continuousOn_invFun e₁ e₂
  source_eq := rfl
  target_eq := rfl
  proj_toFun _ _ := rfl

@[simp]
theorem prodPrincipalTriv_baseSet (e₁ : Trivialization G (π G P))
    (e₂ : Trivialization H (π H Q)) :
    (prodPrincipalTriv e₁ e₂).baseSet = e₁.baseSet ∩ e₂.baseSet := by
  rfl

@[simp]
theorem prodPrincipalTriv_apply (e₁ : Trivialization G (π G P)) (e₂ : Trivialization H (π H Q))
    (p : TotalSpace (G × H) (P ×ᵇ Q)) :
    prodPrincipalTriv e₁ e₂ p =
      (p.proj, (e₁ ⟨p.proj, p.snd.fst⟩).snd, (e₂ ⟨p.proj, p.snd.snd⟩).snd) := by
  rfl

/-- The fibre product `P ×ᵇ Q` of two principal bundles is a fibre bundle with fibre `G × H`,
trivialised by the products of trivialisations of `P` and of `Q`. It is scoped so as not to put
a global instance on `Bundle.Prod`. -/
scoped instance instFiberBundleProd : FiberBundle (G × H) (P ×ᵇ Q) where
  totalSpaceMk_isInducing' m := by
    rw [← (FiberBundle.Prod.isInducing_diag G P H Q).of_comp_iff]
    exact (FiberBundle.totalSpaceMk_isInducing G P m).prodMap
      (FiberBundle.totalSpaceMk_isInducing H Q m)
  trivializationAtlas' :=
    { e | ∃ (e₁ : Trivialization G (π G P)) (e₂ : Trivialization H (π H Q))
        (_ : MemTrivializationAtlas e₁) (_ : MemTrivializationAtlas e₂),
        e = prodPrincipalTriv e₁ e₂ }
  trivializationAt' m :=
    prodPrincipalTriv (trivializationAt G P m) (trivializationAt H Q m)
  mem_baseSet_trivializationAt' m := by
    rw [prodPrincipalTriv_baseSet]
    exact ⟨mem_baseSet_trivializationAt G P m, mem_baseSet_trivializationAt H Q m⟩
  trivialization_mem_atlas' m :=
    ⟨trivializationAt G P m, trivializationAt H Q m, inferInstance, inferInstance, rfl⟩

variable [∀ m, MulAction Gᵐᵒᵖ (P m)] [PrincipalBundle G P]
  [∀ m, MulAction Hᵐᵒᵖ (Q m)] [PrincipalBundle H Q]

/-- **Product bundle (Definition in Subsection 2.5)**: for a principal `G` bundle `P` and a
principal `H` bundle `Q` over the same base `M`, the fibre product `P ×_M Q` is a principal
`G × H` bundle, with the action `(p, q)(g, h) = (p g, q h)`. -/
scoped instance instPrincipalBundleProd : PrincipalBundle (G × H) (P ×ᵇ Q) where
  isEquivariant_trivialization' e he := by
    obtain ⟨e₁, e₂, he₁, he₂, rfl⟩ := he.out
    have h1 := PrincipalBundle.isEquivariant_trivialization (G := G) (P := P) e₁
    have h2 := PrincipalBundle.isEquivariant_trivialization (G := H) (P := Q) e₂
    refine ⟨fun b hb pq gh ↦ ?_⟩
    rw [prodPrincipalTriv_baseSet] at hb
    exact Prod.ext (h1.snd_apply_smul b hb.left pq.fst gh.fst)
      (h2.snd_apply_smul b hb.right pq.snd gh.snd)

/-- The action of `G × H` on the product bundle is free: if `(p, q)(g, h) = (p, q)` then
`(g, h) = e` (part 3 of Definition 1.1 for the product bundle). -/
theorem prodBundle_action_free {m : M} (pq : (P ×ᵇ Q) m) {gh : G × H}
    (h : op gh • pq = pq) : gh = 1 := by
  have h1 : op gh.fst • pq.fst = pq.fst := congrArg Prod.fst h
  have h2 : op gh.snd • pq.snd = pq.snd := congrArg Prod.snd h
  exact Prod.ext (by simpa using h1) (by simpa using h2)

/-- The action of `G × H` on the product bundle is transitive on fibres (part 2 of
Definition 1.1 for the product bundle). -/
theorem prodBundle_action_transitive {m : M} (pq₁ pq₂ : (P ×ᵇ Q) m) :
    ∃ gh : G × H, op gh • pq₁ = pq₂ :=
  ⟨(division G pq₁.fst pq₂.fst, division H pq₁.snd pq₂.snd),
    Prod.ext (smul_division (G := G) pq₁.fst pq₂.fst) (smul_division (G := H) pq₁.snd pq₂.snd)⟩

end ProductBundle

/-! ### Subsections 4.2 and 4.4: reduction of the structure group, and Proposition 4.2 -/

/-- **Reduction (Definition in Subsection 4.2)**: the `H` bundle `P → M` is a reduction of the
`G` bundle `Q → M` if there is a bundle map `r : P → Q` over `M` with `r(p h) = r(p) ι(h)` for
all `h ∈ H`. In the thesis `ι` is the inclusion of a subgroup `H ≤ G`; here it is any
continuous homomorphism. -/
structure PrincipalReduction {M H G : Type*} [TopologicalSpace M]
    [Group H] [TopologicalSpace H] [Group G] [TopologicalSpace G]
    (ι : H →ₜ* G) (P Q : M → Type*)
    [TopologicalSpace (TotalSpace H P)] [TopologicalSpace (TotalSpace G Q)]
    [∀ m, MulAction Hᵐᵒᵖ (P m)] [∀ m, MulAction Gᵐᵒᵖ (Q m)] where
  /-- The reduction map `r` on the fibre over `m`. -/
  toFun : ∀ m, P m → Q m
  /-- Continuity of `r` as a map of total spaces. -/
  continuous_total :
    Continuous fun p : TotalSpace H P ↦ TotalSpace.mk' G p.proj (toFun p.proj p.snd)
  /-- Equivariance: `r(p h) = r(p) ι(h)`. -/
  equivariant : ∀ m (p : P m) (h : H), toFun m (op h • p) = op (ι h) • toFun m p

/-- Non-vacuity of `PrincipalReduction`: a continuous homomorphism `ι : H →ₜ* G` gives a
reduction `M × H → M × G` of trivial bundles, `(m, h) ↦ (m, ι(h))`. -/
def PrincipalReduction.ofTrivial {M H G : Type*} [TopologicalSpace M]
    [Group H] [TopologicalSpace H] [Group G] [TopologicalSpace G]
    (ι : H →ₜ* G) :
    PrincipalReduction ι (Bundle.Trivial M H) (Bundle.Trivial M G) where
  toFun _ h := ι h
  continuous_total := by
    have hcomp : (fun p : TotalSpace H (Bundle.Trivial M H) ↦
        TotalSpace.mk' G p.proj (ι p.snd)) =
        (Bundle.Trivial.homeomorphProd M G).symm ∘
          Prod.map id ι ∘ (Bundle.Trivial.homeomorphProd M H) := rfl
    rw [hcomp]
    exact (Bundle.Trivial.homeomorphProd M G).symm.continuous.comp
      ((continuous_id.prodMap ι.continuous).comp (Bundle.Trivial.homeomorphProd M H).continuous)
  equivariant _ h h' := map_mul ι h h'

/-- A concrete instance of `PrincipalReduction`. -/
example : Nonempty (PrincipalReduction (ContinuousMonoidHom.id (Multiplicative ℤ))
    (Bundle.Trivial Unit (Multiplicative ℤ)) (Bundle.Trivial Unit (Multiplicative ℤ))) :=
  ⟨PrincipalReduction.ofTrivial (ContinuousMonoidHom.id (Multiplicative ℤ))⟩

section Reduction

variable {M H G : Type*} [TopologicalSpace M]
  [Group H] [TopologicalSpace H] [Group G] [TopologicalSpace G] {ι : H →ₜ* G}
  {P Q : M → Type*}
  [TopologicalSpace (TotalSpace H P)] [∀ m, TopologicalSpace (P m)] [FiberBundle H P]
  [∀ m, MulAction Hᵐᵒᵖ (P m)] [PrincipalBundle H P]
  [TopologicalSpace (TotalSpace G Q)] [∀ m, TopologicalSpace (Q m)] [FiberBundle G Q]
  [∀ m, MulAction Gᵐᵒᵖ (Q m)] [PrincipalBundle G Q]

/-- The reduction map `r` is injective on each fibre when `ι` is injective, because `H` acts
transitively on the fibres of `P` and `G` acts freely on `Q` (the remark after the definition of
a reduction in Subsection 4.2). -/
theorem PrincipalReduction.injective_fiber (hι : Function.Injective ι)
    (r : PrincipalReduction ι P Q) (m : M) :
    Function.Injective (r.toFun m) := by
  intro p₁ p₂ h
  -- Write `p₂ = p₁ h₀`; then `r(p₁) ι(h₀) = r(p₁)`, so `ι(h₀) = e` by freeness.
  let h₀ : H := division H p₁ p₂
  have hp : op h₀ • p₁ = p₂ := smul_division p₁ p₂
  have hr : op (ι h₀) • r.toFun m p₁ = r.toFun m p₁ := by
    rw [← r.equivariant, hp, h]
  have hι1 : ι h₀ = 1 := by simpa using hr
  have h1 : h₀ = 1 := hι (by rw [hι1, map_one])
  rw [← hp, h1, op_one, one_smul]

section Associated

variable {V : Type*} [TopologicalSpace V] [MulAction G V] [ContinuousSMul G V]
  [MulAction H V] [ContinuousSMul H V]

/-- **Proposition 4.2**, on fibres: for a reduction `r : P → Q` along `ι : H →ₜ* G` and a space
`V` on which `H` acts through `ι` (`h • v = ι h • v`), the map `[p, v] ↦ [r(p), v]` is a
bijection from the fibre of `P ×_H V` over `m` to the fibre of `Q ×_G V` over `m`. -/
def associatedBundleReductionEquiv (hcompat : ∀ (h : H) (v : V), h • v = ι h • v)
    (r : PrincipalReduction ι P Q) (m : M) :
    AssociatedBundle H P V m ≃ AssociatedBundle G Q V m :=
  AssociatedBundle.equivOfEquivariant ι.toMonoidHom r.toFun r.equivariant hcompat m

/-- `associatedBundleReductionEquiv` is the map `[p, v] ↦ [r(p), v]` of Proposition 4.2. -/
@[simp]
theorem associatedBundleReductionEquiv_mk (hcompat : ∀ (h : H) (v : V), h • v = ι h • v)
    (r : PrincipalReduction ι P Q) (m : M) (p : P m) (v : V) :
    associatedBundleReductionEquiv hcompat r m (AssociatedBundle.mk H p v) =
      AssociatedBundle.mk G (r.toFun m p) v :=
  AssociatedBundle.equivOfEquivariant_mk ι.toMonoidHom r.toFun r.equivariant hcompat p v

variable [ContinuousInv G]

/-- **Proposition 4.2**, on total spaces: for a reduction `r : P → Q` along `ι : H →ₜ* G`, the
map `[p, v] ↦ [r(p), v]` is a homeomorphism `P ×_H V → Q ×_G V` over the identity of `M`. -/
def associatedBundleReductionHomeomorph (hcompat : ∀ (h : H) (v : V), h • v = ι h • v)
    (r : PrincipalReduction ι P Q) :
    TotalSpace V (AssociatedBundle H P V) ≃ₜ TotalSpace V (AssociatedBundle G Q V) :=
  AssociatedBundle.homeomorphOfEquivariant ι.toMonoidHom r.toFun r.equivariant
    r.continuous_total hcompat

/-- The homeomorphism of Proposition 4.2 covers the identity of `M`. -/
@[simp]
theorem associatedBundleReductionHomeomorph_proj
    (hcompat : ∀ (h : H) (v : V), h • v = ι h • v)
    (r : PrincipalReduction ι P Q) (z : TotalSpace V (AssociatedBundle H P V)) :
    (associatedBundleReductionHomeomorph hcompat r z).proj = z.proj :=
  AssociatedBundle.homeomorphOfEquivariant_proj ι.toMonoidHom r.toFun r.equivariant
    r.continuous_total hcompat z

/-- The homeomorphism of Proposition 4.2 is `[p, v] ↦ [r(p), v]`. -/
@[simp]
theorem associatedBundleReductionHomeomorph_mk (hcompat : ∀ (h : H) (v : V), h • v = ι h • v)
    (r : PrincipalReduction ι P Q) {m : M} (p : P m) (v : V) :
    associatedBundleReductionHomeomorph hcompat r ⟨m, AssociatedBundle.mk H p v⟩ =
      ⟨m, AssociatedBundle.mk G (r.toFun m p) v⟩ :=
  AssociatedBundle.homeomorphOfEquivariant_mk ι.toMonoidHom r.toFun r.equivariant
    r.continuous_total hcompat p v

end Associated

section AssociatedLinear

variable (𝕜 : Type*) [NontriviallyNormedField 𝕜] {V : Type*}
  [NormedAddCommGroup V] [NormedSpace 𝕜 V]
  [DistribMulAction G V] [SMulCommClass G 𝕜 V] [ContinuousSMul G V]
  [DistribMulAction H V] [SMulCommClass H 𝕜 V] [ContinuousSMul H V]

/-- **Proposition 4.2**, linearity: when `V` is a normed space on which `G` and `H` act
linearly, the map `[p, v] ↦ [r(p), v]` is a continuous linear isomorphism on each fibre. With
`associatedBundleReductionHomeomorph` this makes it an isomorphism of vector bundles. -/
def associatedBundleReductionLinearEquiv (_hcompat : ∀ (h : H) (v : V), h • v = ι h • v)
    (r : PrincipalReduction ι P Q) (m : M) :
    AssociatedBundle H P V m ≃L[𝕜] AssociatedBundle G Q V m :=
  let p₀ : P m := (FiberBundle.homeomorphAt H P m).symm 1
  (AssociatedBundle.mkContinuousLinearEquiv 𝕜 H p₀).symm.trans
    (AssociatedBundle.mkContinuousLinearEquiv 𝕜 G (r.toFun m p₀))

/-- The linear isomorphism of Proposition 4.2 is `[p, v] ↦ [r(p), v]`. -/
@[simp]
theorem associatedBundleReductionLinearEquiv_mk (hcompat : ∀ (h : H) (v : V), h • v = ι h • v)
    (r : PrincipalReduction ι P Q) {m : M} (p : P m) (v : V) :
    associatedBundleReductionLinearEquiv 𝕜 hcompat r m (AssociatedBundle.mk H p v) =
      AssociatedBundle.mk G (r.toFun m p) v := by
  -- The definition uses a base point `p₀` of the fibre; write `p = p₀ h`.
  let p₀ : P m := (FiberBundle.homeomorphAt H P m).symm 1
  let h : H := division H p₀ p
  have hp : op h • p₀ = p := smul_division p₀ p
  have hrp : r.toFun m p = op (ι h) • r.toFun m p₀ := by rw [← hp, r.equivariant]
  have h1 : AssociatedBundle.mk H p v = AssociatedBundle.mk H p₀ (h • v) := by
    rw [← hp, AssociatedBundle.mk_smul]
  have h2 : AssociatedBundle.mk G (r.toFun m p) v =
      AssociatedBundle.mk G (r.toFun m p₀) (ι h • v) := by
    rw [hrp, AssociatedBundle.mk_smul]
  rw [h1, h2, hcompat]
  dsimp only [associatedBundleReductionLinearEquiv, ContinuousLinearEquiv.trans_apply]
  rw [AssociatedBundle.mkContinuousLinearEquiv_symm_apply_mk, division_self, one_smul,
    AssociatedBundle.mkContinuousLinearEquiv_apply]

/-- The linear isomorphism and the homeomorphism of Proposition 4.2 are the same map. -/
theorem associatedBundleReductionLinearEquiv_eq_homeomorph [ContinuousInv G]
    (hcompat : ∀ (h : H) (v : V), h • v = ι h • v)
    (r : PrincipalReduction ι P Q) {m : M} (x : AssociatedBundle H P V m) :
    TotalSpace.mk' V m (associatedBundleReductionLinearEquiv 𝕜 hcompat r m x) =
      associatedBundleReductionHomeomorph hcompat r ⟨m, x⟩ := by
  let p₀ : P m := (FiberBundle.homeomorphAt H P m).symm 1
  obtain ⟨v, rfl⟩ := (AssociatedBundle.mk_bijective p₀).surjective x
  rw [associatedBundleReductionLinearEquiv_mk, associatedBundleReductionHomeomorph_mk]

end AssociatedLinear

end Reduction

/-! ### Subsection C.1: Lemma C.2 -/

/-- Every point of a locally compact Hausdorff base has a relatively compact open neighbourhood
inside the base set of the trivialisation at that point. -/
private theorem exists_relativelyCompact_nhd_subset_baseSet {M G : Type*}
    [TopologicalSpace M] [T2Space M] [LocallyCompactSpace M] [TopologicalSpace G]
    (P : M → Type*) [TopologicalSpace (TotalSpace G P)] [∀ m, TopologicalSpace (P m)]
    [FiberBundle G P] (m : M) :
    ∃ W : Set M, m ∈ W ∧ IsOpen W ∧ IsCompact (closure W) ∧
      W ⊆ (FiberBundle.trivializationAt G P m).baseSet := by
  have hmem : (FiberBundle.trivializationAt G P m).baseSet ∈ 𝓝 m :=
    (FiberBundle.trivializationAt G P m).open_baseSet.mem_nhds
      (FiberBundle.mem_baseSet_trivializationAt G P m)
  obtain ⟨K, hK_comp, hK_nhds⟩ := exists_compact_mem_nhds m
  obtain ⟨V, hV_sub, hV_open, hmV⟩ := mem_nhds_iff.mp (Filter.inter_mem hmem hK_nhds)
  have hcl_sub : closure V ⊆ K :=
    closure_minimal (hV_sub.trans Set.inter_subset_right) hK_comp.isClosed
  exact ⟨V, hmV, hV_open, hK_comp.of_isClosed_subset isClosed_closure hcl_sub,
    hV_sub.trans Set.inter_subset_left⟩

/-- **Lemma C.2**: a `G` bundle `P → M` over a paracompact (locally compact, Hausdorff) base has
a locally finite open covering `(U_α)` of `M` such that each `U_α` is relatively compact and
lies in the domain of a local trivialisation. -/
theorem exists_locallyFinite_relativelyCompact_trivializing_cover {M G : Type*}
    [TopologicalSpace M] [T2Space M] [LocallyCompactSpace M] [ParacompactSpace M]
    [TopologicalSpace G]
    (P : M → Type*) [TopologicalSpace (TotalSpace G P)] [∀ m, TopologicalSpace (P m)]
    [FiberBundle G P] :
    ∃ U : M → Set M,
      (∀ i, IsOpen (U i)) ∧
      (⋃ i, U i = Set.univ) ∧
      LocallyFinite U ∧
      (∀ i, IsCompact (closure (U i))) ∧
      (∀ i, ∃ m : M, U i ⊆ (FiberBundle.trivializationAt G P m).baseSet) := by
  -- Cover `M` by relatively compact trivialising neighbourhoods, then refine by paracompactness.
  choose W hmW hW_open hW_comp hW_sub using
    exists_relativelyCompact_nhd_subset_baseSet (G := G) P
  have hcov : ⋃ m : M, W m = Set.univ := Set.eq_univ_iff_forall.mpr fun m ↦
    Set.mem_iUnion.mpr ⟨m, hmW m⟩
  obtain ⟨U, hU_open, hU_cov, hU_lf, hU_ref⟩ := precise_refinement W hW_open hcov
  refine ⟨U, hU_open, hU_cov, hU_lf, fun m ↦ ?_, fun m ↦ ?_⟩
  · exact (hW_comp m).of_isClosed_subset isClosed_closure (closure_mono (hU_ref m))
  · exact ⟨m, (hU_ref m).trans (hW_sub m)⟩

end Papers.arxiv_math_ph_0106007
