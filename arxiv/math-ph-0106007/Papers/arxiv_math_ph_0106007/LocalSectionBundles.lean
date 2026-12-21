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

public import Mathlib.Geometry.Manifold.Algebra.LieGroup
public import TauCeti.Geometry.Manifold.FiberBundle.Basic
public import TauCeti.Topology.FiberBundle.Principal.Basic

/-!
# Smooth principal bundles from local sections

Lemma 1.2 of `arXiv:math-ph/0106007v2` says that a local section `σ : U → P` of a principal
`G`-bundle is the same thing as a local trivialisation `(m, g) ↦ σ(m) · g` over `U`. This module
uses that correspondence to *build* smooth principal bundles. The frame bundles of Section 4.3
are all obtained this way.

The input is a `LocalSectionBundleData`: a family of sets `P m` with a free and transitive right
action of a Lie group `G` on each of them, and for each `x : M` a section `sectionAt x` over an
open neighbourhood `baseSet x` of `x`, such that any two of these sections differ by a smooth
`G`-valued function on the overlap of their domains. No topology on `P` is assumed.

## Main definitions and results

For `d : LocalSectionBundleData IM IG P`:

* `d.div m p₁ p₂` is the unique `g : G` with `p₁ · g = p₂` (`d.smul_div`, `d.div_eq_iff`).
* `d.fiberTopology`, `d.totalSpaceTopology` and `d.fiberBundle` are the topologies and the fibre
  bundle structure for which every `(m, g) ↦ sectionAt x m · g` is a local trivialisation.
  They are reducible definitions, to be registered as instances for each concrete `P`.
* `d.trivializationAt_snd`: the trivialisation at `x` sends `p` to `(m, d.div m (sectionAt x m) p)`.
* `d.principalBundle` and `d.contMDiffFiberBundle`: with these structures `P` is a principal
  `G`-bundle and a smooth fibre bundle.
* `d.contMDiff_fiberwiseMap_of_sections`: a fibrewise map between two bundles built in this way,
  equivariant along a smooth homomorphism `ι : G → G₂`, is smooth as soon as it is smooth along
  the local sections.
* `continuous_totalSpace_of_contMDiff`: a fibrewise map that is smooth between the manifold
  total spaces is continuous between the total spaces.
-/

public section

noncomputable section

open Bundle FiberBundle MulOpposite Set Topology
open TauCeti
open scoped ContDiff Manifold

namespace Papers.arxiv_math_ph_0106007

/-! ### The data, and division in a fibre -/

section PrincipalFromLocalSections

/-- Data from which a smooth principal `G`-bundle structure on a family `P : M → Type*` is built:
a free and transitive right action of the Lie group `G` on every `P m`, and a local section
`sectionAt x` over an open neighbourhood `baseSet x` of each point `x`, such that any two of these
sections differ by a smooth `G`-valued function where both are defined. -/
structure LocalSectionBundleData
    {EM HM M EG HG G : Type*}
    [NormedAddCommGroup EM] [NormedSpace ℝ EM] [TopologicalSpace HM]
    (IM : ModelWithCorners ℝ EM HM) [TopologicalSpace M] [ChartedSpace HM M]
    [NormedAddCommGroup EG] [NormedSpace ℝ EG] [TopologicalSpace HG]
    (IG : ModelWithCorners ℝ EG HG) [Group G] [TopologicalSpace G] [ChartedSpace HG G]
    [LieGroup IG ∞ G]
    (P : M → Type*) [∀ m, MulAction Gᵐᵒᵖ (P m)] where
  /-- The right action of `G` is free on every fibre. -/
  action_free : ∀ m (p : P m) {g : G}, op g • p = p → g = 1
  /-- The right action of `G` is transitive on every fibre. -/
  action_transitive : ∀ m (p₁ p₂ : P m), ∃ g : G, op g • p₁ = p₂
  /-- The domain of the local section attached to `x : M`. -/
  baseSet : M → Set M
  /-- Each `baseSet x` is open. -/
  isOpen_baseSet : ∀ x, IsOpen (baseSet x)
  /-- `x ∈ baseSet x`. -/
  mem_baseSet : ∀ x, x ∈ baseSet x
  /-- The local section attached to `x : M`. Only its values on `baseSet x` matter. -/
  sectionAt : M → ∀ y, P y
  /-- The transition function `g₁₂` with `sectionAt x₁ y · g₁₂(y) = sectionAt x₂ y` is smooth on
  `baseSet x₁ ∩ baseSet x₂`. -/
  contMDiffOn_transition : ∀ x₁ x₂ : M,
    ContMDiffOn IM IG ∞
      (fun y ↦ (action_transitive y (sectionAt x₁ y) (sectionAt x₂ y)).choose)
      (baseSet x₁ ∩ baseSet x₂)

namespace LocalSectionBundleData

variable {EM HM M EG HG G : Type*}
  [NormedAddCommGroup EM] [NormedSpace ℝ EM] [TopologicalSpace HM]
  {IM : ModelWithCorners ℝ EM HM} [TopologicalSpace M] [ChartedSpace HM M]
  [NormedAddCommGroup EG] [NormedSpace ℝ EG] [TopologicalSpace HG]
  {IG : ModelWithCorners ℝ EG HG} [Group G] [TopologicalSpace G] [ChartedSpace HG G]
  [LieGroup IG ∞ G]
  {P : M → Type*} [∀ m, MulAction Gᵐᵒᵖ (P m)]
  (d : LocalSectionBundleData (G := G) IM IG P)

/-- Division in a fibre: `d.div m p₁ p₂` is the unique `g : G` with `p₁ · g = p₂`. This is the
translation function `τ` of Section 1.2 of the thesis. -/
def div (m : M) (p₁ p₂ : P m) : G :=
  (d.action_transitive m p₁ p₂).choose

/-- The defining property of `div`: `p₁ · div(p₁, p₂) = p₂`. -/
theorem smul_div (m : M) (p₁ p₂ : P m) : op (d.div m p₁ p₂) • p₁ = p₂ :=
  (d.action_transitive m p₁ p₂).choose_spec

/-- Uniqueness of `div`, by freeness of the action. -/
theorem div_eq_iff {m : M} {p₁ p₂ : P m} {g : G} :
    d.div m p₁ p₂ = g ↔ op g • p₁ = p₂ := by
  constructor
  · rintro rfl; exact d.smul_div m p₁ p₂
  · intro h
    have h1 : op (g⁻¹ * d.div m p₁ p₂) • p₂ = p₂ := by
      have h' : op g⁻¹ • p₂ = p₁ := by
        rw [← h, ← mul_smul, ← op_mul, mul_inv_cancel, op_one, one_smul]
      rw [op_mul, mul_smul, h', d.smul_div]
    have h2 : g⁻¹ * d.div m p₁ p₂ = 1 := d.action_free m p₂ h1
    exact (inv_mul_eq_one.mp h2).symm

@[simp]
theorem div_self (m : M) (p : P m) : d.div m p p = 1 :=
  d.div_eq_iff.mpr (by rw [op_one, one_smul])

/-- `div(p₁, p₂ · g) = div(p₁, p₂) g`. -/
theorem div_smul_right (m : M) (p₁ p₂ : P m) (g : G) :
    d.div m p₁ (op g • p₂) = d.div m p₁ p₂ * g := by
  rw [d.div_eq_iff, op_mul, mul_smul, d.smul_div]

/-! ### The fibre bundle structure -/

/-- The topology on the fibre `P m` making `p ↦ div(sectionAt m m, p)` a homeomorphism onto
`G`. -/
@[instance_reducible]
def fiberTopology (m : M) : TopologicalSpace (P m) :=
  TopologicalSpace.induced (fun p : P m ↦ d.div m (d.sectionAt m m) p) inferInstance

/-- The local trivialisation `p ↦ (m, div(sectionAt x m, p))` of `P` over `d.baseSet x`, with
inverse `(m, g) ↦ sectionAt x m · g`, as in Lemma 1.2. -/
def pretrivialization (x : M) : Pretrivialization G (π G P) where
  toFun p := (p.proj, d.div p.proj (d.sectionAt x p.proj) p.snd)
  invFun p := ⟨p.fst, op p.snd • d.sectionAt x p.fst⟩
  source := π G P ⁻¹' d.baseSet x
  target := d.baseSet x ×ˢ Set.univ
  map_source' _ hp := ⟨hp, Set.mem_univ _⟩
  map_target' _ hp := hp.left
  left_inv' p _ := TotalSpace.ext rfl (by simp [d.smul_div])
  right_inv' p _ := Prod.ext rfl (by simp [d.div_smul_right])
  open_target := (d.isOpen_baseSet x).prod isOpen_univ
  baseSet := d.baseSet x
  open_baseSet := d.isOpen_baseSet x
  source_eq := rfl
  target_eq := rfl
  proj_toFun _ _ := rfl

/-- The change of trivialisation `(m, g) ↦ div(sectionAt x₁ m, sectionAt x₂ m) g` is smooth. -/
private lemma contMDiffOn_trivChange (x₁ x₂ : M) :
    ContMDiffOn (IM.prod IG) IG ∞
      (fun p : M × G ↦ d.div p.fst (d.sectionAt x₁ p.fst) (d.sectionAt x₂ p.fst) * p.snd)
      ((d.baseSet x₁ ∩ d.baseSet x₂) ×ˢ Set.univ) := by
  have h1 : ContMDiffOn (IM.prod IG) IG ∞
      (fun p : M × G ↦ d.div p.fst (d.sectionAt x₁ p.fst) (d.sectionAt x₂ p.fst))
      ((d.baseSet x₁ ∩ d.baseSet x₂) ×ˢ Set.univ) :=
    (d.contMDiffOn_transition x₁ x₂).comp contMDiff_fst.contMDiffOn fun _ hp ↦ hp.left
  exact h1.mul contMDiff_snd.contMDiffOn

/-- The transition map between two of the trivialisations `d.pretrivialization` is continuous. -/
private lemma continuousOn_pretrivialization_trans (x₁ x₂ : M) :
    ContinuousOn (d.pretrivialization x₁ ∘ (d.pretrivialization x₂).toPartialEquiv.symm)
      ((d.pretrivialization x₂).target ∩
        (d.pretrivialization x₂).toPartialEquiv.symm ⁻¹' (d.pretrivialization x₁).source) := by
  have hdom : (d.pretrivialization x₂).target ∩
      (d.pretrivialization x₂).toPartialEquiv.symm ⁻¹' (d.pretrivialization x₁).source =
      (d.baseSet x₁ ∩ d.baseSet x₂) ×ˢ Set.univ := by
    ext ⟨y, g⟩
    simp only [pretrivialization, Set.mem_inter_iff, Set.mem_prod, Set.mem_univ, and_true,
      Set.mem_preimage]
    exact and_comm
  rw [hdom]
  refine (continuous_fst.continuousOn.prodMk
    (d.contMDiffOn_trivChange x₁ x₂).continuousOn).congr fun ⟨y, g⟩ _ ↦ ?_
  exact Prod.ext rfl (d.div_smul_right y (d.sectionAt x₁ y) (d.sectionAt x₂ y) g)

/-- The `FiberPrebundle` whose trivialisations are the `d.pretrivialization x`. -/
def fiberPrebundle :
    let _ : ∀ m, TopologicalSpace (P m) := d.fiberTopology
    FiberPrebundle G P :=
  let _ : ∀ m, TopologicalSpace (P m) := d.fiberTopology
  { pretrivializationAtlas := Set.range d.pretrivialization
    pretrivializationAt := d.pretrivialization
    mem_base_pretrivializationAt := d.mem_baseSet
    pretrivialization_mem_atlas := Set.mem_range_self
    continuous_trivChange := by
      rintro _ ⟨x₁, rfl⟩ _ ⟨x₂, rfl⟩
      exact d.continuousOn_pretrivialization_trans x₁ x₂
    totalSpaceMk_isInducing := fun b ↦ by
      have hcomp : d.pretrivialization b ∘ TotalSpace.mk b =
          (Prod.mk b) ∘ (fun p : P b ↦ d.div b (d.sectionAt b b) p) := rfl
      rw [hcomp]
      have hprod : IsInducing (Prod.mk b : G → M × G) :=
        IsInducing.of_comp (continuous_const.prodMk continuous_id) continuous_snd .id
      exact hprod.comp ⟨rfl⟩ }

/-- The topology on the total space of `P` for which the `d.pretrivialization x` are local
homeomorphisms. -/
@[instance_reducible]
def totalSpaceTopology : TopologicalSpace (TotalSpace G P) :=
  let _ : ∀ m, TopologicalSpace (P m) := d.fiberTopology
  d.fiberPrebundle.totalSpaceTopology

/-- The fibre bundle structure on `P` whose trivialisation at `x` is `d.pretrivialization x`. -/
@[instance_reducible]
def fiberBundle :
    let _ := d.fiberTopology
    let _ := d.totalSpaceTopology
    FiberBundle G P :=
  let _ : ∀ m, TopologicalSpace (P m) := d.fiberTopology
  d.fiberPrebundle.toFiberBundle

/-- The group coordinate of the trivialization of `P` at `x` is division by the local section
at `x`. -/
theorem trivializationAt_snd (x : M) (q : TotalSpace G P) :
    let _ := d.fiberTopology
    let _ := d.totalSpaceTopology
    let _ := d.fiberBundle
    (trivializationAt G P x q).snd = d.div q.proj (d.sectionAt x q.proj) q.snd := by
  rfl

/-! ### The principal bundle and smooth bundle structures -/

/-- With the topologies above, `P` is a principal `G`-bundle: the trivialisations
`p ↦ (m, div(sectionAt x m, p))` are equivariant by `div_smul_right`. -/
theorem principalBundle :
    let _ := d.fiberTopology
    let _ := d.totalSpaceTopology
    let _ := d.fiberBundle
    PrincipalBundle G P :=
  let _ := d.fiberTopology
  let _ := d.totalSpaceTopology
  let _ := d.fiberBundle
  { isEquivariant_trivialization' := fun e he ↦ by
      rcases he.out with ⟨e₀, ⟨x, rfl⟩, rfl⟩
      refine ⟨fun b _ p g ↦ ?_⟩
      exact d.div_smul_right b (d.sectionAt x b) p g }

/-- With the topologies above, `P` is a smooth fibre bundle: its coordinate changes are right
multiplication by the smooth transition functions of `d`. -/
theorem contMDiffFiberBundle :
    let _ := d.fiberTopology
    let _ := d.totalSpaceTopology
    let _ := d.fiberBundle
    ContMDiffFiberBundle ∞ G P IM IG :=
  let _ := d.fiberTopology
  let _ := d.totalSpaceTopology
  let _ := d.fiberBundle
  { contMDiffOn_coordChange := fun e e' he he' ↦ by
      rcases he.out with ⟨_, ⟨x₁, rfl⟩, rfl⟩
      rcases he'.out with ⟨_, ⟨x₂, rfl⟩, rfl⟩
      have hbase : (d.pretrivialization x₁).baseSet ∩ (d.pretrivialization x₂).baseSet =
          d.baseSet x₂ ∩ d.baseSet x₁ :=
        Set.inter_comm (d.baseSet x₁) (d.baseSet x₂)
      have hsm := d.contMDiffOn_trivChange x₂ x₁
      rw [← hbase] at hsm
      refine hsm.congr fun ⟨y, g⟩ _ ↦ ?_
      -- Unfold the coordinate change of two `d.pretrivialization` charts.
      change d.div y (d.sectionAt x₂ y) (op g • d.sectionAt x₁ y) =
        d.div y (d.sectionAt x₂ y) (d.sectionAt x₁ y) * g
      exact d.div_smul_right y (d.sectionAt x₂ y) (d.sectionAt x₁ y) g }

/-! ### Smoothness of equivariant fibrewise maps -/

section FiberwiseMap

variable {EG₂ HG₂ G₂ : Type*}
  [NormedAddCommGroup EG₂] [NormedSpace ℝ EG₂] [TopologicalSpace HG₂]
  {IG₂ : ModelWithCorners ℝ EG₂ HG₂} [Group G₂] [TopologicalSpace G₂] [ChartedSpace HG₂ G₂]
  [LieGroup IG₂ ∞ G₂]
  {P₂ : M → Type*} [∀ m, MulAction G₂ᵐᵒᵖ (P₂ m)]
  (d₂ : LocalSectionBundleData (G := G₂) IM IG₂ P₂)

/-- In the trivialisations at `x`, a fibrewise map `r` that is equivariant along `ι : G → G₂`
is `g ↦ h(m) ι(g)`, where `h(m) = div(sectionAt₂ x m, r (sectionAt x m))` is its value along the
local section. -/
private lemma div_fiberwiseMap {ι : G →* G₂} (r : ∀ m, P m → P₂ m)
    (hr_equiv : ∀ m (p : P m) (g : G), r m (op g • p) = op (ι g) • r m p)
    (x m : M) (p : P m) :
    d₂.div m (d₂.sectionAt x m) (r m p) =
      d₂.div m (d₂.sectionAt x m) (r m (d.sectionAt x m)) *
        ι (d.div m (d.sectionAt x m) p) := by
  conv_lhs => rw [← d.smul_div m (d.sectionAt x m) p, hr_equiv]
  exact d₂.div_smul_right m _ _ _

/-- A fibrewise map `r : P → P₂` between two bundles built from local sections is smooth,
provided it is equivariant along a smooth homomorphism `ι : G → G₂` and its values along the
local sections of `P`, read in the local sections of `P₂`, are smooth `G₂`-valued functions. -/
theorem contMDiff_fiberwiseMap_of_sections
    {ι : G →* G₂} (hι : ContMDiff IG IG₂ ∞ ι)
    (r : ∀ m, P m → P₂ m)
    (hr_equiv : ∀ m (p : P m) (g : G), r m (op g • p) = op (ι g) • r m p)
    (hr_sec : ∀ x : M, ContMDiffOn IM IG₂ ∞
      (fun y ↦ d₂.div y (d₂.sectionAt x y) (r y (d.sectionAt x y)))
      (d.baseSet x ∩ d₂.baseSet x)) :
    let _ := d.fiberTopology
    let _ := d.totalSpaceTopology
    let _ := d.fiberBundle
    let _ := d₂.fiberTopology
    let _ := d₂.totalSpaceTopology
    let _ := d₂.fiberBundle
    ContMDiff (IM.prod IG) (IM.prod IG₂) ∞
      (fun p : ManifoldTotalSpace G P ↦
        ManifoldTotalSpace.homeomorph G₂ P₂
          ⟨((ManifoldTotalSpace.homeomorph G P).symm p).proj,
            r _ ((ManifoldTotalSpace.homeomorph G P).symm p).snd⟩) := by
  let _ := d.fiberTopology
  let _ := d.totalSpaceTopology
  let _ := d.fiberBundle
  let _ := d₂.fiberTopology
  let _ := d₂.totalSpaceTopology
  let _ := d₂.fiberBundle
  dsimp only
  intro p₀
  let x := ((ManifoldTotalSpace.homeomorph G P).symm p₀).proj
  -- It suffices to treat the base coordinate and the group coordinate in the chart at `x`.
  rw [ManifoldTotalSpace.contMDiffAt_iff]
  have hproj : ContMDiffAt (IM.prod IG) IM ∞
      (fun p : ManifoldTotalSpace G P ↦ ((ManifoldTotalSpace.homeomorph G P).symm p).proj) p₀ :=
    ManifoldTotalSpace.contMDiff_proj ∞ G P IM IG p₀
  refine ⟨hproj, ?_⟩
  -- The group coordinate of the source is smooth, and so is the value of `r` along the section.
  have hcoord : ContMDiffAt (IM.prod IG) IG ∞
      (fun p : ManifoldTotalSpace G P ↦
        (trivializationAt G P x ((ManifoldTotalSpace.homeomorph G P).symm p)).snd) p₀ :=
    ManifoldTotalSpace.contMDiffAt_trivializationAt_snd ∞ IM IG p₀
  have hx_mem : x ∈ d.baseSet x ∩ d₂.baseSet x := ⟨d.mem_baseSet x, d₂.mem_baseSet x⟩
  have hopen : IsOpen (d.baseSet x ∩ d₂.baseSet x) :=
    (d.isOpen_baseSet x).inter (d₂.isOpen_baseSet x)
  have hsec : ContMDiffAt (IM.prod IG) IG₂ ∞
      (fun p : ManifoldTotalSpace G P ↦
        let y := ((ManifoldTotalSpace.homeomorph G P).symm p).proj
        d₂.div y (d₂.sectionAt x y) (r y (d.sectionAt x y))) p₀ :=
    ((hr_sec x x hx_mem).contMDiffAt (hopen.mem_nhds hx_mem)).comp p₀ hproj
  -- Their product is the group coordinate of the image, by `div_fiberwiseMap`.
  refine (hsec.mul ((hι _).comp p₀ hcoord)).congr_of_eventuallyEq ?_
  filter_upwards with p
  set q := (ManifoldTotalSpace.homeomorph G P).symm p
  -- Unfold the pointwise product, and both trivialisations by `trivializationAt_snd`.
  change d₂.div q.proj (d₂.sectionAt x q.proj) (r q.proj q.snd) =
    d₂.div q.proj (d₂.sectionAt x q.proj) (r q.proj (d.sectionAt x q.proj)) *
      ι (d.div q.proj (d.sectionAt x q.proj) q.snd)
  exact d.div_fiberwiseMap d₂ r hr_equiv x q.proj q.snd

end FiberwiseMap

end LocalSectionBundleData

/-- A fibrewise map `r : P₁ → P₂` between smooth fibre bundles that is smooth as a map of the
manifolds `ManifoldTotalSpace` is continuous as a map of the total spaces. -/
lemma continuous_totalSpace_of_contMDiff
    {EM HM M EG₁ HG₁ G₁ EG₂ HG₂ G₂ : Type*}
    [NormedAddCommGroup EM] [NormedSpace ℝ EM] [TopologicalSpace HM]
    {IM : ModelWithCorners ℝ EM HM} [TopologicalSpace M] [ChartedSpace HM M]
    [NormedAddCommGroup EG₁] [NormedSpace ℝ EG₁] [TopologicalSpace HG₁]
    {IG₁ : ModelWithCorners ℝ EG₁ HG₁} [TopologicalSpace G₁] [ChartedSpace HG₁ G₁]
    [NormedAddCommGroup EG₂] [NormedSpace ℝ EG₂] [TopologicalSpace HG₂]
    {IG₂ : ModelWithCorners ℝ EG₂ HG₂} [TopologicalSpace G₂] [ChartedSpace HG₂ G₂]
    {P₁ P₂ : M → Type*}
    [TopologicalSpace (TotalSpace G₁ P₁)] [∀ m, TopologicalSpace (P₁ m)] [FiberBundle G₁ P₁]
    [TopologicalSpace (TotalSpace G₂ P₂)] [∀ m, TopologicalSpace (P₂ m)] [FiberBundle G₂ P₂]
    {r : ∀ m, P₁ m → P₂ m}
    (hsm : ContMDiff (IM.prod IG₁) (IM.prod IG₂) ∞
      (fun z : ManifoldTotalSpace G₁ P₁ ↦
        ManifoldTotalSpace.homeomorph G₂ P₂
          ⟨((ManifoldTotalSpace.homeomorph G₁ P₁).symm z).proj,
            r _ ((ManifoldTotalSpace.homeomorph G₁ P₁).symm z).snd⟩)) :
    Continuous fun z : TotalSpace G₁ P₁ ↦ TotalSpace.mk' G₂ z.proj (r z.proj z.snd) := by
  -- Conjugate the smooth map by the homeomorphisms `ManifoldTotalSpace.homeomorph`.
  have hcont := (ManifoldTotalSpace.homeomorph G₂ P₂).symm.continuous.comp
    (hsm.continuous.comp (ManifoldTotalSpace.homeomorph G₁ P₁).continuous)
  refine hcont.congr fun z ↦ ?_
  simp only [Function.comp_apply]
  rw [Homeomorph.symm_apply_apply, Homeomorph.symm_apply_apply]

end PrincipalFromLocalSections

end Papers.arxiv_math_ph_0106007
