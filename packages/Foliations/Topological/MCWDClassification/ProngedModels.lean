module
public import MCWDClassification.PathConnectedLeafPartitions
public import Mathlib.Analysis.Complex.OpenMapping
public import Mathlib.Topology.Connected.PathConnected
public import Mathlib.Topology.OpenPartialHomeomorph.Defs
public import Mathlib.Analysis.Convex.PathConnected
public import Mathlib.Topology.Separation.Connected
public import Mathlib.Tactic

/-! # Pronged local models for singular foliations
Source: source/MCWD.pdf, Section 2. The one-pronged model is the squaring
image of a centred open unit square. Power-pullback leaves are path components.
-/
@[expose] public section
open Set
noncomputable section
namespace MCWDClassification.ProngedModels

/-- An open unit square centred at the distinguished model point 0. -/
def modelSquare : Set ℂ := {z | |z.re| < (1 : ℝ) ∧ |z.im| < (1 : ℝ)}

theorem zero_mem_modelSquare : (0 : ℂ) ∈ modelSquare := by
  norm_num [modelSquare]

theorem neg_mem_modelSquare {z : ℂ} (hz : z ∈ modelSquare) : -z ∈ modelSquare := by
  simpa only [modelSquare, mem_ofPred_eq, Complex.neg_re, Complex.neg_im, abs_neg] using hz

theorem isOpen_modelSquare : IsOpen modelSquare :=
  (isOpen_lt (continuous_abs.comp Complex.continuous_re) continuous_const).inter
    (isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const)

/-- Domain of the author's one-pronged model, the square's image under squaring. -/
def oneProngDomain : Set ℂ := (fun z : ℂ => z ^ 2) '' modelSquare

/-- Two image points belong to the same image of a horizontal square leaf. -/
def oneProngRelated (z w : ℂ) : Prop :=
  ∃ a ∈ modelSquare, ∃ b ∈ modelSquare,
    a ^ 2 = z ∧ b ^ 2 = w ∧ a.im = b.im

theorem oneProngRelated_refl {z : ℂ} (hz : z ∈ oneProngDomain) :
    oneProngRelated z z := by
  obtain ⟨a, ha, rfl⟩ := hz
  exact ⟨a, ha, a, ha, rfl, rfl, rfl⟩

theorem oneProngRelated_symm {z w : ℂ} (h : oneProngRelated z w) :
    oneProngRelated w z := by
  obtain ⟨a, ha, b, hb, haz, hbw, him⟩ := h
  exact ⟨b, hb, a, ha, hbw, haz, him.symm⟩

theorem eq_or_eq_neg_of_sq_eq_sq {a b : ℂ} (h : a ^ 2 = b ^ 2) :
    a = b ∨ a = -b := by
  have hp : (a - b) * (a + b) = 0 := by
    calc
      (a - b) * (a + b) = a ^ 2 - b ^ 2 := by ring
      _ = 0 := sub_eq_zero.mpr h
  obtain h | h := mul_eq_zero.mp hp
  · exact Or.inl (sub_eq_zero.mp h)
  · exact Or.inr (eq_neg_iff_add_eq_zero.mpr h)

theorem oneProngRelated_trans {z w v : ℂ}
    (hzw : oneProngRelated z w) (hwv : oneProngRelated w v) :
    oneProngRelated z v := by
  obtain ⟨a, ha, b, hb, haz, hbw, hab⟩ := hzw
  obtain ⟨c, hc, e, he, hcw, hev, hce⟩ := hwv
  obtain h | h := eq_or_eq_neg_of_sq_eq_sq (hbw.trans hcw.symm)
  · subst c
    exact ⟨a, ha, e, he, haz, hev, hab.trans hce⟩
  · refine ⟨a, ha, -e, neg_mem_modelSquare he, haz, ?_, ?_⟩
    · simpa using hev
    · simpa only [h, Complex.neg_im, hce] using hab

theorem oneProngRelated_target_mem {z w : ℂ} (h : oneProngRelated z w) :
    w ∈ oneProngDomain := by
  obtain ⟨a, ha, b, hb, haz, hbw, him⟩ := h
  exact ⟨b, hb, hbw⟩

/-- Pullback domain under the m-th power map. Only positive m are local models. -/
def prongDomain (m : ℕ) : Set ℂ := (fun z : ℂ => z ^ m) ⁻¹' oneProngDomain

theorem isOpen_oneProngDomain : IsOpen oneProngDomain :=
  (Complex.isOpenQuotientMap_pow 2).isOpenMap modelSquare isOpen_modelSquare

theorem isOpen_prongDomain (m : ℕ) : IsOpen (prongDomain m) :=
  isOpen_oneProngDomain.preimage (continuous_id.pow m)

theorem prongDomain_two : prongDomain 2 = modelSquare := by
  ext z
  constructor
  · rintro ⟨a, ha, haz⟩
    obtain h | h := eq_or_eq_neg_of_sq_eq_sq haz
    · simpa only [← h] using ha
    · have : z = -a := by simpa using (congrArg Neg.neg h).symm
      rw [this]
      exact neg_mem_modelSquare ha
  · intro hz
    exact ⟨z, hz, rfl⟩

def rawProngLevel (m : ℕ) (z : ℂ) : Set ℂ :=
  {w | oneProngRelated (z ^ m) (w ^ m)}

/-- Pullback leaves are path-connected components, as clarified by the author. -/
def prongLeaf (m : ℕ) (z : ℂ) : Set ℂ :=
  pathComponentIn (rawProngLevel m z) z

theorem mem_prongLeaf (m : ℕ) {z : ℂ} (hz : z ∈ prongDomain m) :
    z ∈ prongLeaf m z :=
  mem_pathComponentIn_self (oneProngRelated_refl hz)

theorem isPathConnected_prongLeaf (m : ℕ) {z : ℂ} (hz : z ∈ prongDomain m) :
    IsPathConnected (prongLeaf m z) :=
  isPathConnected_pathComponentIn (oneProngRelated_refl hz)

theorem prongLeaf_subset (m : ℕ) (z : ℂ) :
    prongLeaf m z ⊆ prongDomain m := by
  intro w hw
  exact oneProngRelated_target_mem (pathComponentIn_subset (F := rawProngLevel m z) (x := z) hw)

theorem prongLeaf_eq_of_mem (m : ℕ) {z w : ℂ} (hw : w ∈ prongLeaf m z) :
    prongLeaf m z = prongLeaf m w := by
  have hzw : oneProngRelated (z ^ m) (w ^ m) := pathComponentIn_subset (F := rawProngLevel m z) (x := z) hw
  have heq : rawProngLevel m z = rawProngLevel m w := by
    ext v
    constructor
    · exact oneProngRelated_trans (oneProngRelated_symm hzw)
    · exact oneProngRelated_trans hzw
  change pathComponentIn (rawProngLevel m z) z = pathComponentIn (rawProngLevel m w) w
  rw [← heq]
  exact (pathComponentIn_congr hw).symm


theorem convex_modelSquare : Convex ℝ modelSquare := by
  have hre : Convex ℝ (Complex.reCLM ⁻¹' Ioo (-1 : ℝ) (1)) :=
    (convex_Ioo _ _).linear_preimage Complex.reCLM.toLinearMap
  have him : Convex ℝ (Complex.imCLM ⁻¹' Ioo (-1 : ℝ) (1)) :=
    (convex_Ioo _ _).linear_preimage Complex.imCLM.toLinearMap
  convert hre.inter him using 1
  ext z
  norm_num [modelSquare, abs_lt]

theorem raw_two_height {z w : ℂ} (hw : w ∈ rawProngLevel 2 z) :
    w.im = z.im ∨ w.im = -z.im := by
  obtain ⟨a, ha, b, hb, haz, hbw, him⟩ := hw
  rcases eq_or_eq_neg_of_sq_eq_sq haz with h | h <;>
    rcases eq_or_eq_neg_of_sq_eq_sq hbw with j | j
  all_goals simp only [h, j, Complex.neg_im] at him
  all_goals first | (left; linarith) | (right; linarith)

/-- The two-pronged pullback leaves are exactly the horizontal square leaves. -/
theorem prongLeaf_two {z : ℂ} (hz : z ∈ modelSquare) :
    prongLeaf 2 z = modelSquare ∩ {w | w.im = z.im} := by
  have hzD : z ∈ prongDomain 2 := by rwa [prongDomain_two]
  apply Subset.antisymm
  · intro w hw
    have hwQ : w ∈ modelSquare := by
      have := prongLeaf_subset 2 z hw
      rwa [prongDomain_two] at this
    refine ⟨hwQ, ?_⟩
    have hfinite : (Complex.im '' prongLeaf 2 z).Finite := by
      apply (show ({z.im, -z.im} : Set ℝ).Finite by simp).subset
      rintro a ⟨b, hb, rfl⟩
      have hraw : b ∈ rawProngLevel 2 z :=
        pathComponentIn_subset (F := rawProngLevel 2 z) (x := z) hb
      rcases raw_two_height hraw with h | h
      · simp [h]
      · simp [h]
    have hpre : IsPreconnected (Complex.im '' prongLeaf 2 z) :=
      (isPathConnected_prongLeaf 2 hzD).isConnected.isPreconnected.image _
        Complex.continuous_im.continuousOn
    have hsub : (Complex.im '' prongLeaf 2 z).Subsingleton := by
      intro a ha b hb
      by_contra hne
      exact hfinite.not_infinite (hpre.infinite_of_nontrivial ⟨a, ha, b, hb, hne⟩)
    exact hsub ⟨w, hw, rfl⟩ ⟨z, mem_prongLeaf 2 hzD, rfl⟩
  · intro w hw
    have hh : IsPathConnected (modelSquare ∩ {v : ℂ | v.im = z.im}) :=
      (convex_modelSquare.inter
        ((convex_singleton z.im).linear_preimage Complex.imCLM.toLinearMap)).isPathConnected
        ⟨z, hz, rfl⟩
    apply hh.subset_pathComponentIn ⟨hz, rfl⟩ _ hw
    intro v hv
    exact ⟨z, hz, v, hv.1, rfl, rfl, hv.2.symm⟩


end MCWDClassification.ProngedModels

namespace MCWDClassification

/-- A topological singular foliation: path-connected leaves and
pointed pronged charts. Local plaques use path components, so leaves may re-enter
a chart. Singular points and their incident arms belong to the same singular leaf. -/
structure TopologicalSingularFoliation (M : Type*) [TopologicalSpace M]
    extends PathConnectedLeafPartition M where
  local_model : ∀ x, ∃ m : ℕ, 0 < m ∧
    ∃ e : OpenPartialHomeomorph M ℂ,
      x ∈ e.source ∧ e x = 0 ∧ e.target = ProngedModels.prongDomain m ∧
      ∀ y ∈ e.source,
        e '' pathComponentIn (leaf y ∩ e.source) y = ProngedModels.prongLeaf m (e y)


end MCWDClassification
