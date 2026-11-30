module
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Baire.CompleteMetrizable
public import Mathlib.Topology.MetricSpace.Thickening
public import Mathlib.Topology.Homeomorph.Lemmas
public import Mathlib.Topology.Algebra.Group.Basic

@[expose] public section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Metric Topology
namespace MCWDClassification

variable {E : Type*} [NormedAddCommGroup E] [BaireSpace E]

/-- Arbitrarily small translations of an open domain in a normed additive Baire group have frontier
avoiding any given countable set. The forbidden translations are a
countable union of closed empty-interior reflected frontiers; Mathlib's
Baire theorem supplies a translation outside that union. -/
theorem exists_small_translation_frontier_avoiding_countable
    {U N : Set E} (hU : IsOpen U) (hN : N.Countable) {r : ℝ} (hr : 0 < r) :
    ∃ a : E, ‖a‖ < r ∧ Disjoint ((Homeomorph.addRight a) '' frontier U) N := by
  classical
  let : Countable N := hN.to_subtype
  let H : N → E ≃ₜ E := fun p => (Homeomorph.neg E).trans (Homeomorph.addLeft (p : E))
  let F : N → Set E := fun p => (H p) '' frontier U
  have hFI : interior (frontier U) = ∅ := by
    simpa only [frontier_compl] using interior_frontier hU.isClosed_compl
  have hclosed (p : N) : IsClosed (F p) := (H p).isClosedMap _ isClosed_frontier
  have hdense (p : N) : Dense (F p)ᶜ := by
    apply interior_eq_empty_iff_dense_compl.mp
    change interior ((H p) '' frontier U) = ∅
    rw [← (H p).image_interior, hFI, image_empty]
  have hd : Dense (⋂ p : N, (F p)ᶜ) :=
    dense_iInter_of_isOpen (fun p => (hclosed p).isOpen_compl) hdense
  obtain ⟨a, ha, haF⟩ := hd.inter_open_nonempty (ball (0 : E) r) isOpen_ball (nonempty_ball.mpr hr)
  refine ⟨a, mem_ball_zero_iff.mp ha, disjoint_left.mpr ?_⟩
  intro p hp hpN
  obtain ⟨z, hz, hza⟩ := hp
  apply (mem_iInter.mp haF ⟨p, hpN⟩)
  refine ⟨z, hz, ?_⟩
  change p + -z = a
  change z + a = p at hza
  rw [← hza]
  abel

/-- Countable boundary avoidance preserves the prescribed compact seed and
relatively compact containment. The SAME translated domain is used for
all three conclusions; no countable-avoidance hypothesis is assumed. -/
theorem exists_small_translation_preserving_compact_seed_and_containment
    {K U G N : Set E} (hK : IsCompact K) (hU : IsOpen U)
    (hKU : K ⊆ U) (hUc : IsCompact (closure U))
    (hG : IsOpen G) (hUG : closure U ⊆ G) (hN : N.Countable)
    {r : ℝ} (hr : 0 < r) :
    ∃ a : E, ‖a‖ < r ∧ K ⊆ (Homeomorph.addRight a) '' U ∧
      closure ((Homeomorph.addRight a) '' U) ⊆ G ∧
      Disjoint (frontier ((Homeomorph.addRight a) '' U)) N := by
  obtain ⟨ε, hε, hεK⟩ := hK.exists_thickening_subset_open hU hKU
  obtain ⟨δ, hδ, hδG⟩ := hUc.exists_thickening_subset_open hG hUG
  obtain ⟨a, ha, havoid⟩ := exists_small_translation_frontier_avoiding_countable hU hN
    (lt_min hr (lt_min hε hδ))
  have haR : ‖a‖ < r := lt_of_lt_of_le ha (min_le_left _ _)
  have haε : ‖a‖ < ε := lt_of_lt_of_le ha ((min_le_right _ _).trans (min_le_left _ _))
  have haδ : ‖a‖ < δ := lt_of_lt_of_le ha ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨a, haR, ?_, ?_, ?_⟩
  · intro z hz
    refine ⟨z - a, hεK (mem_thickening_iff.mpr ⟨z, hz, ?_⟩), ?_⟩
    · simpa [dist_eq_norm] using haε
    · change z - a + a = z
      abel
  · rw [← (Homeomorph.addRight a).image_closure]
    rintro z ⟨w, hw, rfl⟩
    apply hδG
    refine mem_thickening_iff.mpr ⟨w, hw, ?_⟩
    simpa [dist_eq_norm] using haδ
  · rwa [← (Homeomorph.addRight a).image_frontier]

end MCWDClassification
