module
public import MCWDClassification.CompactComplementComponents
public import Mathlib.SetTheory.Cardinal.Embedding
public import Mathlib.Data.ENat.Lattice

@[expose] public section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Filter Topology
namespace MCWDClassification

/-- Every finite number of distinct limiting compact-complement components
is witnessed by at least that many components at one finite stage. -/
theorem exists_component_card_stage_of_nat_le_intersection
    {X : Type*} [TopologicalSpace X] [T2Space X]
    (C : ℕ → Set X) (hmono : Antitone C) (hcompact : ∀ n, IsCompact (C n))
    {k : ℕ} (hk : (k : ℕ∞) ≤ ENat.card (ConnectedComponents ↥(⋂ n, C n))) :
    ∃ n, (k : ℕ∞) ≤ ENat.card (ConnectedComponents ↥(C n)) := by
  classical
  let P := ⋂ n, C n
  obtain ⟨b, _⟩ := Fin.Embedding.exists_embedding_disjoint_range_of_add_le_ENat_card
    (s := (∅ : Set (ConnectedComponents P))) (n := k) (by simpa using hk)
  choose p hp using fun i : Fin k => ConnectedComponents.surjective_coe (b i)
  have hpmem (i : Fin k) (n : ℕ) : (p i : X) ∈ C n := mem_iInter.mp (p i).property n
  have hsep : ∀ i j : Fin k, i ≠ j →
      (p i : X) ∉ connectedComponentIn P (p j : X) := by
    intro i j hij hmem
    rw [connectedComponentIn_eq_image (p j).property] at hmem
    obtain ⟨z, hz, hzp⟩ := hmem
    have heq : z = p i := Subtype.ext hzp
    rw [heq] at hz
    have hmk := ConnectedComponents.coe_eq_coe'.mpr hz
    exact hij (b.injective ((hp i).symm.trans (hmk.trans (hp j))))
  obtain ⟨N, hN⟩ := finite_component_witnesses_eventually_separated
    C hmono hcompact (fun i => (p i : X)) hpmem hsep
  let q : Fin k → ConnectedComponents ↥(C N) := fun i =>
    ConnectedComponents.mk ⟨(p i : X), hpmem i N⟩
  have hqi : Injective q := by
    intro i j heq
    by_contra hij
    apply hN N le_rfl i j hij
    have hmem := ConnectedComponents.coe_eq_coe'.mp heq
    rw [connectedComponentIn_eq_image (hpmem j N)]
    exact ⟨⟨(p i : X), hpmem i N⟩, hmem, rfl⟩
  refine ⟨N, ?_⟩
  simpa only [ENat.card_eq_coe_fintype_card, Fintype.card_fin] using
    ENat.card_le_card_of_injective hqi

/-- The true limiting compact-complement connectivity is bounded by the
supremum of the actual finite-stage connectivities, including the infinite
case; no finite proxy or truncated natural-cardinality conversion is used. -/
theorem component_card_intersection_le_iSup_of_antitone_compact
    {X : Type*} [TopologicalSpace X] [T2Space X]
    (C : ℕ → Set X) (hmono : Antitone C) (hcompact : ∀ n, IsCompact (C n)) :
    ENat.card (ConnectedComponents ↥(⋂ n, C n)) ≤
      ⨆ n, ENat.card (ConnectedComponents ↥(C n)) := by
  have hfinite : ∀ k : ℕ, (k : ℕ∞) ≤ ENat.card (ConnectedComponents ↥(⋂ n, C n)) →
      (k : ℕ∞) ≤ ⨆ n, ENat.card (ConnectedComponents ↥(C n)) := by
    intro k hk
    obtain ⟨n, hn⟩ := exists_component_card_stage_of_nat_le_intersection C hmono hcompact hk
    exact hn.trans (le_iSup (fun m => ENat.card (ConnectedComponents ↥(C m))) n)
  by_cases htop : ENat.card (ConnectedComponents ↥(⋂ n, C n)) = ⊤
  · rw [htop, ← ENat.iSup_natCast]
    exact iSup_le (fun k => hfinite k (htop ▸ le_top))
  · obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp htop
    rw [← hk]
    exact hfinite k hk.le

/-- Compact complementary-component witnesses give exact connectivity
cofinality. This combines finite-witness detection with the source's
outside-domain witness argument, retaining the actual component spaces. -/
theorem component_card_intersection_eq_iSup_of_regular_compact
    {X : Type*} [TopologicalSpace X] [T2Space X]
    (C : ℕ → Set X) (hmono : Antitone C) (hcompact : ∀ n, IsCompact (C n))
    (hwitness : ∀ n x, x ∈ C n →
      ∃ y ∈ ⋂ m, C m, y ∈ connectedComponentIn (C n) x) :
    ENat.card (ConnectedComponents ↥(⋂ n, C n)) =
      ⨆ n, ENat.card (ConnectedComponents ↥(C n)) := by
  apply le_antisymm (component_card_intersection_le_iSup_of_antitone_compact C hmono hcompact)
  apply iSup_le
  intro n
  exact connectedComponents_card_le_of_component_meets_subset (iInter_subset C n) (hwitness n)

end MCWDClassification
