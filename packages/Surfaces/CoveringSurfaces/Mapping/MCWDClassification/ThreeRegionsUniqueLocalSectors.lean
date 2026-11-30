module
public import MCWDClassification.ConnectedSectorOccupation
public import MCWDClassification.ComplexOriginalStarSectorIncidence
public import Mathlib.Data.Set.Card
@[expose] public section
noncomputable section
open Set Function Metric
namespace MCWDClassification
/-- THREE genuine disjoint open regions approaching a hub exhaust an
at-most-three-sector local complement by ONE sector each. Occupied labels
and exact local equality are DERIVED from frontier support/connectedness;
no sector assignment or one-gap conclusion is an input. -/
theorem three_regions_unique_local_sectors
    {κ : Type*} (P : Set κ) (hP : P.Finite) (hcard : P.ncard ≤ 3)
    (Q : κ → Set ℂ) (hQc : ∀ i ∈ P,IsConnected (Q i))
    {p : ℂ} {r : ℝ} (hr : 0 < r) (B : Set ℂ)
    (hcover : (⋃ i ∈ P,Q i) = ball p r \ B)
    (U : Fin 3 → Set ℂ) (hU : ∀ j,IsOpen (U j))
    (hdis : Pairwise (Disjoint on U)) (happroach : ∀ j,p ∈ closure (U j))
    (hUB : ∀ j,U j ∩ ball p r ⊆ ball p r \ B)
    (hfront : ∀ j,frontier (U j) ∩ ball p r ⊆ B) :
    ∃ i : Fin 3 → κ,Injective i ∧ (∀ j,i j ∈ P) ∧
      ∀ j,U j ∩ ball p r = Q (i j) := by
  classical
  have hQD (i : κ) (hi : i ∈ P) : Q i ⊆ ball p r \ B := by
    intro z hz
    rw [←hcover]
    exact mem_iUnion₂.mpr ⟨i,hi,hz⟩
  have hchoice (j : Fin 3) : ∃ i,i ∈ P ∧ Q i ⊆ U j := by
    obtain ⟨w,hwb,hwU⟩ := mem_closure_iff.mp (happroach j) (ball p r) isOpen_ball (mem_ball_self hr)
    have hwD := hUB j ⟨hwU,hwb⟩
    rw [←hcover] at hwD
    obtain ⟨i,hi,hwQ⟩ := mem_iUnion₂.mp hwD
    have hav : Disjoint (Q i) (frontier (U j)) := by
      apply disjoint_left.mpr
      intro z hz hzf
      exact (hQD i hi hz).2 (hfront j ⟨hzf,(hQD i hi hz).1⟩)
    refine ⟨i,hi,?_⟩
    rcases preconnected_frontier_avoidance_dichotomy (hQc i hi).isPreconnected hav with h | h
    · simpa only [(hU j).interior_eq] using h
    · exact False.elim ((interior_subset (h hwQ)) hwU)
  choose i hi hQU using hchoice
  have hinj : Injective i := by
    intro j k he
    by_contra hne
    obtain ⟨z,hz⟩ := (hQc (i j) (hi j)).nonempty
    exact disjoint_left.mp (hdis hne) (hQU j hz) (hQU k (he ▸ hz))
  have hsub : range i ⊆ P := by rintro z ⟨j,rfl⟩;exact hi j
  have heq : range i = P := Set.eq_of_subset_of_ncard_le hsub
    (by simpa only [Set.ncard_range_of_injective hinj,Nat.card_eq_fintype_card,Fintype.card_fin] using hcard) hP
  refine ⟨i,hinj,hi,?_⟩
  intro j
  apply subset_antisymm
  · rintro z ⟨hzU,hzb⟩
    have hzD := hUB j ⟨hzU,hzb⟩
    rw [←hcover] at hzD
    obtain ⟨k,hk,hzQ⟩ := mem_iUnion₂.mp hzD
    obtain ⟨l,rfl⟩ := heq.symm ▸ hk
    have hlj : l = j := by
      by_contra hne
      exact disjoint_left.mp (hdis hne) (hQU l hzQ) hzU
    rwa [hlj] at hzQ
  · intro z hz
    exact ⟨hQU j hz,(hQD (i j) (hi j) hz).1⟩
end MCWDClassification
