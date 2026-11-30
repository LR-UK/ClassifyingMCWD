module
public import MCWDClassification.FiniteDiscHoleFamilyOperations

@[expose] public section
open Set Metric
namespace MCWDClassification.FiniteDiscHoleFamily

/-- The support difference formula also holds for two subfamilies of one
common disjoint family; neither subfamily needs to contain the other. -/
theorem support_difference_of_common_extension (F G E : FiniteDiscHoleFamily)
    (hFE : F.holes ⊆ E.holes) (hGE : G.holes ⊆ E.holes) :
    (F.difference G).support = F.support \ G.support := by
  classical
  ext z
  constructor
  · intro hz
    obtain ⟨A, hA, hzA⟩ := ((F.difference G).mem_support z).mp hz
    have hAF := (Finset.mem_sdiff.mp hA).1
    have hAG := (Finset.mem_sdiff.mp hA).2
    refine ⟨F.member_subset_support hAF hzA, ?_⟩
    intro hzG
    obtain ⟨B, hB, hzB⟩ := (G.mem_support z).mp hzG
    by_cases hAB : A = B
    · exact hAG (hAB ▸ hB)
    · exact disjoint_left.mp (E.disjoint A (hFE hAF) B (hGE hB) hAB) hzA hzB
  · rintro ⟨hzF, hzG⟩
    obtain ⟨A, hA, hzA⟩ := (F.mem_support z).mp hzF
    have hn : A ∉ G.holes := fun h => hzG (G.member_subset_support h hzA)
    exact ((F.difference G).mem_support z).mpr
      ⟨A, Finset.mem_sdiff.mpr ⟨hA, hn⟩, hzA⟩

end MCWDClassification.FiniteDiscHoleFamily
