module
public import MCWDClassification.FiniteDiscHoleFamilies

@[expose] public section
open Set Metric Function
noncomputable section
namespace MCWDClassification.FiniteDiscHoleFamily

theorem support_mono {F G : FiniteDiscHoleFamily} (h : F.holes ⊆ G.holes) :
    F.support ⊆ G.support := by
  intro z hz
  obtain ⟨A, hA, hzA⟩ := (F.mem_support z).mp hz
  exact (G.mem_support z).mpr ⟨A, h hA, hzA⟩

/-- A continuous injection on the whole finite support maps the old holes
 to a finite disjoint closed-disc family. -/
def image (F : FiniteDiscHoleFamily) (f : ℂ → ℂ)
    (hf : ContinuousOn f F.support) (hi : InjOn f F.support)
    (hm : MapsTo f F.support (ball (0 : ℂ) 1)) : FiniteDiscHoleFamily := by
  classical
  refine ⟨F.holes.image (fun A => f '' A), ?_, ?_, ?_⟩
  · intro A hA
    obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hA
    exact (F.disc B hB).image f (hf.mono (F.member_subset_support hB))
      (hi.mono (F.member_subset_support hB))
  · intro A hA
    obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hA
    rintro z ⟨x, hx, rfl⟩
    exact hm (F.member_subset_support hB hx)
  · intro A hA B hB hAB
    obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hA
    obtain ⟨D, hD, rfl⟩ := Finset.mem_image.mp hB
    have hCD : C ≠ D := fun h => hAB (congrArg (fun S => f '' S) h)
    apply disjoint_left.mpr
    rintro z ⟨x, hx, hxz⟩ ⟨y, hy, hyz⟩
    have hxy := hi (F.member_subset_support hC hx) (F.member_subset_support hD hy)
      (hxz.trans hyz.symm)
    exact disjoint_left.mp (F.disjoint C hC D hD hCD) hx (hxy ▸ hy)

@[simp] theorem support_image (F : FiniteDiscHoleFamily) (f : ℂ → ℂ)
    (hf : ContinuousOn f F.support) (hi : InjOn f F.support)
    (hm : MapsTo f F.support (ball (0 : ℂ) 1)) :
    (F.image f hf hi hm).support = f '' F.support := by
  classical
  ext z
  constructor
  · intro hz
    obtain ⟨A, hA, hzA⟩ := ((F.image f hf hi hm).mem_support z).mp hz
    obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hA
    obtain ⟨x, hx, rfl⟩ := hzA
    exact ⟨x, F.member_subset_support hB hx, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨A, hA, hxA⟩ := (F.mem_support x).mp hx
    exact ((F.image f hf hi hm).mem_support _).mpr
      ⟨f '' A, Finset.mem_image.mpr ⟨A, hA, rfl⟩, mem_image_of_mem f hxA⟩

/-- Retain exactly the listed components that were not in an old subfamily. -/
def difference (F G : FiniteDiscHoleFamily) : FiniteDiscHoleFamily := by
  classical
  refine ⟨F.holes \ G.holes, ?_, ?_, ?_⟩
  · intro A hA
    exact F.disc A (Finset.mem_sdiff.mp hA).1
  · intro A hA
    exact F.inside A (Finset.mem_sdiff.mp hA).1
  · intro A hA B hB hAB
    exact F.disjoint A (Finset.mem_sdiff.mp hA).1 B (Finset.mem_sdiff.mp hB).1 hAB

/-- Component persistence makes the finite-family difference equal the
 literal set difference of supports. -/
theorem support_difference (F G : FiniteDiscHoleFamily) (hGF : G.holes ⊆ F.holes) :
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
    · exact disjoint_left.mp (F.disjoint A hAF B (hGF hB) hAB) hzA hzB
  · rintro ⟨hzF, hzG⟩
    obtain ⟨A, hA, hzA⟩ := (F.mem_support z).mp hzF
    have hn : A ∉ G.holes := fun h => hzG (G.member_subset_support h hzA)
    exact ((F.difference G).mem_support z).mpr
      ⟨A, Finset.mem_sdiff.mpr ⟨hA, hn⟩, hzA⟩

@[simp] theorem support_singleton (A : Set ℂ) (hA : IsClosedTopologicalDisc A)
    (hAD : A ⊆ ball (0 : ℂ) 1) : (singleton A hA hAD).support = A := by
  simp [support, singleton]

theorem support_old_union_difference (F G : FiniteDiscHoleFamily)
    (hGF : G.holes ⊆ F.holes) : G.support ∪ (F.difference G).support = F.support := by
  rw [support_difference F G hGF]
  ext z
  constructor
  · rintro (hz | hz)
    · exact support_mono hGF hz
    · exact hz.1
  · intro hz
    by_cases hzG : z ∈ G.support
    · exact Or.inl hzG
    · exact Or.inr ⟨hz, hzG⟩

end MCWDClassification.FiniteDiscHoleFamily
