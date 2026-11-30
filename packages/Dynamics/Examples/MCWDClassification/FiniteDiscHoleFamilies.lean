module
public import MCWDClassification.ClosedTopologicalDiscs
public import MCWDClassification.ConnectedClosedUnionComponents

@[expose] public section
open Set Metric
noncomputable section
namespace MCWDClassification

/-- A finite disjoint family of closed topological discs inside the unit
disc. These are the deleted components in the finite stages of 7.1. -/
structure FiniteDiscHoleFamily where
  holes : Finset (Set ℂ)
  disc : ∀ A ∈ holes, IsClosedTopologicalDisc A
  inside : ∀ A ∈ holes, A ⊆ ball (0 : ℂ) 1
  disjoint : ∀ A ∈ holes, ∀ B ∈ holes, A ≠ B → Disjoint A B

namespace FiniteDiscHoleFamily

def support (F : FiniteDiscHoleFamily) : Set ℂ := ⋃ A ∈ F.holes, A

@[simp] theorem mem_support (F : FiniteDiscHoleFamily) (z : ℂ) :
    z ∈ F.support ↔ ∃ A ∈ F.holes, z ∈ A := by simp [support]

theorem member_subset_support (F : FiniteDiscHoleFamily) {A : Set ℂ} (hA : A ∈ F.holes) :
    A ⊆ F.support := fun z hz => (F.mem_support z).mpr ⟨A, hA, hz⟩

theorem support_subset_disc (F : FiniteDiscHoleFamily) : F.support ⊆ ball (0 : ℂ) 1 := by
  intro z hz
  obtain ⟨A, hA, hzA⟩ := (F.mem_support z).mp hz
  exact F.inside A hA hzA

theorem isCompact_support (F : FiniteDiscHoleFamily) : IsCompact F.support :=
  F.holes.isCompact_biUnion (fun A hA => (F.disc A hA).isCompact)

/-- Every listed hole is an entire connected component of the finite union. -/
theorem component (F : FiniteDiscHoleFamily) {A : Set ℂ} (hA : A ∈ F.holes)
    {x : ℂ} (hx : x ∈ A) : connectedComponentIn F.support x = A := by
  classical
  let R := ⋃ B ∈ F.holes.erase A, B
  have hR : IsCompact R := (F.holes.erase A).isCompact_biUnion
    (fun B hB => (F.disc B (Finset.mem_erase.mp hB).2).isCompact)
  have hsup : F.support = A ∪ R := by
    ext z
    constructor
    · intro hz
      obtain ⟨B, hB, hzB⟩ := (F.mem_support z).mp hz
      by_cases hBA : B = A
      · exact Or.inl (hBA ▸ hzB)
      · exact Or.inr (mem_iUnion.mpr ⟨B, mem_iUnion.mpr
          ⟨Finset.mem_erase.mpr ⟨hBA, hB⟩, hzB⟩⟩)
    · rintro (hz | hz)
      · exact F.member_subset_support hA hz
      · obtain ⟨B, hB⟩ := mem_iUnion.mp hz
        obtain ⟨hBF, hzB⟩ := mem_iUnion.mp hB
        exact F.member_subset_support (Finset.mem_erase.mp hBF).2 hzB
  have hd : Disjoint A R := by
    apply disjoint_left.mpr
    intro z hzA hzR
    obtain ⟨B, hB⟩ := mem_iUnion.mp hzR
    obtain ⟨hBF, hzB⟩ := mem_iUnion.mp hB
    exact disjoint_left.mp
      (F.disjoint A hA B (Finset.mem_erase.mp hBF).2
        (Finset.mem_erase.mp hBF).1.symm) hzA hzB
  rw [hsup]
  exact connectedComponentIn_union_disjoint_closed (F.disc A hA).isCompact.isClosed
    hR.isClosed hd (F.disc A hA).isConnected.isPreconnected hx

def empty : FiniteDiscHoleFamily where
  holes := ∅
  disc := by simp
  inside := by simp
  disjoint := by simp

@[simp] theorem support_empty : empty.support = ∅ := by simp [support, empty]

def singleton (A : Set ℂ) (hA : IsClosedTopologicalDisc A) (hAD : A ⊆ ball 0 1) :
    FiniteDiscHoleFamily where
  holes := {A}
  disc := by intro B hB; obtain rfl := Finset.mem_singleton.mp hB; exact hA
  inside := by intro B hB; obtain rfl := Finset.mem_singleton.mp hB; exact hAD
  disjoint := by
    intro B hB C hC hBC
    obtain rfl := Finset.mem_singleton.mp hB
    obtain rfl := Finset.mem_singleton.mp hC
    exact (hBC rfl).elim

/-- Add a disjoint new finite family while retaining every old component. -/
def union (F G : FiniteDiscHoleFamily) (hd : Disjoint F.support G.support) :
    FiniteDiscHoleFamily := by
  classical
  refine ⟨F.holes ∪ G.holes, ?_, ?_, ?_⟩
  · intro A hA
    rcases Finset.mem_union.mp hA with hA | hA
    · exact F.disc A hA
    · exact G.disc A hA
  · intro A hA
    rcases Finset.mem_union.mp hA with hA | hA
    · exact F.inside A hA
    · exact G.inside A hA
  · intro A hA B hB hAB
    rcases Finset.mem_union.mp hA with hA | hA <;>
      rcases Finset.mem_union.mp hB with hB | hB
    · exact F.disjoint A hA B hB hAB
    · exact hd.mono (F.member_subset_support hA) (G.member_subset_support hB)
    · exact hd.symm.mono (G.member_subset_support hA) (F.member_subset_support hB)
    · exact G.disjoint A hA B hB hAB

@[simp] theorem support_union (F G : FiniteDiscHoleFamily) (hd : Disjoint F.support G.support) :
    (F.union G hd).support = F.support ∪ G.support := by
  ext z
  simp [support, union, Finset.mem_union]
  aesop

end FiniteDiscHoleFamily
end MCWDClassification
