module
public import TauCeti.Topology.JordanCurve.Basic
public import Mathlib.Topology.Sets.Closeds
@[expose] public section
noncomputable section
open Set
namespace MCWDClassification
/-- Accumulation of the actual peripheral part, together with the finite
disjoint Jordan family, derives TWO outside points on every component which
is not wholly inside the target. This excludes a one-point punctured-loop
case without assuming a relative crosscut decomposition. -/
theorem finite_jordan_family_two_outside_points_of_peripheral_accumulation
    {Ω K : Set ℂ} (hΩ : IsOpen Ω) (J : Finset (Set ℂ))
    (hcover : (⋃ C ∈ J,C) = K) (hJ : ∀ C ∈ J,TauCeti.IsJordanCurve C)
    (hdis : ∀ C ∈ J,∀ D ∈ J,C ≠ D → Disjoint C D)
    (haccum : ∀ p ∈ K,p ∉ Ω → p ∈ closure ((K ∩ frontier Ω) \ {p})) :
    ∀ C ∈ J,C ⊆ Ω ∨ ∃ p ∈ C \ Ω,∃ q ∈ C \ Ω,p ≠ q := by
  classical
  intro C hC
  by_cases hsub : C ⊆ Ω
  · exact Or.inl hsub
  · obtain ⟨p,hpC,hpΩ⟩ := Set.not_subset.mp hsub
    have hpK : p ∈ K := hcover ▸ mem_iUnion₂.mpr ⟨C,hC,hpC⟩
    let B := ⋃ D ∈ J.erase C,D
    have hB : IsClosed B := isClosed_biUnion_finset (fun D hD => (hJ D (Finset.mem_of_mem_erase hD)).isClosed)
    have hpB : p ∉ B := by
      intro hp
      obtain ⟨D,hD,hpD⟩ := mem_iUnion₂.mp hp
      exact disjoint_left.mp (hdis C hC D (Finset.mem_of_mem_erase hD) (Finset.ne_of_mem_erase hD).symm) hpC hpD
    obtain ⟨q,hqB,hq⟩ := _root_.mem_closure_iff.mp (haccum p hpK hpΩ) Bᶜ hB.isOpen_compl hpB
    have hqC : q ∈ C := by
      obtain ⟨D,hD,hqD⟩ := mem_iUnion₂.mp (hcover.symm ▸ hq.1.1)
      by_cases hDC : D = C
      · exact hDC ▸ hqD
      · exact False.elim (hqB (mem_iUnion₂.mpr ⟨D,Finset.mem_erase.mpr ⟨hDC,hD⟩,hqD⟩))
    exact Or.inr ⟨p,⟨hpC,hpΩ⟩,q,⟨hqC,(hΩ.frontier_eq ▸ hq.1.2).2⟩,
      fun hpq => hq.2 (show q ∈ ({p} : Set ℂ) from hpq.symm)⟩
end MCWDClassification
