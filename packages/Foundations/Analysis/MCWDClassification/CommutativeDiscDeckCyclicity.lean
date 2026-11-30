module
public import MCWDClassification.Prop52FuchsianCyclicCentralizer
public import MCWDClassification.DeckTorsionFree

@[expose] public section
noncomputable section
open Set Function AreaDeficit.Surfaces
open scoped Manifold
namespace MCWDClassification

/-- The checked cyclic-centralizer theorem implies that a commuting
 torsion-free Fuchsian group is cyclic, including the trivial group. -/
theorem fuchsian_isCyclic_of_pairwise_commute
    (H : ClosedSubgroup DiscAut) (hH : IsTorsionFreeFuchsian H)
    (hc : ∀ a b : H, Commute a.val b.val) : IsCyclic H := by
  classical
  by_cases hn : ∃ a : H, a ≠ 1
  · obtain ⟨a, ha⟩ := hn
    obtain ⟨K, hK, hcyc⟩ := prop52_fuchsian_centralizer_cyclic H hH a ha
    let : IsCyclic K := hcyc
    have hHK : H.toSubgroup ≤ K.toSubgroup := by
      intro b hb
      change b ∈ (K : Set DiscAut)
      rw [hK]
      exact ⟨hb, hc a ⟨b, hb⟩⟩
    exact Subgroup.isCyclic_of_le hHK
  · have hall : ∀ a : H, a = 1 := by
      intro a
      by_contra ha
      exact hn ⟨a, ha⟩
    let : Subsingleton H := ⟨fun a b => (hall a).trans (hall b).symm⟩
    infer_instance

/-- For an actual holomorphic disc cover, pairwise commutation is sufficient
 for cyclicity. No planar-connectivity-to-commutation assertion is assumed
 or proved by this adapter. -/
theorem discDeckGroup_isCyclic_of_pairwise_commute
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
    [IsManifold 𝓘(ℂ) 1 M] (p : DiscCover M)
    (hc : ∀ a b : discDeckGroup p, Commute a.val b.val) :
    IsCyclic (discDeckGroup p) :=
  fuchsian_isCyclic_of_pairwise_commute (discDeckClosedSubgroup p)
    ⟨discDeckGroup_discrete p, discDeckGroup_torsionFree p⟩ hc

end MCWDClassification
