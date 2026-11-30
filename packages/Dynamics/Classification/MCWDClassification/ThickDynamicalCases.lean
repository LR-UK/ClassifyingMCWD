module
public import MCWDClassification.ThickSemiContraction
public import MCWDClassification.ThickLocalEventualIsometry
public import MCWDClassification.ContractingSystems

@[expose] public section
open Set Filter AreaDeficit.Surfaces
open scoped Topology
noncomputable section
namespace MCWDClassification.HyperbolicSystem

/-- The exhaustive infinitesimal cases used in the opening case split of
Theorem 6.1. Proposition 3.3 supplies independence of the basepoint. -/
theorem infinitesimal_cases (F : HyperbolicSystem) :
    F.InfinitesimallyContracting ∨ F.InfinitesimallySemiContracting ∨
      F.InfinitesimallyEventuallyIsometric := by
  let z : F.U 0 := Classical.choice inferInstance
  by_cases hs : Summable (fun n => 1 - F.distortion n z)
  · by_cases hi : Set.Infinite {n | F.distortion n z < 1}
    · exact Or.inr (Or.inl ((F.infinitesimallySemiContracting_iff_at z).mpr ⟨hs, hi⟩))
    · apply Or.inr ∘ Or.inr
      apply (F.infinitesimallyEventuallyIsometric_iff_at z).mpr
      have hf : Set.Finite {n | F.distortion n z < 1} := Set.not_infinite.mp hi
      obtain ⟨N, hN⟩ := hf.bddAbove
      refine ⟨N + 1, fun n hn => ?_⟩
      apply le_antisymm (F.distortion_le_one n z)
      apply le_of_not_gt
      intro hlt
      have h := hN hlt
      omega
  · apply Or.inl
    apply (F.infinitesimallyContracting_iff_at z).mpr
    exact (not_summable_iff_tendsto_nat_atTop_of_nonneg
      (fun n => F.distortion_defect_nonneg n z)).mp hs

/--Source: source/MCWD.pdf.                    
                                                                        
                                                    
                                                                   -/
theorem thick_dynamical_cases (F : HyperbolicSystem) (hthick : F.EssentiallyThick) :
    (F.InfinitesimallyContracting ∧ F.GloballyContracting) ∨
    (F.InfinitesimallySemiContracting ∧ F.GloballySemiContracting) ∨
    (F.InfinitesimallyEventuallyIsometric ∧ F.LocallyEventuallyIsometric) := by
  rcases F.infinitesimal_cases with hc | hs | hi
  · exact Or.inl ⟨hc, F.globallyContracting_of_infinitesimallyContracting hc⟩
  · exact Or.inr (Or.inl ⟨hs, F.globallySemiContracting_of_thick hs hthick⟩)
  · let z : F.U 0 := Classical.choice inferInstance
    obtain ⟨P⟩ := nonempty_preferredDiscLift F z
    exact Or.inr (Or.inr ⟨hi, P.locallyEventuallyIsometric_of_thick hi hthick⟩)

end MCWDClassification.HyperbolicSystem
