module
public import MCWDClassification.CoordinateArcEndpointJoin

@[expose] public section
open Set Function
namespace MCWDClassification

/--Source: source/MCWD.pdf.                       
                                                                     
                                                               -/
theorem projected_join_contains_local_level_slice
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (π : X → Y) (hπ : IsOpenMap π) (e : X → X)
    (hπe : ∀ x, π (e x) = π x)
    (u : Y → ℝ) (q : X → ℂ) (hu : ∀ x, u (π x) = (q x).im)
    (A V : Set X) (x : X) (hV : IsOpen V) (hx : x ∈ V)
    (hslice : {z | (q z).im = (q x).im} ∩ V ⊆ A ∪ e '' A) :
    ∃ W : Set Y, IsOpen W ∧ π x ∈ W ∧
      {y | u y = u (π x)} ∩ W ⊆ π '' A := by
  refine ⟨π '' V, hπ V hV, ⟨x, hx, rfl⟩, ?_⟩
  rintro y ⟨hy, z, hz, rfl⟩
  have hlevel : (q z).im = (q x).im := by simpa only [mem_ofPred_eq, hu] using hy
  rcases hslice ⟨hlevel, hz⟩ with ha | ⟨a, ha, rfl⟩
  · exact ⟨z, ha, rfl⟩
  · exact ⟨a, ha, (hπe a).symm⟩

end MCWDClassification

