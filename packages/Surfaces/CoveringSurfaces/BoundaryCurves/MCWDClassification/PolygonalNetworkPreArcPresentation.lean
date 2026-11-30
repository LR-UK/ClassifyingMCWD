module
public import MCWDClassification.PolygonalArcInteriorVertexGerms
@[expose] public section
noncomputable section
open Set Function Schoenflies
namespace MCWDClassification
/-- The actual finite polygonal target cuts admit ordered PreArc
presentations on the SAME carriers/endpoints. No new cut is selected. -/
theorem polygonal_network_exists_preArc_presentations
    {ι : Type*} (H : ℂ ≃ₜ Plane) (A : ι → Set ℂ) (p q : ι → ℂ)
    (hpoly : ∀ i,IsPolygonal (H '' A i))
    (harc : ∀ i,IsArcBetween (H '' A i) (H (p i)) (H (q i))) :
    ∃ m : ι → ℕ,∃ B : ∀ i,PreArc (m i),∀ i,
      H '' A i = (B i).carrier ∧ (B i).vertex 0 = H (p i) ∧
        (B i).vertex (m i+1) = H (q i) := by
  have hex (i : ι) := exists_preArc_of_isArcBetween (harc i) (hpoly i)
  choose m B hcar h0 h1 using hex
  exact ⟨m,B,fun i => ⟨(hcar i).symm,h0 i,h1 i⟩⟩
end MCWDClassification
