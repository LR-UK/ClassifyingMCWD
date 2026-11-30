module
public import MCWDClassification.ClosedDiscGroupOrbits

@[expose] public section
open Set Topology AreaDeficit.Surfaces
noncomputable section
namespace MCWDClassification

/-- The orbit of a dense subset of a closed disc subgroup is dense in the
full group orbit. Closedness of that orbit supplies the reverse inclusion. -/
theorem closure_disc_orbit_of_dense_subset
    (S : Set DiscAut) (H : ClosedSubgroup DiscAut) (hS : closure S = (H : Set DiscAut))
    (a : unitDisc) :
    closure ((fun e : DiscAut => e.val a) '' S) = {b | ∃ e : H, e.val.val a = b} := by
  apply Subset.antisymm
  · apply closure_minimal _ (closed_discSubgroup_orbit H a)
    rintro b ⟨e, he, rfl⟩
    exact ⟨⟨e, by change e ∈ (H : Set DiscAut); rw [← hS]; exact subset_closure he⟩, rfl⟩
  · rintro b ⟨e, rfl⟩
    have hc : Continuous (fun f : DiscAut => f.val a) :=
      continuous_discAut_apply.comp (continuous_id.prodMk continuous_const)
    apply mem_closure_image hc.continuousAt
    rw [hS]
    exact e.property

end MCWDClassification


