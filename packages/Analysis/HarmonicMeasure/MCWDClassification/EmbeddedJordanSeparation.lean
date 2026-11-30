module
public import MCWDClassification.JordanSeparationBridge
public import MCWDClassification.SurfaceEnds

@[expose] public section
open Set Function
namespace MCWDClassification

/-- Pull back the two Jordan regions along an open planar embedding. Both
sides meet the embedded surface because the whole curve lies in its open image. -/
theorem jordan_separation_of_open_planar_embedding
    {X : Type*} [TopologicalSpace X] (f : X → Schoenflies.Plane)
    (hf : Topology.IsOpenEmbedding f) {C : Set X} (hC : TauCeti.IsJordanCurve C) :
    ∃ A B : Set X, IsOpen A ∧ IsOpen B ∧ A.Nonempty ∧ B.Nonempty ∧
      Disjoint A B ∧ A ∪ B = Cᶜ := by
  have hj := jordan_curve_isSeparating (hC.image hf.continuous.continuousOn hf.injective.injOn)
  have hnon : ∀ V : Set Schoenflies.Plane,
      f '' C ⊆ closure V → (f ⁻¹' V).Nonempty := by
    intro V hV
    obtain ⟨x, hx⟩ := hC.isConnected.nonempty
    have hcl := hV (mem_image_of_mem f hx)
    obtain ⟨y, hyrange, hyV⟩ := mem_closure_iff.mp hcl (range f) hf.isOpen_range ⟨x, rfl⟩
    obtain ⟨z, rfl⟩ := hyrange
    exact ⟨z, hyV⟩
  refine ⟨f ⁻¹' Schoenflies.inside (f '' C), f ⁻¹' Schoenflies.outside (f '' C),
    hj.isOpen_inside.preimage hf.continuous, hj.isOpen_outside.preimage hf.continuous,
    hnon _ ?_, hnon _ ?_, ?_, ?_⟩
  · intro x hx
    apply frontier_subset_closure
    rwa [hj.frontier_inside]
  · intro x hx
    apply frontier_subset_closure
    rwa [hj.frontier_outside]
  · exact Schoenflies.disjoint_inside_outside.preimage f
  · rw [← preimage_union, Schoenflies.inside_union_outside, preimage_compl,
      preimage_image_eq _ hf.injective]

/-- Every end component outside a Jordan curve lies wholly on one of its
planar sides. This transfers separation, without asserting connectedness of
either side in the surface. -/
theorem SurfaceEnd.region_on_one_side_of_open_planar_embedding
    {X : Type*} [TopologicalSpace X] (e : SurfaceEnd X)
    (f : X → Schoenflies.Plane) (hf : Topology.IsOpenEmbedding f)
    {C : Set X} (hC : TauCeti.IsJordanCurve C) :
    e.region C hC.isCompact ⊆ f ⁻¹' Schoenflies.inside (f '' C) ∨
    e.region C hC.isCompact ⊆ f ⁻¹' Schoenflies.outside (f '' C) := by
  have hj := jordan_curve_isSeparating (hC.image hf.continuous.continuousOn hf.injective.injOn)
  have hcover : e.region C hC.isCompact ⊆
      f ⁻¹' Schoenflies.inside (f '' C) ∪ f ⁻¹' Schoenflies.outside (f '' C) := by
    rw [← preimage_union, Schoenflies.inside_union_outside, preimage_compl,
      preimage_image_eq _ hf.injective]
    exact e.region_subset_compl C hC.isCompact
  obtain ⟨x, hx⟩ := e.region_nonempty C hC.isCompact
  rcases hcover hx with ha | hb
  · exact Or.inl ((e.region_isConnected C hC.isCompact).isPreconnected.subset_left_of_subset_union
      (hj.isOpen_inside.preimage hf.continuous) (hj.isOpen_outside.preimage hf.continuous)
      (Schoenflies.disjoint_inside_outside.preimage f) hcover ⟨x, hx, ha⟩)
  · apply Or.inr
    apply (e.region_isConnected C hC.isCompact).isPreconnected.subset_left_of_subset_union
      (hj.isOpen_outside.preimage hf.continuous) (hj.isOpen_inside.preimage hf.continuous)
      (Schoenflies.disjoint_inside_outside.symm.preimage f)
    · simpa only [union_comm] using hcover
    · exact ⟨x, hx, hb⟩

end MCWDClassification
