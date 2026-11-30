module
public import MCWDClassification.OriginalPolygonalQCutTwoCells
public import MCWDClassification.PolygonalAffineImages
@[expose] public section
noncomputable section
open Set Function Schoenflies
namespace MCWDClassification

/-- Transport the actual union of a named finite family, retaining EVERY
carrier by its homeomorphic image. -/
theorem homeomorph_finite_family_union_image
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (H : X ≃ₜ Y) (T : Finset (Set X)) :
    H '' (⋃ P ∈ T,P) = ⋃ Q ∈ T.image (fun P => H '' P),Q := by
  classical
  ext z
  constructor
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨P,hP,hxP⟩ := mem_iUnion₂.mp hx
    exact mem_iUnion₂.mpr ⟨H '' P,Finset.mem_image.mpr ⟨P,hP,rfl⟩,mem_image_of_mem H hxP⟩
  · intro hz
    obtain ⟨Q,hQ,hzQ⟩ := mem_iUnion₂.mp hz
    obtain ⟨P,hP,rfl⟩ := Finset.mem_image.mp hQ
    obtain ⟨x,hx,rfl⟩ := hzQ
    exact mem_image_of_mem H (mem_iUnion₂.mpr ⟨P,hP,hx⟩)

/-- Ordinary interval parametrizations of the SAME actual arcs transport
under an ambient homeomorphism, preserving injectivity and endpoints. -/
theorem arc_between_image_homeomorph
    (H : Plane ≃ₜ Plane) {P : Set Plane} {p q : Plane} (h : IsArcBetween P p q) :
    IsArcBetween (H '' P) (H p) (H q) := by
  obtain ⟨f,hc,hi,himage,h0,h1⟩ := h
  refine ⟨H ∘ f,H.continuous.comp_continuousOn hc,?_,?_,?_,?_⟩
  · intro s hs t ht he
    exact hi hs ht (H.injective he)
  · rw [image_comp,himage]
  · exact congrArg H h0
  · exact congrArg H h1

/-- Transport the EXACT TWO actual component identities and their proved
simple connectivity, without selecting different cuts or assuming a new
topological classification. -/
theorem homeomorph_transport_two_simply_connected_components
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (H : X ≃ₜ Y) {U : Set X} {l r : X} (hl : l ∈ U) (hr : r ∈ U)
    (hne : connectedComponentIn U l ≠ connectedComponentIn U r)
    (hcover : connectedComponentIn U '' U = {connectedComponentIn U l,connectedComponentIn U r})
    (hsim : ∀ x ∈ U,IsSimplyConnected (connectedComponentIn U x)) :
    H l ∈ H '' U ∧ H r ∈ H '' U ∧
      connectedComponentIn (H '' U) (H l) ≠ connectedComponentIn (H '' U) (H r) ∧
      connectedComponentIn (H '' U) '' (H '' U) =
        {connectedComponentIn (H '' U) (H l),connectedComponentIn (H '' U) (H r)} ∧
      ∀ y ∈ H '' U,IsSimplyConnected (connectedComponentIn (H '' U) y) := by
  have hl' := mem_image_of_mem H hl
  have hr' := mem_image_of_mem H hr
  refine ⟨hl',hr',?_,?_,?_⟩
  · intro he
    apply hne
    apply H.injective.image_injective
    rw [H.image_connectedComponentIn hl,H.image_connectedComponentIn hr,he]
  · apply Subset.antisymm
    · rintro S ⟨y,hy,rfl⟩
      obtain ⟨x,hx,rfl⟩ := hy
      have hh : connectedComponentIn U x ∈ {connectedComponentIn U l,connectedComponentIn U r} :=
        hcover ▸ mem_image_of_mem (connectedComponentIn U) hx
      rw [←H.image_connectedComponentIn hx]
      rcases mem_insert_iff.mp hh with he | he
      · rw [he,H.image_connectedComponentIn hl]
        exact mem_insert _ _
      · rw [mem_singleton_iff.mp he,H.image_connectedComponentIn hr]
        exact mem_insert_of_mem _ (mem_singleton _)
    · intro S hS
      rcases mem_insert_iff.mp hS with he | he
      · exact he ▸ mem_image_of_mem (connectedComponentIn (H '' U)) hl'
      · exact mem_singleton_iff.mp he ▸ mem_image_of_mem (connectedComponentIn (H '' U)) hr'
  · rintro y ⟨x,hx,rfl⟩
    rw [←H.image_connectedComponentIn hx]
    exact H.isSimplyConnected_image.mpr (hsim x hx)

end MCWDClassification
