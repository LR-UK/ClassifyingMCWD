module
public import MCWDClassification.RegularComplementConnectivity
public import Mathlib.Topology.Connected.LocallyConnected
@[expose] public section
noncomputable section
open Set Function Topology
namespace MCWDClassification
/-- An embedding transports an actual component exactly into its image,
not merely into the component's closure in the larger ambient space. -/
theorem embedding_image_connectedComponentIn
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} (hf : IsEmbedding f) {D : Set X} {a : X} (ha : a ∈ D) :
    f '' connectedComponentIn D a = connectedComponentIn (f '' D) (f a) := by
  let Q := connectedComponentIn (f '' D) (f a)
  have hQ : Q ⊆ f '' D := connectedComponentIn_subset _ _
  have hpreimage : f '' (f ⁻¹' Q) = Q := by
    apply Subset.antisymm
    · exact image_preimage_subset _ _
    · intro y hy
      obtain ⟨x,hx,rfl⟩ := hQ hy
      exact ⟨x,hy,rfl⟩
  have hpre : IsPreconnected (f ⁻¹' Q) := by
    apply hf.isInducing.isPreconnected_image.mp
    rw [hpreimage]
    exact isPreconnected_connectedComponentIn
  have haQ : a ∈ f ⁻¹' Q := mem_connectedComponentIn ⟨a,ha,rfl⟩
  have hpreD : f ⁻¹' Q ⊆ D := by
    intro x hx
    obtain ⟨b,hb,hbx⟩ := hQ hx
    exact hf.injective hbx ▸ hb
  have hpresub := hpre.subset_connectedComponentIn haQ hpreD
  apply Subset.antisymm (hf.continuous.continuousOn.image_connectedComponentIn_subset ha)
  intro y hy
  obtain ⟨x,hx,rfl⟩ := hQ hy
  exact ⟨x,hpresub hy,rfl⟩

/-- Components of an open subset of a locally connected source remain OPEN
in the ambient target of an open embedding. Local connectedness at omitted
points of the larger ambient target is not needed. -/
theorem openEmbedding_isOpen_component_image
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [LocallyConnectedSpace X]
    {f : X → Y} (hf : IsOpenEmbedding f) {D : Set X} (hD : IsOpen D)
    {a : X} (ha : a ∈ D) : IsOpen (connectedComponentIn (f '' D) (f a)) := by
  rw [←embedding_image_connectedComponentIn hf.isEmbedding ha]
  exact hf.isOpenMap _ hD.connectedComponentIn
end MCWDClassification
