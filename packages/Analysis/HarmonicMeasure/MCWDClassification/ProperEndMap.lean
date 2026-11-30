module
public import MCWDClassification.SurfaceEnds

@[expose] public section
open Set Function
noncomputable section
namespace MCWDClassification.SurfaceEnd
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A base point in the selected source component, used only to name the
component of its image. -/
def preimagePoint (e : SurfaceEnd X) (f : X → Y) (hf : IsProperMap f)
    (K : Set Y) (hK : IsCompact K) : X :=
  (e.region_nonempty (f ⁻¹' K) (hf.isCompact_preimage hK)).choose

theorem preimagePoint_mem (e : SurfaceEnd X) (f : X → Y) (hf : IsProperMap f)
    (K : Set Y) (hK : IsCompact K) :
    e.preimagePoint f hf K hK ∈ e.region (f ⁻¹' K) (hf.isCompact_preimage hK) :=
  (e.region_nonempty (f ⁻¹' K) (hf.isCompact_preimage hK)).choose_spec

def mapRegion (e : SurfaceEnd X) (f : X → Y) (hf : IsProperMap f)
    (K : Set Y) (hK : IsCompact K) : Set Y :=
  connectedComponentIn Kᶜ (f (e.preimagePoint f hf K hK))

/-- The whole image of the selected component lies in the target component,
so the target component does not depend on the auxiliary base point. -/
theorem image_subset_mapRegion (e : SurfaceEnd X) (f : X → Y) (hf : IsProperMap f)
    (K : Set Y) (hK : IsCompact K) :
    f '' e.region (f ⁻¹' K) (hf.isCompact_preimage hK) ⊆ e.mapRegion f hf K hK := by
  apply ((e.region_isConnected (f ⁻¹' K) (hf.isCompact_preimage hK)).isPreconnected.image
    f hf.continuous.continuousOn).subset_connectedComponentIn
    ⟨e.preimagePoint f hf K hK, e.preimagePoint_mem f hf K hK, rfl⟩
  rintro y ⟨x, hx, rfl⟩
  exact e.region_subset_compl (f ⁻¹' K) (hf.isCompact_preimage hK) hx

theorem mapRegion_nested (e : SurfaceEnd X) (f : X → Y) (hf : IsProperMap f)
    (K L : Set Y) (hK : IsCompact K) (hL : IsCompact L) (hKL : K ⊆ L) :
    e.mapRegion f hf L hL ⊆ e.mapRegion f hf K hK := by
  have hx := e.nested (f ⁻¹' K) (f ⁻¹' L) (hf.isCompact_preimage hK)
    (hf.isCompact_preimage hL) (preimage_mono hKL) (e.preimagePoint_mem f hf L hL)
  have hy := e.image_subset_mapRegion f hf K hK
    ⟨e.preimagePoint f hf L hL, hx, rfl⟩
  have he := connectedComponentIn_eq hy
  change connectedComponentIn Lᶜ _ ⊆ connectedComponentIn Kᶜ _
  rw [he]
  exact connectedComponentIn_mono _ (compl_subset_compl.mpr hKL)

/-- The proper-map action on ends, manuscript update2 lines 1286–1289.
Continuity of the compactification map is a separate obligation. -/
def map (e : SurfaceEnd X) (f : X → Y) (hf : IsProperMap f) : SurfaceEnd Y where
  region := e.mapRegion f hf
  component := fun K hK => ⟨f (e.preimagePoint f hf K hK),
    e.region_subset_compl (f ⁻¹' K) (hf.isCompact_preimage hK)
      (e.preimagePoint_mem f hf K hK), rfl⟩
  nested := e.mapRegion_nested f hf

end MCWDClassification.SurfaceEnd
