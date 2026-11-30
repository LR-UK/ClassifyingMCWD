module
public import MCWDClassification.SurfaceComponentBorderedCores
public import Mathlib.Topology.LocalAtTarget

@[expose] public section
set_option backward.isDefEq.respectTransparency false
open Set Function Topology
noncomputable section
namespace MCWDClassification

/-- Properness is retained when restricting both source and target to
the full preimage of any target subset. Compact fibres and closedness
are transferred using the actual subtype maps. -/
theorem isProperMap_restrictPreimage
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : X → Y) (hp : IsProperMap f) (S : Set Y) :
    IsProperMap (S.restrictPreimage f) := by
  rw [isProperMap_iff_isClosedMap_and_compact_fibers]
  refine ⟨hp.continuous.restrictPreimage, hp.isClosedMap.restrictPreimage S, ?_⟩
  intro y
  let F := f ⁻¹' {y.val}
  have hF : IsCompact F := hp.isCompact_preimage isCompact_singleton
  let : CompactSpace F := isCompact_iff_compactSpace.mp hF
  let g : F → ↥(f ⁻¹' S) := fun x => ⟨x.val, by
    change f x.val ∈ S
    rw [show f x.val = y.val from x.property]
    exact y.property⟩
  have hg : Continuous g := continuous_subtype_val.subtype_mk _
  have hrange : range g = (S.restrictPreimage f) ⁻¹' {y} := by
    ext z
    constructor
    · rintro ⟨x, rfl⟩
      apply Subtype.ext
      exact x.property
    · intro hz
      have hfy : f z.val = y.val := congrArg Subtype.val hz
      exact ⟨⟨z.val, hfy⟩, Subtype.ext rfl⟩
  rw [← hrange]
  exact isCompact_range hg

/-- A connected component of a full preimage is closed in that full
preimage, so the induced map from the actual component to the target
subset is proper. This does not assume compactness of the open
component or closedness in the whole original surface. -/
theorem isProperMap_preimage_component_restriction
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : X → Y) (hp : IsProperMap f) (S : Set Y)
    (a : X) (ha : a ∈ f ⁻¹' S) :
    IsProperMap (fun x : connectedComponentIn (f ⁻¹' S) a =>
      (⟨f x, connectedComponentIn_subset (f ⁻¹' S) a x.property⟩ : S)) := by
  let W := f ⁻¹' S
  let C := connectedComponentIn W a
  let j : C → W := Set.inclusion (connectedComponentIn_subset W a)
  have hrange : range j = connectedComponent (⟨a, ha⟩ : W) := by
    ext x
    constructor
    · rintro ⟨u, rfl⟩
      have hu := u.property
      change u.val ∈ connectedComponentIn (f ⁻¹' S) a at hu
      rw [connectedComponentIn_eq_image ha] at hu
      obtain ⟨v, hv, heq⟩ := hu
      have hve : v = j u := Subtype.ext heq
      simpa only [hve] using hv
    · intro hx
      refine ⟨⟨x.val, ?_⟩, Subtype.ext rfl⟩
      change x.val ∈ connectedComponentIn (f ⁻¹' S) a
      rw [connectedComponentIn_eq_image ha]
      exact ⟨x, hx, rfl⟩
  have hj : Topology.IsClosedEmbedding j := {
    toIsEmbedding := Topology.IsEmbedding.inclusion (connectedComponentIn_subset W a)
    isClosed_range := hrange.symm ▸ isClosed_connectedComponent }
  exact (isProperMap_restrictPreimage f hp S).comp hj.isProperMap

#print axioms isProperMap_restrictPreimage
#print axioms isProperMap_preimage_component_restriction
end MCWDClassification
