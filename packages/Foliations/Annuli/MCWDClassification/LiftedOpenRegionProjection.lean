module
public import MCWDClassification.LiftedLeafStabilizer
public import MCWDClassification.LoopLifting
public import Mathlib.Topology.Connected.LocallyPathConnected

@[expose] public section
open Set Function Topology AreaDeficit.Surfaces
open scoped Manifold unitInterval
noncomputable section
namespace MCWDClassification

/-- A connected component of the preimage of a connected open surface
region projects onto the whole region. This is the path-lifting step for
the upstairs band in the paper's annulus construction. -/
theorem image_lifted_open_region_component
    {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ) 1 M]
    (p : DiscCover M) (A : Set M) (hA : IsOpen A) (hc : IsConnected A)
    (a : unitDisc) (ha : p.projection a ∈ A) :
    p.projection '' connectedComponentIn (p.projection ⁻¹' A) a = A := by
  let : LocallyPathConnectedSpace M := ChartedSpace.locallyPathConnectedSpace ℂ M
  apply Subset.antisymm
  · rintro y ⟨x, hx, rfl⟩
    exact connectedComponentIn_subset (p.projection ⁻¹' A) a hx
  · intro y hy
    obtain ⟨β, hβ⟩ := (hA.isConnected_iff_isPathConnected.mp hc).joinedIn (p.projection a) ha y hy
    obtain ⟨G, hfac, hzero⟩ := p.covering.exists_path_lifts β.toContinuousMap a β.source
    have hG : range G ⊆ connectedComponentIn (p.projection ⁻¹' A) a := by
      apply (isPreconnected_range G.continuous).subset_connectedComponentIn
        (show a ∈ range G from ⟨0, hzero⟩)
      rintro x ⟨t, rfl⟩
      change p.projection (G t) ∈ A
      have hft : p.projection (G t) = β t := congrFun hfac t
      rw [hft]
      exact hβ t
    exact ⟨G 1, hG ⟨1, rfl⟩, (congrFun hfac 1).trans β.target⟩

/-- The actual projection from a lifted open-region component is a
surjective holomorphic-covering local model topologically: a quotient map
and local homeomorphism. Its strip identification remains separate. -/
theorem exists_lifted_open_region_projection
    {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ) 1 M]
    (p : DiscCover M) (A : Set M) (hA : IsOpen A) (hc : IsConnected A)
    (a : unitDisc) (ha : p.projection a ∈ A) :
    IsOpen (connectedComponentIn (p.projection ⁻¹' A) a) ∧
      ∃ f : C(connectedComponentIn (p.projection ⁻¹' A) a, A),
        (∀ x, (f x : M) = p.projection x) ∧ IsQuotientMap f ∧ IsLocalHomeomorph f := by
  let : LocallyConnectedSpace unitDisc := ChartedSpace.locallyConnectedSpace ℂ unitDisc
  let V := connectedComponentIn (p.projection ⁻¹' A) a
  have hV : IsOpen V := (hA.preimage p.continuous).connectedComponentIn
  have hm (x : V) : p.projection x ∈ A := connectedComponentIn_subset (p.projection ⁻¹' A) a x.property
  let f : C(V, A) := ⟨fun x => ⟨p.projection x, hm x⟩,
    (p.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hsurj : Surjective f := by
    intro y
    have hy : y.val ∈ p.projection '' V :=
      (image_lifted_open_region_component p A hA hc a ha).symm.subset y.property
    obtain ⟨x, hx, he⟩ := hy
    exact ⟨⟨x, hx⟩, Subtype.ext he⟩
  have hloc : IsLocalHomeomorph f := by
    have hcomp : IsLocalHomeomorph ((Subtype.val : A → M) ∘ f) :=
      p.covering.isLocalHomeomorph.comp hV.isOpenEmbedding_subtypeVal.isLocalHomeomorph
    exact hcomp.of_comp hA.isOpenEmbedding_subtypeVal.isLocalHomeomorph f.continuous
  exact ⟨hV, f, fun _ => rfl, hloc.isOpenMap.isQuotientMap f.continuous hsurj, hloc⟩

end MCWDClassification
