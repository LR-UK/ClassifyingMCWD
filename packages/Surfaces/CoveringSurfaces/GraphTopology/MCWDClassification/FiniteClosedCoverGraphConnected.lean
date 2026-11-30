module
public import Schoenflies.Graph.Component
public import Schoenflies.Graph.Degree
public import Mathlib.Topology.Connected.Clopen

@[expose] public section
noncomputable section
open Set Function
open scoped Topology Graph
namespace Graph

/-- A finite CLOSED cover of a nonempty preconnected space connects its
actual native incidence graph, provided intersecting members have an actual
edge (or the same vertex). No graph-connectedness conclusion is an input.
The proof is the standard finite closed-cover separation argument. -/
theorem connected_of_finite_closed_cover
    {X α β : Type*} [TopologicalSpace X] [PreconnectedSpace X] [Nonempty X]
    (G : Graph α β) [G.Finite] (A : α → Set X)
    (hclosed : ∀ v ∈ V(G),IsClosed (A v))
    (hnon : ∀ v ∈ V(G),(A v).Nonempty)
    (hcover : (⋃ v ∈ V(G),A v) = univ)
    (hlocal : ∀ v ∈ V(G),∀ w ∈ V(G),(A v ∩ A w).Nonempty →
      v = w ∨ ∃ e,G.IsLink e v w) : G.Connected := by
  classical
  obtain ⟨u,hu,_⟩ := mem_iUnion₂.mp (hcover.symm ▸ mem_univ (Classical.ofNonempty : X))
  apply Connected.of_hub hu
  intro v hv
  by_contra huv
  let L := G.vertexFinset.filter (fun w => G.Reaches u w)
  let R := G.vertexFinset.filter (fun w => ¬ G.Reaches u w)
  let U := ⋃ w ∈ L,A w
  let W := ⋃ w ∈ R,A w
  have hU : IsClosed U := isClosed_biUnion_finset
    (fun w hw => hclosed w (Graph.mem_vertexFinset.mp (Finset.mem_filter.mp hw).1))
  have hW : IsClosed W := isClosed_biUnion_finset
    (fun w hw => hclosed w (Graph.mem_vertexFinset.mp (Finset.mem_filter.mp hw).1))
  have hUW : (univ : Set X) ⊆ U ∪ W := by
    intro x _
    obtain ⟨w,hw,hxw⟩ := mem_iUnion₂.mp (hcover.symm ▸ mem_univ x)
    by_cases hwc : G.Reaches u w
    · exact Or.inl (mem_iUnion₂.mpr ⟨w,Finset.mem_filter.mpr ⟨Graph.mem_vertexFinset.mpr hw,hwc⟩,hxw⟩)
    · exact Or.inr (mem_iUnion₂.mpr ⟨w,Finset.mem_filter.mpr ⟨Graph.mem_vertexFinset.mpr hw,hwc⟩,hxw⟩)
  have hUne : ((univ : Set X) ∩ U).Nonempty := by
    obtain ⟨x,hx⟩ := hnon u hu
    exact ⟨x,mem_univ _,mem_iUnion₂.mpr ⟨u,
      Finset.mem_filter.mpr ⟨Graph.mem_vertexFinset.mpr hu,Reaches.refl hu⟩,hx⟩⟩
  have hWne : ((univ : Set X) ∩ W).Nonempty := by
    obtain ⟨x,hx⟩ := hnon v hv
    exact ⟨x,mem_univ _,mem_iUnion₂.mpr ⟨v,
      Finset.mem_filter.mpr ⟨Graph.mem_vertexFinset.mpr hv,huv⟩,hx⟩⟩
  obtain ⟨x,_,hxU,hxW⟩ := isPreconnected_closed_iff.mp isPreconnected_univ U W hU hW hUW hUne hWne
  obtain ⟨p,hp,hxp⟩ := mem_iUnion₂.mp hxU
  obtain ⟨q,hq,hxq⟩ := mem_iUnion₂.mp hxW
  have hpV : p ∈ V(G) := Graph.mem_vertexFinset.mp (Finset.mem_filter.mp hp).1
  have hqV : q ∈ V(G) := Graph.mem_vertexFinset.mp (Finset.mem_filter.mp hq).1
  have hpReach : G.Reaches u p := (Finset.mem_filter.mp hp).2
  have hqNot : ¬ G.Reaches u q := (Finset.mem_filter.mp hq).2
  rcases hlocal p hpV q hqV ⟨x,hxp,hxq⟩ with hpq | ⟨e,he⟩
  · exact hqNot (hpq ▸ hpReach)
  · exact hqNot (hpReach.trans (Reaches.of_isLink he))

end Graph

