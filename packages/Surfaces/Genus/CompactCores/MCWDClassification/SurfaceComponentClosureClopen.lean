module
public import MCWDClassification.SurfaceComponentBorderedCores
public import Mathlib.Topology.Connected.Clopen

@[expose] public section
set_option backward.isDefEq.respectTransparency false
open Set Function Filter
open scoped Topology
noncomputable section
namespace MCWDClassification

/-- Near every point in the closure of an actual component, the component
agrees with the full open domain when the domain has half-plane boundary
coordinates. This includes interior points as well as frontier points. -/
theorem component_germ_at_closure_of_halfplane_boundary
    {X : Type*} [TopologicalSpace X] [LocallyConnectedSpace X]
    (F : Set X) (hF : IsOpen F) (a : X) (ha : a ∈ F)
    (hboundary : ∀ p ∈ frontier F,
      ∃ e : OpenPartialHomeomorph X ℂ, p ∈ e.source ∧
        ∀ w ∈ e.source, w ∈ F ↔ 0 < (e w).re)
    (p : X) (hp : p ∈ closure (connectedComponentIn F a)) :
    ∀ᶠ w in 𝓝 p, w ∈ connectedComponentIn F a ↔ w ∈ F := by
  by_cases hpC : p ∈ connectedComponentIn F a
  · filter_upwards [(hF.connectedComponentIn).mem_nhds hpC] with w hw
    exact iff_of_true hw (connectedComponentIn_subset F a hw)
  · have hpfr : p ∈ frontier (connectedComponentIn F a) :=
      ⟨hp, fun hi => hpC (interior_subset hi)⟩
    have hpF : p ∈ frontier F :=
      ⟨closure_mono (connectedComponentIn_subset F a) hp,
        fun hi => frontier_open_component_subset_compl hF ha hpfr (interior_subset hi)⟩
    obtain ⟨e, hpe, he⟩ := hboundary p hpF
    exact component_germ_of_local_right_halfplane a e hpe he hp

/-- The closure of an actual component is clopen in the closure of the
full open domain, when the domain has the constructed half-plane boundary
coordinates. Thus a connected source component can be kept in the compact
regular covering calculation without joining it to the other components. -/
theorem isClopen_component_closure_in_closure
    {X : Type*} [TopologicalSpace X] [LocallyConnectedSpace X]
    (F : Set X) (hF : IsOpen F) (a : X) (ha : a ∈ F)
    (hboundary : ∀ p ∈ frontier F,
      ∃ e : OpenPartialHomeomorph X ℂ, p ∈ e.source ∧
        ∀ w ∈ e.source, w ∈ F ↔ 0 < (e w).re) :
    IsClopen ((Subtype.val : closure F → X) ⁻¹'
      closure (connectedComponentIn F a)) := by
  refine ⟨isClosed_closure.preimage continuous_subtype_val, ?_⟩
  rw [isOpen_iff_mem_nhds]
  intro p hp
  have hg := component_germ_at_closure_of_halfplane_boundary F hF a ha hboundary p.val hp
  obtain ⟨V, hV, hVo, hpV⟩ := _root_.mem_nhds_iff.mp hg
  have hVFC : V ∩ F ⊆ connectedComponentIn F a :=
    fun w hw => (hV hw.1).mpr hw.2
  have hVcl : V ∩ closure F ⊆ closure (connectedComponentIn F a) :=
    hVo.inter_closure.trans (closure_mono hVFC)
  apply Filter.mem_of_superset ((hVo.preimage continuous_subtype_val).mem_nhds hpV)
  intro q hq
  exact hVcl ⟨hq, q.property⟩

#print axioms component_germ_at_closure_of_halfplane_boundary
#print axioms isClopen_component_closure_in_closure
end MCWDClassification
