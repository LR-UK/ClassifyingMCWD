module
/- Retained WanderingDynamics proof: Section07FatouBoundaryPropagation.lean, Apache-2.0.
The source transcendental hypothesis is replaced by exactly its used consequences:
entire differentiability and nonconstancy. No final wandering theorem assumes them beyond its actual map data.
See audit/references/TheoremAEntirePropagationReuse_2026-11-07.json. -/
public import MCWDClassification.External.WanderingDynamics.Sections.Section07FrontierRiemann
public import MCWDClassification.EntireFatouForward
public import ComplexApproximation.Topology.Nonseparation

@[expose] public section
set_option backward.isDefEq.respectTransparency false

/-!
# Complement connectedness under bounded Fatou-component maps

The Riemann map and boundary transport replace the Riemann--Hurwitz
step for bounded entire Fatou components. Turning the connected,
unbounded complement back into simple connectedness uses the planar
criterion from `EremenkosConjecture.PlaneSimpleConnectivity`.
-/

open Set Metric Bornology WanderingDynamics WanderingDynamics.Paper
namespace MCWDClassification.EntireFatou
set_option autoImplicit false

theorem entire_nonconstant_next_fatou_compl_connected
    (f : ℂ → ℂ) (hf : Differentiable ℂ f) (hn : ¬ ∃ c, ∀ z, f z = c)
    {U V : Set ℂ}
    (hU : ComplexDynamics.IsFatouComponent f U)
    (hV : ComplexDynamics.IsFatouComponent f V)
    (hUb : IsBounded U) (hUc : IsSimplyConnected U)
    (hmap : MapsTo f U V) : IsConnected Vᶜ ∧ ¬ IsBounded Vᶜ := by
  have hUo := fatou_component_isOpen f U hU
  have hVo := fatou_component_isOpen f V hV
  have hVpre : IsPreconnected V := by
    obtain ⟨z, hz, heq⟩ := hV
    rw [heq]
    exact isPreconnected_connectedComponentIn
  have hboundary : ∀ z ∈ frontier U, f z ∉ V := by
    have hfront : frontier U ⊆ ComplexDynamics.juliaSet f := by
      obtain ⟨z, hz, heq⟩ := hU
      rw [heq]
      exact ComplexApproximation.frontier_component_subset_compl
        (ComplexDynamics.isOpen_fatouSet f) hz
    intro w hw hfwV
    have hfwJulia := mapsTo_juliaSet_of_continuous hf.continuous (hfront hw)
    obtain ⟨v, _, hVeq⟩ := hV
    apply hfwJulia
    rw [hVeq] at hfwV
    exact connectedComponentIn_subset _ _ hfwV
  have himage : f '' U = V :=
    image_eq_of_bounded_open_boundary_avoids f hf.continuous
      (entire_nonconstant_isOpenMap hf hn) hUo hUb hUc.nonempty hVpre hmap hboundary
  have hclosure : IsCompact (closure U) :=
    isCompact_iff_isClosed_bounded.mpr ⟨isClosed_closure, hUb.closure⟩
  have hVb : IsBounded V := by
    rw [← himage]
    exact (hclosure.image hf.continuous).isBounded.subset (image_mono subset_closure)
  have huniv : ¬ IsBounded (univ : Set ℂ) := by
    intro h
    obtain ⟨R, hR, hbound⟩ := h.exists_pos_norm_le
    have hb := hbound ((R + 1 : ℝ) : ℂ) (mem_univ _)
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)] at hb
    linarith
  have hnot : ¬ IsBounded Vᶜ := by
    intro hc
    exact huniv (by simpa only [union_compl_self] using hVb.union hc)
  have hne : Vᶜ.Nonempty := Set.nonempty_iff_ne_empty.mpr (by
    intro he
    exact hnot (he.symm ▸ isBounded_empty))
  exact ⟨connected_compl_image_of_connected_frontier f hf.continuous hUo hUb hVo
    himage hne hboundary (isConnected_frontier_of_bounded_simplyConnected hUo hUb hUc), hnot⟩

end MCWDClassification.EntireFatou
