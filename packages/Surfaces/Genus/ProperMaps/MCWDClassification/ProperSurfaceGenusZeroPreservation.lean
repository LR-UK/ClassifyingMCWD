module
/- The author's finite-target-subsurface route, assembled from checked
core Riemann–Hurwitz, actual fillings and the compact-frontier
closed-cover exhaustion step. -/
public import MCWDClassification.ProperSurfaceGenusZeroNeighborhoods
public import MCWDClassification.SurfaceCompactConnectedSeeds
public import MCWDClassification.SurfaceCompactComplementExhaustion
public import MCWDClassification.SurfaceJordanCurveEmptyInterior
public import MCWDClassification.FiniteJordanComponentCount
@[expose] public section
set_option autoImplicit false
noncomputable section
open Set Function Filter Metric Topology
open scoped Topology Manifold
namespace MCWDClassification

/-- A nonempty connected genus-zero Riemann surface cannot map properly
and openly holomorphically onto a connected surface of positive genus.
The finite target cores and their genus-zero fillings are constructed. -/
theorem surfaceGenusZero_target_of_proper_open_holomorphic
    {M N : Type} [TopologicalSpace M] [ChartedSpace ℂ M]
    [IsManifold 𝓘(ℂ) 1 M] [TopologicalSpace N] [ChartedSpace ℂ N]
    [IsManifold 𝓘(ℂ) 1 N] [T2Space M] [T2Space N]
    [PreconnectedSpace M] [PreconnectedSpace N] [Nonempty M]
    (f : M → N) (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f)
    (ho : IsOpenMap f) (hp : IsProperMap f) (hgenus : SurfaceGenusZero M) :
    SurfaceGenusZero N := by
  classical
  let x0 : M := Classical.arbitrary M
  let : LocallyConnectedSpace N := ChartedSpace.locallyConnectedSpace ℂ N
  intro C hC hc
  have hCk : IsCompact C := hC.isCompact
  obtain ⟨L, hLk, hLc, hseedL, _hLall⟩ :=
    exists_compact_connected_surface_seed f hf ho hp
      (hCk.union (isCompact_singleton (x := f x0))) isOpen_univ
      (show IsConnected (univ : Set N) from ⟨⟨f x0, mem_univ _⟩, isPreconnected_univ⟩)
      (subset_univ _)
  have hfxL : f x0 ∈ L := hseedL (Or.inr rfl)
  obtain ⟨U, hU, hUc, hLU, hclU, _hUall, _hUg⟩ :=
    exists_genusZero_regular_neighborhood_of_proper_genusZero_source
      f hf ho hp hgenus L univ hLk hLc isOpen_univ (subset_univ _) x0 hfxL
  have hCU : C ⊆ U := fun x hx => hLU (hseedL (Or.inl hx))
  obtain ⟨a, haU, haC⟩ :=
    exists_mem_open_not_mem_surface_jordanCurve C hC U hU hUc.nonempty
  have hfrontk : IsCompact (frontier U) :=
    hclU.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have hfrontC : frontier U ∪ {a} ⊆ Cᶜ := by
    intro x hx
    rcases hx with hx | hx
    · intro hxC
      exact hx.2 (hU.interior_eq.symm ▸ hCU hxC)
    · exact hx ▸ haC
  have hCc : IsConnected Cᶜ := ⟨⟨a, haC⟩, hc⟩
  obtain ⟨B, hBk, hBc, hfrontB, hBC⟩ :=
    exists_compact_connected_surface_seed f hf ho hp
      (hfrontk.union (isCompact_singleton (x := a))) hC.isClosed.isOpen_compl hCc hfrontC
  have haB : a ∈ B := hfrontB (Or.inr rfl)
  let D := closure U ∪ B
  have hDk : IsCompact D := hclU.union hBk
  have hDc : IsConnected D := hUc.closure.union ⟨a, subset_closure haU, haB⟩ hBc
  have hfxD : f x0 ∈ D := Or.inl (subset_closure (hLU hfxL))
  obtain ⟨V, hV, hVc, hDV, _hclV, _hVall, hVg⟩ :=
    exists_genusZero_regular_neighborhood_of_proper_genusZero_source
      f hf ho hp hgenus D univ hDk hDc isOpen_univ (subset_univ _) x0 hfxD
  have hAc : IsPreconnected (D \ C) :=
    isPreconnected_closed_neighborhood_union_connector_sdiff hU hBk.isClosed
      hBc.isPreconnected hBC (fun x hx => hfrontB (Or.inl hx)) hc
  have hCV : C ⊆ V := fun x hx => hDV (Or.inl (subset_closure (hCU hx)))
  have hAV : D \ C ⊆ V := sdiff_subset.trans hDV
  let C' : Set V := (Subtype.val : V → N) ⁻¹' C
  let U' : Set V := (Subtype.val : V → N) ⁻¹' U
  let A' : Set V := (Subtype.val : V → N) ⁻¹' (D \ C)
  let : ConnectedSpace V := isConnected_iff_connectedSpace.mp hVc
  let : LocallyConnectedSpace V := hV.locallyConnectedSpace
  have hC' : TauCeti.IsJordanCurve C' :=
    isJordanCurve_preimage_subtype_of_subset V C hC hCV
  have hA' : IsPreconnected A' := by
    apply IsInducing.subtypeVal.isPreconnected_image.mp
    rw [Subtype.image_preimage_coe, inter_eq_right.mpr hAV]
    exact hAc
  have hU' : IsOpen U' := hU.preimage continuous_subtype_val
  have hC'U' : C' ⊆ U' := fun x hx => hCU hx
  have hU'A' : U' \ C' ⊆ A' := fun x hx =>
    ⟨Or.inl (subset_closure hx.1), hx.2⟩
  have hA'C' : A' ⊆ C'ᶜ := fun x hx => hx.2
  have hnotsep : IsPreconnected C'ᶜ :=
    isPreconnected_compl_of_open_neighborhood_and_preconnected_carrier
      (hC.isClosed.preimage continuous_subtype_val) hC'.isConnected.nonempty
      hU' hC'U' hA' hU'A' hA'C'
  exact hVg C' hC' hnotsep

end MCWDClassification
#print axioms MCWDClassification.surfaceGenusZero_target_of_proper_open_holomorphic
