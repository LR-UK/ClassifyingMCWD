module
public import MCWDClassification.MeromorphicNetworkRelativeBoundary
public import MCWDClassification.MeromorphicCompactTargetClosure
@[expose] public section
noncomputable section
open Set Function Filter Metric
open scoped Topology
namespace WanderingDynamics.PlaneMeromorphicMap
/-- EVERY SAME actual radial-network source piece has a compact regular
closure inside the original Fatou source and maps into its actual target
cell. No empty-free-boundary/properness/Jordan source premise is needed. -/
theorem forwardComponent_network_piece_compact_regular_trace_data
    (f : PlaneMeromorphicMap) (hn : ¬ ∃ c,∀ w,f.representative w = c)
    {z : ℂ} (hz : z ∈ f.fatouSet) (n : ℕ)
    {Ω : Set ℂ} (hΩ : IsOpen Ω) (hΩk : IsCompact (closure Ω))
    (hΩV : closure Ω ⊆ f.forwardComponent z (n+1)) (a : ℂ) (R : ℝ)
    (A : Set ℂ) (hA : IsClosed A) :
    let U := (f.forwardComponent z n : Set ℂ)
    let C := connectedComponentIn ((U ∩ f.representative ⁻¹' Ω) ∩ ball 0 R) a
    let K := closure C ∩ f.representative ⁻¹' A
    ∀ x ∈ C \ K,∃ D Δ : TopologicalSpace.Opens ℂ,
      (D : Set ℂ) = connectedComponentIn (C \ K) x ∧
      (Δ : Set ℂ) = connectedComponentIn (Ω \ A) (f.representative x) ∧
      IsConnected (D : Set ℂ) ∧ IsConnected (Δ : Set ℂ) ∧
      IsCompact (closure (D : Set ℂ)) ∧ closure (D : Set ℂ) ⊆ f.regularSet ∧
      closure (D : Set ℂ) ⊆ U ∧ MapsTo f.representative D Δ := by
  dsimp only
  intro x hx
  let U := (f.forwardComponent z n : Set ℂ)
  let W := U ∩ f.representative ⁻¹' Ω
  let C := connectedComponentIn (W ∩ ball 0 R) a
  let K := closure C ∩ f.representative ⁻¹' A
  have hC : IsOpen C := ((f.forwardComponent_target_preimage_isOpen hz n hΩ).inter isOpen_ball).connectedComponentIn
  obtain ⟨hCk,hCreg,_harea⟩ := f.forwardComponent_compact_target_radial_cut_area hn hz n Ω hΩk hΩV a R
  have hK : IsClosed K := ((f.analyticOnNhd_regularSet.mono hCreg).continuousOn).preimage_isClosed_of_isClosed isClosed_closure hA
  let D : TopologicalSpace.Opens ℂ := ⟨connectedComponentIn (C \ K) x,(hC.sdiff hK).connectedComponentIn⟩
  let Δ : TopologicalSpace.Opens ℂ := ⟨connectedComponentIn (Ω \ A) (f.representative x),(hΩ.sdiff hA).connectedComponentIn⟩
  have hCW : C ⊆ W := (connectedComponentIn_subset _ _).trans inter_subset_left
  have hfx : f.representative x ∈ Ω \ A :=
    ⟨(hCW hx.1).2,fun h => hx.2 ⟨subset_closure hx.1,h⟩⟩
  have hDC : (D : Set ℂ) ⊆ C := (connectedComponentIn_subset _ _).trans sdiff_subset
  have hDk : IsCompact (closure (D : Set ℂ)) := hCk.of_isClosed_subset isClosed_closure (closure_mono hDC)
  have hDreg : closure (D : Set ℂ) ⊆ f.regularSet := (closure_mono hDC).trans hCreg
  have hclW := f.forwardComponent_compact_target_preimage_closure hn hz n Ω hΩk hΩV
  have hDU : closure (D : Set ℂ) ⊆ U := by
    intro p hp
    have hpW : p ∈ closure W := closure_mono (hDC.trans hCW) hp
    exact (hclW ▸ hpW).1
  have him := f.forwardComponent_radial_network_piece_maps_to_target_cell hn hz n Ω hΩk hΩV a R A x hx
  exact ⟨D,Δ,rfl,rfl,isConnected_connectedComponentIn_iff.mpr hx,
    isConnected_connectedComponentIn_iff.mpr hfx,hDk,hDreg,hDU,mapsTo_iff_image_subset.mpr him⟩
end WanderingDynamics.PlaneMeromorphicMap
