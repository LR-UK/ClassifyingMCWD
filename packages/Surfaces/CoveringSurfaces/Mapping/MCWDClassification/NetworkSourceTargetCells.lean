module
public import MCWDClassification.MeromorphicRadialCutArea
public import ComplexApproximation.Topology.Nonseparation
@[expose] public section
noncomputable section
open Set Function Filter Metric
open scoped Topology
namespace MCWDClassification
/-- Every REAL source component of the network complement maps into the
actual corresponding target cell. This is derived from continuity and the
literal preimage cut, not a chosen target-cell label as a premise. -/
theorem source_network_piece_image_subset_target_cell
    {f : ℂ → ℂ} {C Ω A : Set ℂ} (hf : ContinuousOn f C) (hmap : MapsTo f C Ω)
    {x : ℂ} (hx : x ∈ C \ (closure C ∩ f ⁻¹' A)) :
    f '' connectedComponentIn (C \ (closure C ∩ f ⁻¹' A)) x ⊆
      connectedComponentIn (Ω \ A) (f x) := by
  have himage : f '' (C \ (closure C ∩ f ⁻¹' A)) ⊆ Ω \ A := by
    rintro y ⟨p,hp,rfl⟩
    exact ⟨hmap hp.1,fun h => hp.2 ⟨subset_closure hp.1,h⟩⟩
  exact ((hf.mono sdiff_subset).image_connectedComponentIn_subset hx).trans
    (connectedComponentIn_mono _ himage)

/-- A source piece's relative boundary over its actual target cell is
EXACTLY its ORIGINAL source free boundary off the network. Cut banks are
excluded by target-cell membership, not mistakenly charged as relative L. -/
theorem source_network_piece_relative_frontier_eq
    {f : ℂ → ℂ} {C Ω A : Set ℂ} (hC : IsOpen C) (hΩ : IsOpen Ω) (hA : IsClosed A)
    (hf : ∀ p ∈ closure C,ContinuousAt f p) (hmap : MapsTo f C Ω)
    (hK : IsClosed (closure C ∩ f ⁻¹' A))
    {x : ℂ} (hx : x ∈ C \ (closure C ∩ f ⁻¹' A)) :
    let D := connectedComponentIn (C \ (closure C ∩ f ⁻¹' A)) x
    let Δ := connectedComponentIn (Ω \ A) (f x)
    frontier D ∩ f ⁻¹' Δ =
      (frontier D ∩ (frontier C \ (closure C ∩ f ⁻¹' A))) ∩ f ⁻¹' Ω := by
  let K := closure C ∩ f ⁻¹' A
  let D := connectedComponentIn (C \ K) x
  let Δ := connectedComponentIn (Ω \ A) (f x)
  have hDsub : D ⊆ C := (connectedComponentIn_subset _ _).trans sdiff_subset
  have hDmap : f '' D ⊆ Δ := source_network_piece_image_subset_target_cell
    (fun p hp => (hf p (subset_closure hp)).continuousWithinAt) hmap hx
  have htargetx : f x ∈ Ω \ A := ⟨hmap hx.1,fun h => hx.2 ⟨subset_closure hx.1,h⟩⟩
  have hDopen : IsOpen D := (hC.sdiff hK).connectedComponentIn
  have hΔopen : IsOpen Δ := (hΩ.sdiff hA).connectedComponentIn
  ext p
  constructor
  · rintro ⟨hpD,hpΔ⟩
    have hpt := connectedComponentIn_subset (Ω \ A) (f x) hpΔ
    have hpclC : p ∈ closure C := closure_mono hDsub (frontier_subset_closure hpD)
    have hpK : p ∉ K := fun h => hpt.2 h.2
    have hpC : p ∉ C := by
      intro h
      exact (ComplexApproximation.frontier_component_subset_compl (hC.sdiff hK) hx hpD) ⟨h,hpK⟩
    exact ⟨⟨hpD,⟨(hC.frontier_eq).symm ▸ ⟨hpclC,hpC⟩,hpK⟩⟩,hpt.1⟩
  · rintro ⟨⟨hpD,hpF,hpK⟩,hpΩ⟩
    have hpclC : p ∈ closure C := frontier_subset_closure hpF
    have hpfA : f p ∉ A := fun h => hpK ⟨hpclC,h⟩
    have hpclImage : f p ∈ closure (f '' D) := mem_closure_image (hf p hpclC) (frontier_subset_closure hpD)
    have hpclΔ : f p ∈ closure Δ := closure_mono hDmap hpclImage
    have hpΔ : f p ∈ Δ := by
      by_contra hn
      have hpf : f p ∈ frontier Δ := hΔopen.frontier_eq.symm ▸ ⟨hpclΔ,hn⟩
      exact (ComplexApproximation.frontier_component_subset_compl (hΩ.sdiff hA) htargetx hpf) ⟨hpΩ,hpfA⟩
    exact ⟨hpD,hpΔ⟩
end MCWDClassification
namespace WanderingDynamics.PlaneMeromorphicMap
/-- Instantiate the target-cell assignment on the SAME actual marked
radial source. All representative regularity is derived from compact target
containment. No continuity or target-cell assignment premise remains. -/
theorem forwardComponent_radial_network_piece_maps_to_target_cell
    (f : PlaneMeromorphicMap) (hn : ¬ ∃ c,∀ w,f.representative w = c)
    {z : ℂ} (hz : z ∈ f.fatouSet) (n : ℕ)
    (Ω : Set ℂ) (hΩk : IsCompact (closure Ω))
    (hΩV : closure Ω ⊆ f.forwardComponent z (n+1)) (a : ℂ) (R : ℝ)
    (A : Set ℂ) :
    let C := connectedComponentIn (((f.forwardComponent z n : Set ℂ) ∩ f.representative ⁻¹' Ω) ∩ ball 0 R) a
    ∀ x ∈ C \ (closure C ∩ f.representative ⁻¹' A),
      f.representative '' connectedComponentIn (C \ (closure C ∩ f.representative ⁻¹' A)) x ⊆
        connectedComponentIn (Ω \ A) (f.representative x) := by
  dsimp only
  intro x hx
  let C := connectedComponentIn (((f.forwardComponent z n : Set ℂ) ∩ f.representative ⁻¹' Ω) ∩ ball 0 R) a
  obtain ⟨_hK,hreg,_⟩ := f.forwardComponent_compact_target_radial_cut_area hn hz n Ω hΩk hΩV a R
  exact MCWDClassification.source_network_piece_image_subset_target_cell
    ((f.analyticOnNhd_regularSet.mono hreg).continuousOn.mono subset_closure)
    (fun p hp => (connectedComponentIn_subset _ _ hp).1.2) hx
end WanderingDynamics.PlaneMeromorphicMap
