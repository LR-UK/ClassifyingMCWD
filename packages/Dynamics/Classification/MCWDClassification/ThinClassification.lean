module
public import MCWDClassification.OrbitModes
public import MCWDClassification.ThinBimodality
public import MCWDClassification.ThinTrimodality
public import MCWDClassification.ThickDynamicalCases

@[expose] public section
open Filter
open scoped Topology
noncomputable section
namespace MCWDClassification.HyperbolicSystem

/-- Complete thin semi-contracting branch of the author-adjusted Theorem 6.1,
including the radius conclusion from Lemma 4.3. -/
theorem bimodal_and_radius_zero_of_thin_semicontracting (F : HyperbolicSystem)
    (hthin : F.EssentiallyThin) (hF : F.InfinitesimallySemiContracting) :
    F.Bimodal ∧ ∀ z : F.U 0,
      Tendsto (fun n => F.orbitInjectivityRadius n z) atTop (𝓝 0) := by
  have hnc : ¬ F.InfinitesimallyContracting := by
    intro hc
    let z : F.U 0 := Classical.choice inferInstance
    exact ((not_summable_iff_tendsto_nat_atTop_of_nonneg
      (fun n => F.distortion_defect_nonneg n z)).mpr (hc z)) (hF z).1
  have hm := F.thin_semicontracting_two_modes hthin hF
  exact ⟨F.bimodal_of_two_mode_alternatives hm.1 hm.2.1 hm.2.2,
    F.radius_tendsto_zero_of_thin_noncontracting hthin hnc⟩

/-- Complete thin eventually-isometric branch, with no connectivity claim. -/
theorem trimodal_and_radius_zero_of_thin_eventuallyIsometric (F : HyperbolicSystem)
    (hthin : F.EssentiallyThin) (hF : F.InfinitesimallyEventuallyIsometric) :
    F.Trimodal ∧ ∀ z : F.U 0,
      Tendsto (fun n => F.orbitInjectivityRadius n z) atTop (𝓝 0) := by
  obtain ⟨_hp, hc, hs, hi, hr⟩ := F.thin_eventuallyIsometric_three_modes hthin hF
  exact ⟨F.trimodal_of_occurrences hc hs hi, hr⟩

/-- The author's opening case split in Theorem 6.1 exhausts the essentially
thin, infinitesimally noncontracting systems by the two stated modes.
This is the thin part only, not a replacement for the full theorem. -/
theorem thin_noncontracting_classification (F : HyperbolicSystem)
    (hthin : F.EssentiallyThin) (hnc : ¬ F.InfinitesimallyContracting) :
    ((F.InfinitesimallySemiContracting ∧ F.Bimodal) ∨
      (F.InfinitesimallyEventuallyIsometric ∧ F.Trimodal)) ∧
    ∀ z : F.U 0, Tendsto (fun n => F.orbitInjectivityRadius n z) atTop (𝓝 0) := by
  rcases F.infinitesimal_cases with hc | hs | hi
  · exact False.elim (hnc hc)
  · obtain ⟨hm, hr⟩ := F.bimodal_and_radius_zero_of_thin_semicontracting hthin hs
    exact ⟨Or.inl ⟨hs, hm⟩, hr⟩
  · obtain ⟨hm, hr⟩ := F.trimodal_and_radius_zero_of_thin_eventuallyIsometric hthin hi
    exact ⟨Or.inr ⟨hi, hm⟩, hr⟩

end MCWDClassification.HyperbolicSystem
