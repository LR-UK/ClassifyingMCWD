module
public import MCWDClassification.AreaDiscGreenPotentialHarmonic
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.MeasureTheory.Topology
public import Mathlib.Topology.Compactness.SigmaCompact

@[expose] public section
open Set Filter Topology Metric MeasureTheory Complex Function AreaDeficit.Surfaces
open scoped ComplexConjugate Real
noncomputable section
namespace MCWDClassification

/-- The actual image of a continuous holomorphic disc map is Borel: use
a countable compact covering of the open-disc subtype and take its literal
continuous images. No injectivity or range-measurability assumption. -/
theorem measurableSet_holomorphic_disc_image
    (f : ℂ → ℂ) (hf : DifferentiableOn ℂ f (ball 0 1)) :
    MeasurableSet (f '' ball (0 : ℂ) 1) := by
  let : LocallyCompactSpace unitDisc := isOpen_ball.locallyCompactSpace
  let g : unitDisc → ℂ := fun z => f z
  have hg : Continuous g := continuousOn_iff_continuous_domRestrict.mp hf.continuousOn
  have heq : f '' ball (0 : ℂ) 1 = ⋃ n : ℕ, g '' compactCovering unitDisc n := by
    ext w
    constructor
    · rintro ⟨z,hz,rfl⟩
      obtain ⟨n,hn⟩ := exists_mem_compactCovering (⟨z,hz⟩ : unitDisc)
      exact mem_iUnion.mpr ⟨n,⟨z,hz⟩,hn,rfl⟩
    · intro hw
      obtain ⟨n,z,hz,rfl⟩ := mem_iUnion.mp hw
      exact ⟨z,z.property,rfl⟩
  rw [heq]
  exact MeasurableSet.iUnion (fun n => ((isCompact_compactCovering unitDisc n).image hg).isClosed.measurableSet)

/-- Genuine planar-area specialization of Tsuji Lemma2: the target disc
minus the actual image of an inner holomorphic disc map has area zero.
Compact positive-area subsets are supplied by inner regularity and ruled
out by the CONSTRUCTED bounded harmonic Green potential. -/
theorem inner_disc_map_omitted_set_has_area_zero
    (f : ℂ → ℂ) (hf : DifferentiableOn ℂ f (ball 0 1))
    (hunit : ∀ z ∈ ball (0 : ℂ) 1, ‖f z‖ < 1)
    (hinner : ∀ᵐ θ : ℝ ∂volume.restrict (Ioc (0 : ℝ) (2*π)), ∃ v : ℂ,
      ‖v‖ = 1 ∧ Tendsto (fun r : Ico (0 : ℝ) 1 => f ((r : ℂ)*circleMap 0 1 θ))
        radialApproach (𝓝 v)) :
    volume (ball (0 : ℂ) 1 \ f '' ball 0 1) = 0 := by
  by_contra harea
  have hm : MeasurableSet (ball (0 : ℂ) 1 \ f '' ball 0 1) :=
    isOpen_ball.measurableSet.diff (measurableSet_holomorphic_disc_image f hf)
  obtain ⟨K,hKE,hK,hKpos⟩ := hm.exists_lt_isCompact (bot_lt_iff_ne_bot.mpr harea)
  have hzero := inner_disc_map_omitted_compact_has_area_zero f hf hunit hinner hK
    (hKE.trans sdiff_subset) (fun z hz hmem => (hKE hmem).2 ⟨z,hz,rfl⟩)
  rw [hzero] at hKpos
  exact lt_irrefl _ hKpos

/-- Conull-range form with the actual source witness retained. This is
a.e. SURJECTIVITY only; infinite valence is not inferred from this result. -/
theorem inner_disc_map_ae_target_has_preimage
    (f : ℂ → ℂ) (hf : DifferentiableOn ℂ f (ball 0 1))
    (hunit : ∀ z ∈ ball (0 : ℂ) 1, ‖f z‖ < 1)
    (hinner : ∀ᵐ θ : ℝ ∂volume.restrict (Ioc (0 : ℝ) (2*π)), ∃ v : ℂ,
      ‖v‖ = 1 ∧ Tendsto (fun r : Ico (0 : ℝ) 1 => f ((r : ℂ)*circleMap 0 1 θ))
        radialApproach (𝓝 v)) :
    ∀ᵐ w : ℂ ∂volume.restrict (ball 0 1), ∃ z ∈ ball (0 : ℂ) 1, f z = w := by
  have hzero := inner_disc_map_omitted_set_has_area_zero f hf hunit hinner
  have hnot : ∀ᵐ w : ℂ ∂volume, w ∉ ball (0 : ℂ) 1 \ f '' ball 0 1 := by
    apply ae_iff.mpr
    convert hzero using 1
    congr 1
    ext w
    exact not_not
  filter_upwards [ae_restrict_of_ae (s := ball (0 : ℂ) 1) hnot,
    self_mem_ae_restrict isOpen_ball.measurableSet] with w hnot hw
  have him : w ∈ f '' ball (0 : ℂ) 1 := by
    by_contra h
    exact hnot ⟨hw,h⟩
  exact him

end MCWDClassification
