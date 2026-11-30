module
public import MCWDClassification.MeromorphicRadialCutArea
public import BoundedWanderingDomains.LocalPunctures

@[expose] public section
noncomputable section
open Set Metric MeasureTheory Filter
open scoped Topology

namespace WanderingDynamics.PlaneMeromorphicMap

/-- The existing BoundedOrbit isolated-zero finite-fibre theorem applies
on every actual compact regular region of the meromorphic representative. -/
theorem finite_preimage_compact_regular
    (f : PlaneMeromorphicMap) (hn : ¬ ∃ c, ∀ w, f.representative w = c)
    {K S : Set ℂ} (hK : IsCompact K) (hKr : K ⊆ f.regularSet) (hS : S.Finite) :
    (K ∩ f.representative ⁻¹' S).Finite :=
  AreaDeficit.finite_local_preimage hK (f.analyticOnNhd_regularSet.mono hKr)
    (fun w _ hc => by
      obtain ⟨c, he⟩ := hc.eventuallyEq_const
      have hew : f.representative w = c := he.self_of_nhds
      exact f.not_eventually_const hn w (he.mono (fun v hv => hv.trans hew.symm))) hS

/-- Finitely many target corners have finitely many preimages on the
closure of each ACTUAL marked radial cut, without global properness. -/
theorem forwardComponent_target_radial_cut_corner_preimages_finite
    (f : PlaneMeromorphicMap) (hn : ¬ ∃ c, ∀ w, f.representative w = c)
    {z : ℂ} (hz : z ∈ f.fatouSet) (n : ℕ)
    (Ω : Set ℂ) (hΩk : IsCompact (closure Ω))
    (hΩV : closure Ω ⊆ f.forwardComponent z (n + 1))
    (a : ℂ) (r : ℝ) {S : Set ℂ} (hS : S.Finite) :
    (closure (connectedComponentIn
      (((f.forwardComponent z n : Set ℂ) ∩ f.representative ⁻¹' Ω) ∩
        ball (0 : ℂ) r) a) ∩ f.representative ⁻¹' S).Finite := by
  obtain ⟨hK, hKr, _⟩ :=
    f.forwardComponent_compact_target_radial_cut_area hn hz n Ω hΩk hΩV a r
  exact f.finite_preimage_compact_regular hn hK hKr hS

/-- All radii hitting a target-corner preimage in the full actual target
preimage closure form a countable set. Bounded truncations are proved
compact and regular by the actual Fatou-boundary theorem. -/
theorem forwardComponent_target_corner_radii_countable
    (f : PlaneMeromorphicMap) (hn : ¬ ∃ c, ∀ w, f.representative w = c)
    {z : ℂ} (hz : z ∈ f.fatouSet) (n : ℕ)
    (Ω : Set ℂ) (hΩk : IsCompact (closure Ω))
    (hΩV : closure Ω ⊆ f.forwardComponent z (n + 1))
    {S : Set ℂ} (hS : S.Finite) :
    ((fun w : ℂ => dist w 0) ''
      (closure ((f.forwardComponent z n : Set ℂ) ∩ f.representative ⁻¹' Ω) ∩
        f.representative ⁻¹' S)).Countable := by
  let W := (f.forwardComponent z n : Set ℂ) ∩ f.representative ⁻¹' Ω
  let K := fun m : ℕ => closure W ∩ closedBall (0 : ℂ) (m : ℝ)
  have hfinite (m : ℕ) : (K m ∩ f.representative ⁻¹' S).Finite := by
    obtain ⟨hK, hKr⟩ :=
      f.forwardComponent_compact_target_bounded_closure_regular hn hz n Ω hΩk hΩV (m : ℝ)
    exact f.finite_preimage_compact_regular hn hK hKr hS
  apply (countable_iUnion (fun m => (hfinite m).countable.image (fun w : ℂ => dist w 0))).mono
  rintro r ⟨w, ⟨hw, hwS⟩, rfl⟩
  obtain ⟨m, hm⟩ := exists_nat_gt ‖w‖
  refine mem_iUnion.mpr ⟨m, mem_image_of_mem _ ⟨⟨hw, ?_⟩, hwS⟩⟩
  simpa only [mem_closedBall, dist_zero_right] using hm.le

/-- Consequently corner-hit radii can be added to the null exceptional
set in the checked length-area subsequence theorem. -/
theorem forwardComponent_target_corner_radii_null
    (f : PlaneMeromorphicMap) (hn : ¬ ∃ c, ∀ w, f.representative w = c)
    {z : ℂ} (hz : z ∈ f.fatouSet) (n : ℕ)
    (Ω : Set ℂ) (hΩk : IsCompact (closure Ω))
    (hΩV : closure Ω ⊆ f.forwardComponent z (n + 1))
    {S : Set ℂ} (hS : S.Finite) :
    volume ((fun w : ℂ => dist w 0) ''
      (closure ((f.forwardComponent z n : Set ℂ) ∩ f.representative ⁻¹' Ω) ∩
        f.representative ⁻¹' S)) = 0 :=
  (f.forwardComponent_target_corner_radii_countable hn hz n Ω hΩk hΩV hS).measure_zero volume

end WanderingDynamics.PlaneMeromorphicMap
