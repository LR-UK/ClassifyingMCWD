module
/- Retained complete source from WanderingDynamics (local source snapshot), Apache-2.0.
Only module exposure/import paths and Lean compatibility adapted here.
See audit/references/TheoremAEntirePropagationReuse_2026-11-07.json. -/
public import MCWDClassification.External.WanderingDynamics.NormalityTransport
public import MCWDClassification.External.WanderingDynamics.TwoOmittedValuesNormality
public import ComplexApproximation.Topology.StripLocalisation
public import ComplexApproximation.Topology.FilledContinua

@[expose] public section
set_option backward.isDefEq.respectTransparency false

/-! # Bounded holes and omitted unbounded continua

These lemmas supply a filling argument for wandering Fatou components.
No version of Baker's theorem is assumed.
-/

open Set Metric Bornology
namespace WanderingDynamics.Paper
set_option autoImplicit false

theorem frontier_image_subset_of_bounded_open
    (F : ℂ → ℂ) (hF : Continuous F) (ho : IsOpenMap F)
    {D : Set ℂ} (hD : IsOpen D) (hb : IsBounded D) :
    frontier (F '' D) ⊆ F '' frontier D := by
  have hc : IsCompact (closure D) :=
    isCompact_iff_isClosed_bounded.mpr ⟨isClosed_closure, hb.closure⟩
  have hs : closure (F '' D) ⊆ F '' closure D :=
    closure_minimal (image_mono subset_closure) (hc.image hF).isClosed
  intro y hy
  obtain ⟨x, hx, rfl⟩ := hs hy.1
  refine ⟨x, ⟨hx, ?_⟩, rfl⟩
  intro hi
  apply hy.2
  rw [(ho D hD).interior_eq]
  exact mem_image_of_mem F (interior_subset hi)

theorem bounded_open_image_avoids_unbounded_of_frontier
    (F : ℂ → ℂ) (hF : Continuous F) (ho : IsOpenMap F)
    {D V : Set ℂ} (hD : IsOpen D) (hb : IsBounded D)
    (hV : IsPreconnected V) (hu : ¬ IsBounded V)
    (ha : ∀ z ∈ frontier D, F z ∉ V) :
    ∀ z ∈ D, F z ∉ V := by
  intro z hz hv
  have hc : IsCompact (closure D) :=
    isCompact_iff_isClosed_bounded.mpr ⟨isClosed_closure, hb.closure⟩
  have himb : IsBounded (F '' D) :=
    (hc.image hF).isBounded.subset (image_mono subset_closure)
  obtain ⟨w, hwV, hw⟩ := ComplexApproximation.unbounded_connected_meets_frontier
    hV hu (ho D hD) himb ⟨F z, hv, mem_image_of_mem F hz⟩
  obtain ⟨x, hx, rfl⟩ := frontier_image_subset_of_bounded_open F hF ho hD hb hw
  exact ha x hx hwV

theorem open_subset_fatou_of_tail_omits_two
    (f : ℂ → ℂ) (hf : ComplexDynamics.IsEntire f)
    {D : Set ℂ} (hD : IsOpen D) (N : ℕ) {a b : ℂ} (hab : a ≠ b)
    (ha : ∀ n z, z ∈ D → (f^[n + N]) z ≠ a)
    (hb : ∀ n z, z ∈ D → (f^[n + N]) z ≠ b) :
    D ⊆ ComplexDynamics.fatouSet f := by
  intro z hz
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hD z hz
  have hnormal := WanderingDynamics.normalSequenceOn_of_two_omitted_values_on_disc
    hr hab (F := fun n => f^[n + N])
    (fun n => (Complex.analyticOnNhd_univ_iff_differentiable.mpr
      (hf.iterate (n + N))).mono (subset_univ _))
    (fun n w hw => ha n w (hball hw))
    (fun n w hw => hb n w (hball hw))
  refine ⟨ball z (r / 4), isOpen_ball, mem_ball_self (by positivity), ?_⟩
  exact WanderingDynamics.isNormalSequenceOn_of_shift
    (ComplexDynamics.sphericalIterate f) (ball z (r / 4)) N hnormal

end WanderingDynamics.Paper
