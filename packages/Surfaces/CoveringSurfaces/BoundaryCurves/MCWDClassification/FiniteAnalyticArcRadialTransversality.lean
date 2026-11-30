module
public import MCWDClassification.NoncriticalAnalyticArcPullback
public import MCWDClassification.AnalyticArcCriticalRadii
public import MCWDClassification.TransverseArcCircleIsolation

@[expose] public section
noncomputable section
open Set Metric MeasureTheory Filter
open scoped Topology
namespace MCWDClassification

/-- An actual analytic arc chart through `p`, whose imaginary-axis
parameter has nonzero radial derivative there. This is the literal
certificate supplied by the existing one-dimensional Sard argument. -/
def RadialTransverseAnalyticArcAt (S : Set ℂ) (p : ℂ) : Prop :=
  ∃ (e : OpenPartialHomeomorph ℂ ℂ) (t : ℝ),
    p ∈ e.source ∧ AnalyticOnNhd ℂ e e.source ∧
    AnalyticOnNhd ℂ e.symm e.target ∧
    (∀ w ∈ e.source, w ∈ S ↔ (e w).re = 0) ∧
    (t : ℂ)*Complex.I ∈ e.target ∧ e.symm ((t : ℂ)*Complex.I) = p ∧
    DifferentiableAt ℝ (fun q : ℝ => dist (e.symm ((q : ℂ)*Complex.I)) (0 : ℂ)) t ∧
    deriv (fun q : ℝ => dist (e.symm ((q : ℂ)*Complex.I)) (0 : ℂ)) t ≠ 0

/-- A finite family of actual regular analytic source sets has one null
exceptional radius set. The countable charts and Sard nullity are derived
by the existing analytic-arc theorem, not assumed as data. -/
theorem finite_regular_analytic_arcs_null_radial_transversality
    (s : Finset (Set ℂ))
    (harcs : ∀ S ∈ s, ∀ p ∈ S, FunctionTheory.HasRegularAnalyticArcAt S p) :
    ∃ N : Set ℝ, volume N = 0 ∧ (0 : ℝ) ∈ N ∧
      ∀ r, r ∉ N → ∀ S ∈ s, ∀ p ∈ S, ‖p‖ = r →
        RadialTransverseAnalyticArcAt S p := by
  classical
  have hchoice : ∀ S : s, ∃ N : Set ℝ, volume N = 0 ∧ (0 : ℝ) ∈ N ∧
      ∀ r, r ∉ N → ∀ p ∈ (S : Set ℂ), ‖p‖ = r →
        RadialTransverseAnalyticArcAt S p := by
    intro S
    exact exists_null_critical_radii_of_regular_analytic_arcs (harcs S S.property)
  choose B hB using hchoice
  let N : Set ℝ := {0} ∪ ⋃ S : s, B S
  refine ⟨N, measure_union_null (by simp)
    ((measure_iUnion_null_iff).mpr (fun S => (hB S).1)), Or.inl (mem_singleton 0), ?_⟩
  intro r hr S hS p hp hpr
  exact (hB ⟨S,hS⟩).2.2 r
    (fun h => hr (Or.inr (mem_iUnion.mpr ⟨⟨S,hS⟩,h⟩))) p hp hpr

/-- The actual radial-chart certificate isolates circle intersections;
compactness therefore proves finiteness. -/
theorem compact_finite_of_radial_transverse_analytic_arcs
    {K S : Set ℂ} (hK : IsCompact K) (r : ℝ) (hKr : K ⊆ sphere (0 : ℂ) r)
    (hcharts : ∀ p ∈ K, RadialTransverseAnalyticArcAt S p) : K.Finite := by
  apply compact_finite_of_radial_transverse_charts hK r hKr
  intro p hp
  obtain ⟨e,t,hpe,_,_,haxis,ht,hpt,hd,hne⟩ := hcharts p hp
  exact ⟨e,t,hpe,haxis,ht,hpt,hd,hne⟩

end MCWDClassification
