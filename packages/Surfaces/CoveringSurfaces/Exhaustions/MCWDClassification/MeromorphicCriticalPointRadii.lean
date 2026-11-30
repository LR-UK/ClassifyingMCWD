module
public import MCWDClassification.MeromorphicCompactRegularTargetOverlay
public import MCWDClassification.MeromorphicCountableCriticalValues
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

@[expose] public section
noncomputable section
open Set Filter Function MeasureTheory
open scoped Topology
namespace WanderingDynamics.PlaneMeromorphicMap

/-- The actual SOURCE critical set on an open regular domain is countable.
The existing finite critical-point theorem on compact analytic sets and a
compact source covering are reused; properness is not needed. -/
theorem countable_criticalPoints_on_regular_open
    (f : PlaneMeromorphicMap) (hn : ¬ ∃ c, ∀ w, f.representative w = c)
    (U : TopologicalSpace.Opens ℂ) (hU : (U : Set ℂ) ⊆ f.regularSet) :
    (MCWDClassification.planeCriticalPoints f.representative U).Countable := by
  let : LocallyCompactSpace U := U.isOpen.locallyCompactSpace
  let K (n : ℕ) := (Subtype.val : U → ℂ) '' compactCovering U n
  have hKk (n : ℕ) : IsCompact (K n) :=
    (isCompact_compactCovering U n).image continuous_subtype_val
  have hKU (n : ℕ) : K n ⊆ (U : Set ℂ) := by
    rintro p ⟨u, _, rfl⟩
    exact u.property
  have hfinite (n : ℕ) : {p ∈ K n | deriv f.representative p = 0}.Finite :=
    FunctionTheory.finite_critical_points_of_locally_nonconstant (hKk n)
      (f.analyticOnNhd_regularSet.mono ((hKU n).trans hU))
      (fun p _ => f.not_eventually_const hn p)
  have heq : MCWDClassification.planeCriticalPoints f.representative U =
      ⋃ n, {p ∈ K n | deriv f.representative p = 0} := by
    ext p
    constructor
    · rintro ⟨hpU, hpd⟩
      obtain ⟨n, hn⟩ := exists_mem_compactCovering (⟨p, hpU⟩ : U)
      exact mem_iUnion.mpr ⟨n, ⟨⟨⟨p, hpU⟩, hn, rfl⟩, hpd⟩⟩
    · intro hp
      obtain ⟨n, hpn, hpd⟩ := mem_iUnion.mp hp
      exact ⟨hKU n hpn, hpd⟩
  rw [heq]
  exact countable_iUnion (fun n => (hfinite n).countable)

/-- Critical-point norms form a derived null radius set. Outside it, EVERY
point of the actual source cutting circle is noncritical. -/
theorem null_critical_point_radii_on_regular_open
    (f : PlaneMeromorphicMap) (hn : ¬ ∃ c, ∀ w, f.representative w = c)
    (U : TopologicalSpace.Opens ℂ) (hU : (U : Set ℂ) ⊆ f.regularSet) :
    let Q := norm '' MCWDClassification.planeCriticalPoints f.representative U
    volume Q = 0 ∧ ∀ R ∉ Q, ∀ p ∈ (U : Set ℂ), ‖p‖ = R → deriv f.representative p ≠ 0 := by
  refine ⟨((f.countable_criticalPoints_on_regular_open hn U hU).image norm).measure_zero volume, ?_⟩
  intro R hR p hp hnorm hcrit
  exact hR ⟨p, ⟨hp, hcrit⟩, hnorm⟩

end WanderingDynamics.PlaneMeromorphicMap

