module
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.MeasureTheory.Measure.OpenPos

/-!
Faithful standalone selection from the author-owned WanderingDynamics project,
Section08CircleHarmonicMeasure.lean. Original source and Apache2 licence hashes
are recorded in audit/references/Section5WanderingAngularMeasureReuse_2026-11-07.json.
Only unrelated imports and later unused statements are omitted.
-/

@[expose] public section
open Set Metric MeasureTheory
open scoped Topology ENNReal

namespace WanderingDynamics.Paper

set_option autoImplicit false

local instance : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

/-- The standard parametrization of the unit circle by angles modulo
`2π`. -/
noncomputable def angularCircleMap : AddCircle (2 * Real.pi) → ℂ :=
  fun t => fourier 1 t

theorem angularCircleMap_continuous : Continuous angularCircleMap := by
  exact (fourier (T := 2 * Real.pi) 1).continuous

theorem angularCircleMap_mem_circle (t : AddCircle (2 * Real.pi)) :
    angularCircleMap t ∈ sphere (0 : ℂ) 1 := by
  have hn : ‖angularCircleMap t‖ = 1 := by
    change ‖fourier 1 t‖ = 1
    rw [fourier_apply, one_zsmul]
    exact Circle.norm_coe _
  simpa [mem_sphere, dist_zero_right] using hn

/-- Normalized angular harmonic measure on the unit-circle boundary. -/
noncomputable def unitDiscAngularHarmonicMeasure : Measure ℂ :=
  Measure.map angularCircleMap
    (AddCircle.haarAddCircle : Measure (AddCircle (2 * Real.pi)))

theorem unitDiscAngularHarmonicMeasure_univ :
    unitDiscAngularHarmonicMeasure univ = 1 := by
  simp [unitDiscAngularHarmonicMeasure,
    Measure.map_apply angularCircleMap_continuous.measurable]


end WanderingDynamics.Paper
