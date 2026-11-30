module
public import MCWDClassification.SurfaceHarmonicCoordinates
public import BoundedWanderingDomains.Surfaces.PlaneReading

@[expose] public section
open Set Function Filter Topology InnerProductSpace AreaDeficit.Surfaces
open scoped Manifold
noncomputable section
namespace MCWDClassification

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
  [IsManifold 𝓘(ℂ) 1 M]

/-- Harmonic surface functions pull back to harmonic plane functions along
holomorphic maps. The proof reads the surface function in its existing
RiemannDynamics chart and uses conformal invariance there. -/
theorem harmonicOnNhd_comp_surface_harmonic
    (u : M → ℝ) (hu : RiemannDynamics.MHarmonicOn u univ)
    (f : ℂ → M) (V : Set ℂ) (hV : IsOpen V)
    (hf : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f V) :
    HarmonicOnNhd (u ∘ f) V := by
  intro z hz
  let e := chartAt ℂ (f z)
  let W := V ∩ f ⁻¹' e.source
  have hW : IsOpen W := hf.continuousOn.isOpen_inter_preimage hV e.open_source
  have hzW : z ∈ W := ⟨hz, mem_chart_source ℂ (f z)⟩
  have hdiff : DifferentiableOn ℂ (e ∘ f) W := by
    intro w hw
    have hew := (mdifferentiable_chart (I := 𝓘(ℂ)) (f z)).mdifferentiableAt hw.2
    have hfw := (hf w hw.1).mdifferentiableAt (hV.mem_nhds hw.1)
    exact (hew.comp w hfw).differentiableAt.differentiableWithinAt
  have ha : AnalyticAt ℂ (e ∘ f) z := hdiff.analyticAt (hW.mem_nhds hzW)
  have hh : HarmonicAt (u ∘ e.symm) ((e ∘ f) z) := hu (f z) (mem_univ _)
  have hc := RiemannDynamics.harmonicAt_comp_analyticAt hh ha
  have heq : (u ∘ e.symm) ∘ (e ∘ f) =ᶠ[𝓝 z] u ∘ f := by
    filter_upwards [hW.mem_nhds hzW] with w hw
    simp only [comp_apply, e.left_inv hw.2]
  exact (harmonicAt_congr_nhds heq).mp hc

/-- A total extension of a disc map; only values inside the disc are used.
The value outside the disc is immaterial. -/
def discMapExtension {Y : Type*} (f : unitDisc → Y) (z : ℂ) : Y := by
  classical
  exact if hz : z ∈ Metric.ball (0 : ℂ) 1 then f ⟨z, hz⟩
    else f ⟨0, Metric.mem_ball_self zero_lt_one⟩

@[simp] theorem discMapExtension_coe {Y : Type*} (f : unitDisc → Y) (z : unitDisc) :
    discMapExtension f z = f z := by
  unfold discMapExtension
  rw [dite_eq_left (show (z : ℂ) ∈ Metric.ball (0 : ℂ) 1 from z.property)]

omit [IsManifold 𝓘(ℂ) 1 M] in
/-- The extension of a holomorphic disc map is holomorphic on the open disc. -/
theorem discMapExtension_mdifferentiableOn (f : unitDisc → M)
    (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f) :
    MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (discMapExtension f) (Metric.ball (0 : ℂ) 1) := by
  intro z hz
  have heq : (fun w : unitDisc => discMapExtension f w) = f :=
    funext (discMapExtension_coe f)
  have hh : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ)
      (fun w : unitDisc => discMapExtension f w) ⟨z, hz⟩ := by
    rw [heq]
    exact hf ⟨z, hz⟩
  exact (mdifferentiableAt_subtype_iff.mp hh).mdifferentiableWithinAt

end MCWDClassification
