module
public import MCWDClassification.SurfaceRegularLevelMap
public import Mathlib.Topology.IsLocalHomeomorph

@[expose] public section
open Set Function Filter InnerProductSpace
open scoped Topology Manifold
noncomputable section
namespace MCWDClassification
variable {M N : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
  [IsManifold 𝓘(ℂ) 1 M] [TopologicalSpace N] [ChartedSpace ℂ N]
  [IsManifold 𝓘(ℂ) 1 N]

/-- Transfer the complex inverse-function theorem through the surface charts. -/
theorem surface_local_homeomorph_of_chart_deriv_ne_zero
    (f : M → N) (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f) (x : M)
    (hd : deriv (surfaceMapInCharts f x) (chartAt ℂ x x) ≠ 0) :
    ∃ e : OpenPartialHomeomorph M N, x ∈ e.source ∧ (e : M → N) = f := by
  let c := chartAt ℂ x
  let d := chartAt ℂ (f x)
  have hc : c x ∈ c.target := c.map_source (mem_chart_source ℂ x)
  have ha := analyticAt_surfaceMapInCharts f hf x
  have hs := ha.hasStrictDerivAt.hasStrictFDerivAt_equiv hd
  have hg : IsLocalHomeomorphOn ((d ∘ f) ∘ c.symm) {c x} := by
    intro y hy
    obtain rfl := mem_singleton_iff.mp hy
    exact ⟨hs.toOpenPartialHomeomorph (surfaceMapInCharts f x),
      hs.mem_toOpenPartialHomeomorph_source, rfl⟩
  have hci : IsLocalHomeomorphOn c.symm {c x} :=
    (IsLocalHomeomorphOn.OpenPartialHomeomorph.isLocalHomeomorphOn c.symm).mono (singleton_subset_iff.mpr hc)
  have hcf := hg.of_comp_right hci
  have himage : c.symm '' {c x} = {x} := by
    rw [image_singleton, c.left_inv (mem_chart_source ℂ x)]
  rw [himage] at hcf
  have hdloc : IsLocalHomeomorphOn d (f '' {x}) := by
    apply (IsLocalHomeomorphOn.OpenPartialHomeomorph.isLocalHomeomorphOn d).mono
    simpa only [image_singleton, singleton_subset_iff] using mem_chart_source ℂ (f x)
  obtain ⟨e, he, hef⟩ := (hcf.of_comp_left hdloc (fun _ _ => hf.continuous.continuousAt))
    x (mem_singleton x)
  exact ⟨e, he, hef.symm⟩

/--Source: source/MCWD.pdf.                     
                                                                      -/
theorem surface_local_homeomorph_of_regular_level_recurrence
    (f : M → N) (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f)
    (u : M → ℝ) (v : N → ℝ) (hrec : ∀ y, u y = v (f y)) (x : M)
    (hv : RiemannDynamics.MHarmonicAt v (f x))
    (hu : fderiv ℝ (u ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) ≠ 0) :
    ∃ e : OpenPartialHomeomorph M N, x ∈ e.source ∧ (e : M → N) = f := by
  exact surface_local_homeomorph_of_chart_deriv_ne_zero f hf x
    (surface_regular_level_recurrence f hf u v hrec x hv hu).1

end MCWDClassification
