module
public import RiemannDynamics.Uniformization.Perron.SurfaceHarmonic
public import Mathlib.Geometry.Manifold.MFDeriv.Atlas
public import Mathlib.Geometry.Manifold.MFDeriv.FDeriv

@[expose] public section
open Set Function Filter Topology
open scoped Manifold
noncomputable section
namespace MCWDClassification

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
  [IsManifold 𝓘(ℂ) 1 M]

/-- The imaginary part of a holomorphic local coordinate is harmonic in
RiemannDynamics' chart-local surface sense. This supplies the local analytic
step in the construction of Theorem 5.1, line 1133. -/
theorem mharmonicAt_im_of_mdifferentiableOn {f : M → ℂ} {V : Set M}
    (hV : IsOpen V) (hf : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f V)
    {x : M} (hx : x ∈ V) : RiemannDynamics.MHarmonicAt (fun y => (f y).im) x := by
  let e := chartAt ℂ x
  have hex : e x ∈ e.target := e.map_source (mem_chart_source ℂ x)
  have hev : e.symm (e x) ∈ V := by
    rw [e.left_inv (mem_chart_source ℂ x)]
    exact hx
  let W := e.target ∩ e.symm ⁻¹' V
  have hW : W ∈ 𝓝 (e x) := inter_mem (e.open_target.mem_nhds hex)
    ((e.continuousAt_symm hex).preimage_mem_nhds (hV.mem_nhds hev))
  have hdiff : DifferentiableOn ℂ (f ∘ e.symm) W := by
    intro w hw
    have hfs := (hf (e.symm w) hw.2).mdifferentiableAt (hV.mem_nhds hw.2)
    have hes := (mdifferentiable_chart (I := 𝓘(ℂ)) x).mdifferentiableAt_symm hw.1
    exact (hfs.comp w hes).differentiableAt.differentiableWithinAt
  exact (hdiff.analyticAt hW).harmonicAt_im

/-- Local equality with an imaginary holomorphic coordinate is sufficient;
no global holomorphic potential on the surface is assumed. -/
theorem mharmonicAt_of_local_imaginary_coordinate {u : M → ℝ} {f : M → ℂ}
    {V : Set M} (hV : IsOpen V) (hf : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f V)
    (hu : ∀ y ∈ V, u y = (f y).im) {x : M} (hx : x ∈ V) :
    RiemannDynamics.MHarmonicAt u x := by
  have hh := mharmonicAt_im_of_mdifferentiableOn hV hf hx
  let e := chartAt ℂ x
  have hex : e x ∈ e.target := e.map_source (mem_chart_source ℂ x)
  have hev : e.symm (e x) ∈ V := by
    rw [e.left_inv (mem_chart_source ℂ x)]
    exact hx
  have heq : (fun w => (f (e.symm w)).im) =ᶠ[𝓝 (e x)] u ∘ e.symm := by
    filter_upwards [(e.continuousAt_symm hex).preimage_mem_nhds (hV.mem_nhds hev)] with w hw
    exact (hu (e.symm w) hw).symm
  exact (InnerProductSpace.harmonicAt_congr_nhds heq).mp hh

end MCWDClassification
