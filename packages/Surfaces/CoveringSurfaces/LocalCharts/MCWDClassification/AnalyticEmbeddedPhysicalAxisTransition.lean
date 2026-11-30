module
public import MCWDClassification.AnalyticAxisChartTransition
@[expose] public section
noncomputable section
open Set Filter Function
open scoped Topology
namespace MCWDClassification
/-- An embedded analytic curve CONTAINED in the physical carrier derives
its noncritical real transition to a chart straightening the WHOLE carrier.
No chart attached to the original edge is assumed to straighten that whole
carrier. Injectivity is derived from the embedded ambient curve. -/
theorem analytic_embedded_curve_physical_axis_transition
    {β : ℝ → ℂ} {J : Set ℝ} {S : Set ℂ} (hJ : IsOpen J)
    (hβ : AnalyticOnNhd ℝ β J) (hd : ∀ v ∈ J,deriv β v ≠ 0)
    (hi : InjOn β J) (hS : MapsTo β J S)
    (b : OpenPartialHomeomorph ℂ ℂ) (hb : AnalyticOnNhd ℂ b b.source)
    (hSb : ∀ z ∈ b.source,z ∈ S ↔ (b z).re = 0) :
    let J₀ := J ∩ β ⁻¹' b.source
    let α : ℝ → ℂ := fun v => b.symm ((v : ℂ)*Complex.I)
    let h : ℝ → ℝ := fun v => (b (β v)).im
    IsOpen J₀ ∧ AnalyticOnNhd ℝ h J₀ ∧ (∀ v ∈ J₀,deriv h v ≠ 0) ∧
      InjOn h J₀ ∧ ∀ v ∈ J₀,
        β v ∈ b.source ∧ b (β v) = (h v : ℂ)*Complex.I ∧ β v = α (h v) := by
  let J₀ := J ∩ β ⁻¹' b.source
  let α : ℝ → ℂ := fun v => b.symm ((v : ℂ)*Complex.I)
  let h : ℝ → ℝ := fun v => (b (β v)).im
  have hJ₀ : IsOpen J₀ := hβ.continuousOn.isOpen_inter_preimage hJ b.open_source
  have hlocal (v : ℝ) (hv : v ∈ J₀) :
      ∃ I : Set ℝ,IsOpen I ∧ v ∈ I ∧ AnalyticOnNhd ℝ h I ∧
        (∀ u ∈ I,deriv h u ≠ 0) ∧
        ∀ u ∈ I,β u ∈ b.source ∧ b (β u) = (h u : ℂ)*Complex.I ∧ β u = α (h u) := by
    have haxis : ∀ᶠ u : ℝ in 𝓝 v,(b (β u)).re = 0 := by
      filter_upwards [hJ₀.mem_nhds hv] with u hu
      exact (hSb _ hu.2).mp (hS hu.1)
    simpa only [id_eq] using
      exists_nondegenerate_analytic_boundary_parameter_transition (F := id)
        (hβ v hv.1) (hd v hv.1) analyticAt_id (by simp) b hb hv.2 haxis
  have hh : AnalyticOnNhd ℝ h J₀ := by
    intro v hv
    obtain ⟨I,_,hvI,hI,_,_⟩ := hlocal v hv
    exact hI v hvI
  have hhd : ∀ v ∈ J₀,deriv h v ≠ 0 := by
    intro v hv
    obtain ⟨I,_,hvI,_,hI,_⟩ := hlocal v hv
    exact hI v hvI
  have hcoords (v : ℝ) (hv : v ∈ J₀) :
      β v ∈ b.source ∧ b (β v) = (h v : ℂ)*Complex.I ∧ β v = α (h v) := by
    obtain ⟨I,_,hvI,_,_,hI⟩ := hlocal v hv
    exact hI v hvI
  refine ⟨hJ₀,hh,hhd,?_,hcoords⟩
  intro v hv u hu heq
  apply hi hv.1 hu.1
  exact (hcoords v hv).2.2.trans ((congrArg α heq).trans (hcoords u hu).2.2.symm)
end MCWDClassification
