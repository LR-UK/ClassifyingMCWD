module
public import MCWDClassification.AnalyticHalfArcExactAxisReparameterization
public import MCWDClassification.AnalyticArcCountableCharts
@[expose] public section
noncomputable section
open Set Function Filter
open scoped Topology
namespace MCWDClassification

/-- A genuine analytic full extension gives a regular analytic ambient unit
parameter with EXACT images of a shorter original physical half-arc. -/
theorem analytic_extended_half_arc_exact_axis_parameter
    {A : Set ℂ} (γ : ℝ → ℂ) (p : ℂ)
    (hc : ContinuousOn γ (Icc 0 1)) (hi : InjOn γ (Icc 0 1)) (hzero : γ 0 = p)
    (hA : FunctionTheory.HasRegularAnalyticArcAt A p)
    (hextend : ∀ᶠ z in 𝓝 p,z ∈ γ '' Icc 0 1 → z ∈ A)
    (N : Set ℂ) (hN : IsOpen N) (hpN : p ∈ N) :
    ∃ (a : ℝ) (β : ℝ → ℂ),0 < a ∧ a < 1 ∧ γ '' Icc 0 a ⊆ N ∧
      AnalyticOnNhd ℝ β (Icc 0 1) ∧ (∀ t ∈ Icc 0 1,deriv β t ≠ 0) ∧
      InjOn β (Icc 0 1) ∧ β 0 = p ∧ β 1 = γ a ∧
      β '' Icc 0 1 = γ '' Icc 0 a ∧ β '' Ioo 0 1 = γ '' Ioo 0 a ∧
      ∃ (e : OpenPartialHomeomorph ℂ ℂ) (d : ℝ),
        AnalyticOnNhd ℂ e e.source ∧ AnalyticOnNhd ℂ e.symm e.target ∧ d ≠ 0 ∧
        (∀ t ∈ Icc (0 : ℝ) 1,(((d*t : ℝ) : ℂ)*Complex.I) ∈ e.target) ∧
        ∀ t : ℝ,β t = e.symm (((d*t : ℝ) : ℂ)*Complex.I) := by
  obtain ⟨e,hp,he,hei,he0,haxis⟩ := hA
  have hγaxis : ∀ᶠ z in 𝓝 p,z ∈ γ '' Icc 0 1 → (e z).re = 0 := by
    filter_upwards [hextend,e.open_source.mem_nhds hp] with z hz hze hzγ
    exact (haxis z hze).mp (hz hzγ)
  obtain ⟨a,d,ha,ha1,hd,htarget,hsub,hβa,hβd,hβi,hβ0,hβ1,hcc,hoo⟩ :=
    analytic_half_arc_exact_axis_reparameterization γ p hc hi hzero e hp he0 hei hγaxis N hN hpN
  exact ⟨a,(fun t => e.symm (((d*t : ℝ) : ℂ)*Complex.I)),ha,ha1,hsub,hβa,hβd,hβi,hβ0,hβ1,hcc,hoo,e,d,he,hei,hd,htarget,fun _ => rfl⟩
end MCWDClassification
