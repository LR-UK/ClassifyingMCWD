module
public import MCWDClassification.SourceRealChartsAnalyticHalfGerms
public import MCWDClassification.JordanCurveAxisCharts
public import MCWDClassification.AnalyticArcRealCharts
@[expose] public section
noncomputable section
open Set Function Filter
open scoped Topology
namespace MCWDClassification
/-- A finite disjoint Jordan carrier and its actual finite analytic-curve
cover derive the extended half-arcs required for the physical-image
subdivision. The real charts are supplied by Schoenflies, not assumed;
no polygonal certificate for this carrier occurs. -/
theorem finite_jordan_analytic_cover_half_germs
    {ι : Type*} [Fintype ι] (K : Set ℂ)
    (J : Finset (Set ℂ)) (hJ : ∀ A ∈ J,TauCeti.IsJordanCurve A)
    (hdis : ∀ A ∈ J,∀ B ∈ J,A ≠ B → Disjoint A B)
    (hfront : K = ⋃ A ∈ J,A) (S : ι → Set ℂ)
    (hcover : K ⊆ ⋃ i,S i) (hcompact : ∀ i,IsCompact (K ∩ S i))
    (hregular : ∀ i,∀ p ∈ K ∩ S i,FunctionTheory.HasRegularAnalyticArcAt (S i) p) :
    ∀ p ∈ K,∃ (m : ℕ) (γ : Fin m → ℝ → ℂ) (A : Fin m → Set ℂ),
      (∀ i,ContinuousOn (γ i) (Icc 0 1) ∧ InjOn (γ i) (Icc 0 1) ∧
        γ i 0 = p ∧ γ i '' Icc 0 1 ⊆ K) ∧
      (∀ i,FunctionTheory.HasRegularAnalyticArcAt (A i) p) ∧
      (∀ i,∀ᶠ z in 𝓝 p,z ∈ γ i '' Icc 0 1 → z ∈ A i) ∧
      (∀ᶠ z in 𝓝 p,z ∈ K ↔ z ∈ ⋃ i,γ i '' Icc 0 1) := by
  have hcharts (p : K) : ∃ e : OpenPartialHomeomorph K ℝ,p ∈ e.source := by
    have hp : p.val ∈ ⋃ A ∈ J,A := by rw [←hfront];exact p.property
    obtain ⟨e,hpe,_he0,haxis⟩ := exists_finite_jordan_family_axis_coordinate J hJ hdis hp
    have haxisK : ∀ w ∈ e.source,w ∈ K ↔ (e w).re = 0 := by
      simpa only [hfront] using haxis
    exact real_chart_on_subtype_of_axis_coordinate e K p hpe haxisK
  exact source_real_charts_finite_analytic_cover_half_germs K S hcharts hcover hcompact hregular
end MCWDClassification
