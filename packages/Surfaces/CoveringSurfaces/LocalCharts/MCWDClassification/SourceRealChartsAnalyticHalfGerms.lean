module
public import MCWDClassification.RealChartTwoHalfArcGerms
public import MCWDClassification.HalfArcAnalyticExtensionSelection
@[expose] public section
noncomputable section
open Set Function Filter
open scoped Topology
namespace MCWDClassification

/-- Real charts on the ACTUAL source carrier and a finite compact cover by
regular analytic full curves DERIVE the finite analytically extended
half-arc germs at EVERY source point, including arbitrary corners. The
punctured half-arcs choose extensions by connectedness; no corner-case
analyticity or half-arc family is supplied as input. -/
theorem source_real_charts_finite_analytic_cover_half_germs
    {ι : Type*} [Fintype ι] (K : Set ℂ) (S : ι → Set ℂ)
    (hcharts : ∀ p : K,∃ e : OpenPartialHomeomorph K ℝ,p ∈ e.source)
    (hcover : K ⊆ ⋃ i,S i) (hcompact : ∀ i,IsCompact (K ∩ S i))
    (hregular : ∀ i,∀ p ∈ K ∩ S i,FunctionTheory.HasRegularAnalyticArcAt (S i) p) :
    ∀ p ∈ K,∃ (m : ℕ) (γ : Fin m → ℝ → ℂ) (A : Fin m → Set ℂ),
      (∀ i,ContinuousOn (γ i) (Icc 0 1) ∧ InjOn (γ i) (Icc 0 1) ∧
        γ i 0 = p ∧ γ i '' Icc 0 1 ⊆ K) ∧
      (∀ i,FunctionTheory.HasRegularAnalyticArcAt (A i) p) ∧
      (∀ i,∀ᶠ z in 𝓝 p,z ∈ γ i '' Icc 0 1 → z ∈ A i) ∧
      (∀ᶠ z in 𝓝 p,z ∈ K ↔ z ∈ ⋃ i,γ i '' Icc 0 1) := by
  classical
  intro p hpK
  obtain ⟨e,hpe⟩ := hcharts ⟨p,hpK⟩
  obtain ⟨γ,hγ,hgerm⟩ := real_chart_two_half_arc_germs K ⟨p,hpK⟩ e hpe
  have hext (b : Bool) := half_arc_eventually_in_one_analytic_extension K S p hpK
    hcover hcompact hregular (γ b) (hγ b).1 (hγ b).2.1 (hγ b).2.2.1 (hγ b).2.2.2
  choose j hj hextend using hext
  refine ⟨2,(fun i => γ (finTwoEquiv i)),(fun i => S (j (finTwoEquiv i))),
    (fun i => hγ (finTwoEquiv i)),(fun i => hregular _ p (hj _)),
    (fun i => hextend (finTwoEquiv i)),?_⟩
  filter_upwards [hgerm] with z hz
  rw [hz]
  constructor
  · intro h
    obtain ⟨b,hb⟩ := mem_iUnion.mp h
    exact mem_iUnion.mpr ⟨finTwoEquiv.symm b,by simpa only [Equiv.apply_symm_apply] using hb⟩
  · intro h
    obtain ⟨i,hi⟩ := mem_iUnion.mp h
    exact mem_iUnion.mpr ⟨finTwoEquiv i,hi⟩
end MCWDClassification
