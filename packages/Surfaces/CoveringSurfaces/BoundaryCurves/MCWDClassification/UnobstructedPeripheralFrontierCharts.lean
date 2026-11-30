module
public import MCWDClassification.RetainedSelectedPeripheralGerms
public import MCWDClassification.AnalyticArcRealCharts
@[expose] public section
noncomputable section
open Set Function Filter
open scoped Topology
namespace MCWDClassification

/-- Away from a CLOSED removed obstacle, the actual inner frontier has
exactly the ORIGINAL frontier germ. No local-disjointness or boundary
identity is assumed; the neighborhood is the obstacle complement. -/
theorem frontier_sdiff_closed_eventually_eq_frontier
    {X : Type*} [TopologicalSpace X] {W K : Set X} (hK : IsClosed K)
    (p : X) (hp : p ∉ K) :
    ∀ᶠ z in 𝓝 p,z ∈ frontier (W \ K) ↔ z ∈ frontier W := by
  have hfront : frontier (W \ K) ∩ Kᶜ = frontier W ∩ Kᶜ := by
    simpa only [sdiff_eq] using frontier_inter_open_inter (s := W) hK.isOpen_compl
  filter_upwards [hK.isOpen_compl.mem_nhds hp] with z hz
  constructor
  · intro h
    exact (hfront ▸ (show z ∈ frontier (W \ K) ∩ Kᶜ from ⟨h,hz⟩)).1
  · intro h
    exact (hfront.symm ▸ (show z ∈ frontier W ∩ Kᶜ from ⟨h,hz⟩)).1

/-- Transfer a genuine retained original frontier-axis germ to the SAME
inner-region frontier at an unobstructed point, then reuse the checked
axis-to-real-chart construction. No inner Jordan/chart premise. -/
theorem real_chart_on_inner_frontier_away_closed_obstacle
    {W K : Set ℂ} (hK : IsClosed K) (p : frontier (W \ K)) (hpK : (p : ℂ) ∉ K)
    (e : OpenPartialHomeomorph ℂ ℂ) (hpe : (p : ℂ) ∈ e.source)
    (haxis : ∀ᶠ z in 𝓝 (p : ℂ),z ∈ frontier W ↔ (e z).re = 0) :
    ∃ q : OpenPartialHomeomorph (frontier (W \ K)) ℝ,p ∈ q.source := by
  have hgerm : ∀ᶠ z in 𝓝 (p : ℂ),z ∈ frontier (W \ K) ↔ (e z).re = 0 := by
    filter_upwards [frontier_sdiff_closed_eventually_eq_frontier hK (p : ℂ) hpK,haxis] with z h1 h2
    exact h1.trans h2
  obtain ⟨O,hOaxis,hO,hpO⟩ := mem_nhds_iff.mp hgerm
  let c := e.restr O
  have hpc : (p : ℂ) ∈ c.source := by
    rw [e.restr_source' O hO]
    exact ⟨hpe,hpO⟩
  have hcaxis : ∀ z ∈ c.source,z ∈ frontier (W \ K) ↔ (c z).re = 0 := by
    intro z hz
    change z ∈ (e.restr O).source at hz
    rw [e.restr_source' O hO] at hz
    exact hOaxis hz.2
  exact real_chart_on_subtype_of_axis_coordinate c (frontier (W \ K)) p hpc hcaxis

/-- ACTUAL unobstructed original peripheral middles: the selected retained
physical edge derives its OWN frontier axis, closed-obstacle exclusion
preserves it, and the SAME inner frontier obtains a real chart. -/
theorem retained_unobstructed_inner_frontier_real_chart
    {S W K : Set ℂ} (hK : IsClosed K)
    (γ : ℝ → S) (e : OpenPartialHomeomorph ℂ ℂ)
    (d a b : ℝ) (hd : d ≠ 0) (hopen : IsOpen (γ '' Ioo a b))
    (htarget : ∀ t ∈ Icc a b,(((d*t : ℝ) : ℂ)*Complex.I) ∈ e.target)
    (hparam : ∀ t ∈ Icc a b,(γ t : ℂ) = e.symm (((d*t : ℝ) : ℂ)*Complex.I))
    (hsupport : frontier W ⊆ S) (hselected : ∀ t ∈ Ioo a b,(γ t : ℂ) ∈ frontier W)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Ioo a b) (hpK : (γ t₀ : ℂ) ∉ K)
    (hpA : (γ t₀ : ℂ) ∈ frontier (W \ K)) :
    ∃ q : OpenPartialHomeomorph (frontier (W \ K)) ℝ,
      (⟨(γ t₀ : ℂ),hpA⟩ : frontier (W \ K)) ∈ q.source := by
  have hpe : (γ t₀ : ℂ) ∈ e.source := by
    rw [hparam t₀ (Ioo_subset_Icc_self ht₀)]
    exact e.map_target (htarget t₀ (Ioo_subset_Icc_self ht₀))
  exact real_chart_on_inner_frontier_away_closed_obstacle hK ⟨(γ t₀ : ℂ),hpA⟩ hpK e hpe
    (retained_selected_boundary_axis_germ γ e d a b hd hopen htarget hparam hsupport hselected ht₀)
end MCWDClassification
