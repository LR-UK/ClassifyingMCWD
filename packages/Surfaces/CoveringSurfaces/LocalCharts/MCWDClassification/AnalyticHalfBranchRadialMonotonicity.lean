module
public import TauCeti.Analysis.Contour.Crossing.Monotonicity
public import TauCeti.Analysis.Contour.ExitTime
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000
open Set Filter Function Metric
open scoped Topology
namespace MCWDClassification

/-- Thin reuse of Tau Ceti's EXISTING one-sided derivative-limit theorem.
Analyticity supplies derivative continuity and eventual differentiability.
The actual curve is retained, and the positive radial window stays inside
any prescribed positive parameter bound. -/
theorem analytic_half_branch_exists_radial_window
    {γ : ℝ → ℂ} (hγ : AnalyticAt ℝ γ 0) (hd : deriv γ 0 ≠ 0)
    {b : ℝ} (hb : 0 < b) :
    ∃ r : ℝ, 0 < r ∧ r ≤ b ∧ AnalyticOnNhd ℝ γ (Icc 0 r) ∧
      StrictMonoOn (fun t => ‖γ t - γ 0‖) (Icc 0 r) := by
  have hdiff : ∀ᶠ t in 𝓝[>] (0 : ℝ), DifferentiableAt ℝ γ t :=
    (hγ.eventually_analyticAt.mono (fun _ h => h.differentiableAt)).filter_mono nhdsWithin_le_nhds
  obtain ⟨r₀,hr₀,hmono⟩ := TauCeti.Contour.exists_strictMonoOn_norm_sub_right
    (γ := γ) (t₀ := 0) rfl hd
    (hγ.deriv.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) hγ.continuousAt hdiff
  have hmono₀ : StrictMonoOn (fun t => ‖γ t - γ 0‖) (Icc 0 r₀) := by
    simpa only [zero_add] using hmono
  obtain ⟨ε,hε,hεa⟩ := Metric.mem_nhds_iff.mp hγ.eventually_analyticAt
  let r := min r₀ (min (ε/2) b)
  have hr : 0 < r := lt_min hr₀ (lt_min (half_pos hε) hb)
  have hrε : r < ε := (min_le_right r₀ _).trans_lt
    ((min_le_left (ε/2) b).trans_lt (half_lt_self hε))
  have hr₀le : r ≤ r₀ := min_le_left _ _
  refine ⟨r,hr,(min_le_right r₀ _).trans (min_le_right (ε/2) b),?_,?_⟩
  · intro t ht
    apply hεa
    simpa only [mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg ht.1] using ht.2.trans_lt hrε
  · exact hmono₀.mono (Icc_subset_Icc_right hr₀le)

/-- Every sufficiently small circle meets the ACTUAL positive analytic
half-branch at one and only one parameter. Existence uses the already proved
Tau Ceti first-exit API; uniqueness comes from its derived radial monotonicity.
No supplied circle-crossing or ray-monotonicity premise is used. -/
theorem analytic_half_branch_unique_small_circle_parameter
    {γ : ℝ → ℂ} (hγ : AnalyticAt ℝ γ 0) (hd : deriv γ 0 ≠ 0)
    {b : ℝ} (hb : 0 < b) :
    ∃ r ρ : ℝ, 0 < r ∧ r ≤ b ∧ 0 < ρ ∧
      AnalyticOnNhd ℝ γ (Icc 0 r) ∧
      StrictMonoOn (fun t => ‖γ t - γ 0‖) (Icc 0 r) ∧
      ∀ ε ∈ Ioo 0 ρ, ∃! t : ℝ, t ∈ Ioo 0 r ∧ γ t ∈ sphere (γ 0) ε := by
  obtain ⟨r,hr,hrb,hga,hmono⟩ := analytic_half_branch_exists_radial_window hγ hd hb
  let ρ := ‖γ r - γ 0‖
  have hρ : 0 < ρ := by
    have hh := hmono (left_mem_Icc.mpr hr.le) (right_mem_Icc.mpr hr.le) hr
    simpa only [sub_self,norm_zero] using hh
  have hgc : ContinuousOn γ (Icc 0 (0+r)) := by simpa only [zero_add] using hga.continuousOn
  refine ⟨r,ρ,hr,hrb,hρ,hga,hmono,?_⟩
  intro ε hε
  let τ := TauCeti.Contour.firstExitTimeRight γ 0 r (γ 0) ε
  have hfar : ε ≤ ‖γ (0+r) - γ 0‖ := by simpa only [zero_add] using hε.2.le
  have hmem : τ ∈ Icc 0 r := by
    change 0 ≤ TauCeti.Contour.firstExitTimeRight γ 0 r (γ 0) ε ∧
      TauCeti.Contour.firstExitTimeRight γ 0 r (γ 0) ε ≤ r
    simpa only [zero_add] using TauCeti.Contour.firstExitTimeRight_mem_Icc hr.le hfar
  have hpos : 0 < τ := TauCeti.Contour.lt_firstExitTimeRight hr hgc rfl hε.1 hfar
  have hnorm : ‖γ τ - γ 0‖ = ε :=
    TauCeti.Contour.norm_at_firstExitTimeRight_eq hr hgc rfl hε.1 hfar
  have hlt : τ < r := by
    by_contra h
    have heq : τ = r := le_antisymm hmem.2 (le_of_not_gt h)
    rw [heq] at hnorm
    exact (ne_of_lt hε.2) hnorm.symm
  refine ⟨τ,⟨⟨hpos,hlt⟩,?_⟩,?_⟩
  · simpa only [mem_sphere,dist_eq_norm] using hnorm
  · intro t ht
    have htNorm : ‖γ t - γ 0‖ = ε := by simpa only [mem_sphere,dist_eq_norm] using ht.2
    exact hmono.injOn ⟨ht.1.1.le,ht.1.2.le⟩ hmem (htNorm.trans hnorm.symm)

/-- Retain both unique PARAMETER and unique PHYSICAL carrier point at each
small radius, with the same actual curve, window and radial monotonicity. -/
theorem analytic_half_branch_unique_small_circle_intersection
    {γ : ℝ → ℂ} (hγ : AnalyticAt ℝ γ 0) (hd : deriv γ 0 ≠ 0)
    {b : ℝ} (hb : 0 < b) :
    ∃ r ρ : ℝ, 0 < r ∧ r ≤ b ∧ 0 < ρ ∧
      AnalyticOnNhd ℝ γ (Icc 0 r) ∧
      StrictMonoOn (fun t => ‖γ t - γ 0‖) (Icc 0 r) ∧
      ∀ ε ∈ Ioo 0 ρ,
        (∃! t : ℝ, t ∈ Ioo 0 r ∧ γ t ∈ sphere (γ 0) ε) ∧
        ∃! w : ℂ, w ∈ γ '' Ioo 0 r ∧ w ∈ sphere (γ 0) ε := by
  obtain ⟨r,ρ,hr,hrb,hρ,hga,hmono,hunique⟩ :=
    analytic_half_branch_unique_small_circle_parameter hγ hd hb
  refine ⟨r,ρ,hr,hrb,hρ,hga,hmono,?_⟩
  intro ε hε
  have hu := hunique ε hε
  refine ⟨hu,?_⟩
  obtain ⟨t,ht,huniq⟩ := hu
  refine ⟨γ t,⟨⟨t,ht.1,rfl⟩,ht.2⟩,?_⟩
  rintro w ⟨⟨s,hs,rfl⟩,hw⟩
  exact congrArg γ (huniq s ⟨hs,hw⟩)

end MCWDClassification
