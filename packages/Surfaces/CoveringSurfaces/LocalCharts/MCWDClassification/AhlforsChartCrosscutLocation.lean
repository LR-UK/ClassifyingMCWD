module
public import MCWDClassification.AhlforsChartCrosscutCap
public import ComplexApproximation.Topology.ArakelianHomeomorphism

@[expose] public section
noncomputable section
open Set Metric MeasureTheory
open scoped ENNReal NNReal
namespace MCWDClassification

/-- Exact filling transport is the existing global plane-homeomorphism
invariance theorem, applied to the actual inverse-chart closing chord. -/
theorem image_chartCrosscut_fill (e : ℂ ≃ₜ ℂ) {p q : ℂ} (γ : Path p q) :
    e '' ComplexApproximation.fill (chartCrosscutBoundary e γ) =
      ComplexApproximation.fill (straightCrosscutBoundary (γ.map e.continuous)) := by
  rw [← ComplexApproximation.fill_image_homeomorph,image_chartCrosscutBoundary]

/-- Every point of the actual filled source cap off its boundary maps to
the correct strict half-plane. No cap-location or separator conclusion is assumed. -/
theorem chartCrosscut_cap_subset_chart_upper {e : ℂ ≃ₜ ℂ} {p q : ℂ} {γ : Path p q}
    (hp : (e p).im = 0) (hq : (e q).im = 0)
    (hupper : ∀ t : unitInterval, t ≠ 0 → t ≠ 1 → 0 < (e (γ t)).im) :
    ComplexApproximation.fill (chartCrosscutBoundary e γ) \ chartCrosscutBoundary e γ ⊆
      {z : ℂ | 0 < (e z).im} := by
  intro z hz
  have hf : e z ∈ ComplexApproximation.fill (e '' chartCrosscutBoundary e γ) :=
    (ComplexApproximation.mem_fill_image_homeomorph_iff e _ z).mpr hz.1
  have hn : e z ∉ e '' chartCrosscutBoundary e γ := by
    rintro ⟨w,hw,he⟩
    exact hz.2 (e.injective he ▸ hw)
  rw [image_chartCrosscutBoundary] at hf hn
  exact straightCrosscut_cap_im_pos hp hq hupper ⟨hf,hn⟩

/-- The actual source cap is inside the occupied domain, from an ordinary
one-sided chart identity on a window containing its proved metric ball. -/
theorem chartCrosscut_cap_subset_domain {e : ℂ ≃ₜ ℂ} {p q : ℂ}
    {γ : Path p q} {K : ℝ≥0} {L : ℝ} {U V : Set ℂ}
    (hK : LipschitzWith K e.symm) (hL : 0 ≤ L)
    (hvar : eVariationOn (γ.map e.continuous) univ ≤ ENNReal.ofReal L)
    (hp : (e p).im = 0) (hq : (e q).im = 0)
    (hupper : ∀ t : unitInterval, t ≠ 0 → t ≠ 1 → 0 < (e (γ t)).im)
    (hwindow : closedBall p ((K:ℝ)*L) ⊆ V)
    (hside : ∀ z ∈ V, z ∈ U ↔ 0 < (e z).im) :
    ComplexApproximation.fill (chartCrosscutBoundary e γ) \ chartCrosscutBoundary e γ ⊆ U := by
  intro z hz
  have hzV : z ∈ V := hwindow (chartCrosscut_fill_subset_closedBall hK hL hvar hz.1)
  exact (hside z hzV).mpr (chartCrosscut_cap_subset_chart_upper hp hq hupper hz)

/-- A standard positive chart-window radius and a strict small-length
margin discharge the window containment, rather than assuming the cap is in U. -/
theorem chartCrosscut_cap_subset_domain_of_radius {e : ℂ ≃ₜ ℂ} {p q : ℂ}
    {γ : Path p q} {K : ℝ≥0} {L R : ℝ} {U V : Set ℂ}
    (hK : LipschitzWith K e.symm) (hL : 0 ≤ L)
    (hvar : eVariationOn (γ.map e.continuous) univ ≤ ENNReal.ofReal L)
    (hp : (e p).im = 0) (hq : (e q).im = 0)
    (hupper : ∀ t : unitInterval, t ≠ 0 → t ≠ 1 → 0 < (e (γ t)).im)
    (hsmall : (K:ℝ)*L < R) (hwindow : ball p R ⊆ V)
    (hside : ∀ z ∈ V, z ∈ U ↔ 0 < (e z).im) :
    ComplexApproximation.fill (chartCrosscutBoundary e γ) \ chartCrosscutBoundary e γ ⊆ U := by
  apply chartCrosscut_cap_subset_domain hK hL hvar hp hq hupper _ hside
  intro z hz
  exact hwindow ((mem_ball).mpr ((mem_closedBall.mp hz).trans_lt hsmall))

/-- Combined concrete local output: a genuine Jordan cap in the actual
domain, with the previously proved source spherical-area bound. -/
theorem chartCrosscut_local_domain_cap {e : ℂ ≃ₜ ℂ} {p q : ℂ}
    {γ : Path p q} {K : ℝ≥0} {L d R : ℝ} {U V : Set ℂ}
    (hK : LipschitzWith K e.symm) (hL : 0 ≤ L) (hLd : L ≤ d)
    (hvar : eVariationOn (γ.map e.continuous) univ ≤ ENNReal.ofReal L)
    (hp : (e p).im = 0) (hq : (e q).im = 0) (hγ : Function.Injective γ)
    (hupper : ∀ t : unitInterval, t ≠ 0 → t ≠ 1 → 0 < (e (γ t)).im)
    (hsmall : (K:ℝ)*L < R) (hwindow : ball p R ⊆ V)
    (hside : ∀ z ∈ V, z ∈ U ↔ 0 < (e z).im) :
    TauCeti.IsJordanCurve (chartCrosscutBoundary e γ) ∧
    ComplexApproximation.fill (chartCrosscutBoundary e γ) \ chartCrosscutBoundary e γ ⊆ U ∧
    (∫⁻ z in ComplexApproximation.fill (chartCrosscutBoundary e γ),
      ENNReal.ofReal (4/(1+‖z‖^2)^2)) ≤
      4 * (ENNReal.ofReal ((K:ℝ)^2*d*L) * NNReal.pi) := by
  exact ⟨chartCrosscutBoundary_isJordanCurve hp hq hγ hupper,
    chartCrosscut_cap_subset_domain_of_radius hK hL hvar hp hq hupper hsmall hwindow hside,
    chartCrosscut_spherical_fill_area_linear hK hL hLd hvar⟩

end MCWDClassification
