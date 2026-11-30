module
public import MCWDClassification.ThreeSegmentTwoCellFrontiers
public import MCWDClassification.ComplexTwoSegmentCornerAxis
@[expose] public section
noncomputable section
open Set Function Metric Filter
open scoped Topology
namespace MCWDClassification
/-- Actual full frontier axis charts at a genuine proper-cut endpoint of
TWO distinct cells. Both local occupied gaps and the correct original
physical two-segment frontiers are derived, with the exterior region
providing the third sector. No cell-axis/Jordan premise is supplied. -/
theorem three_segment_two_cell_frontier_axis_charts
    {Ω K : Set ℂ} (hΩ : IsOpen Ω) (hK : IsClosed K) (hKΩ : K ⊆ closure Ω)
    (p a b c : ℂ) (hpa : p ≠ a) (hpb : p ≠ b) (hpc : p ≠ c)
    (hab : segment ℝ p a ∩ segment ℝ p b = {p})
    (hac : segment ℝ p a ∩ segment ℝ p c = {p})
    (hbc : segment ℝ p b ∩ segment ℝ p c = {p})
    (hsa : segment ℝ p a ⊆ frontier Ω) (hsb : segment ℝ p b ⊆ frontier Ω)
    (hsc : segment ℝ p c ⊆ K)
    (hFg : ∀ᶠ z in 𝓝 p,z ∈ frontier Ω ↔ z ∈ segment ℝ p a ∪ segment ℝ p b)
    (hKg : ∀ᶠ z in 𝓝 p,z ∈ K ↔ z ∈ segment ℝ p c)
    (l u : ℂ) (hne : connectedComponentIn (Ω \ K) l ≠ connectedComponentIn (Ω \ K) u)
    (hpL : p ∈ frontier (connectedComponentIn (Ω \ K) l))
    (hpR : p ∈ frontier (connectedComponentIn (Ω \ K) u))
    (hex : p ∉ interior (closure Ω)) :
    (∃ e : OpenPartialHomeomorph ℂ ℂ,p ∈ e.source ∧ e p = 0 ∧
      ∀ w ∈ e.source,w ∈ frontier (connectedComponentIn (Ω \ K) l) ↔ (e w).re = 0) ∧
    (∃ e : OpenPartialHomeomorph ℂ ℂ,p ∈ e.source ∧ e p = 0 ∧
      ∀ w ∈ e.source,w ∈ frontier (connectedComponentIn (Ω \ K) u) ↔ (e w).re = 0) := by
  obtain ⟨⟨aL,bL,hpLa,hpLb,hmeetL,hgL⟩,⟨aR,bR,hpRa,hpRb,hmeetR,hgR⟩⟩ :=
    three_segment_two_cell_frontier_germs hΩ hK hKΩ p a b c hpa hpb hpc hab hac hbc
      hsa hsb hsc hFg hKg l u hne hpL hpR hex
  exact ⟨complex_two_segment_corner_axis_coordinate p aL bL hpLa hpLb hmeetL hgL,
    complex_two_segment_corner_axis_coordinate p aR bR hpRa hpRb hmeetR hgR⟩
end MCWDClassification
