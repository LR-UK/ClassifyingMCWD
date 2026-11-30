module
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.MetricSpace.Basic
@[expose] public section
noncomputable section
open Set Filter Metric
open scoped Topology
namespace MCWDClassification

/-- A target disc's FULL actual preimage omits a genuine source ball
around any ordinary continuity point whose image lies outside the closed
target disc. This derives, rather than supplies, the geometric ball needed
for Tsuji's preimage-component universal-cover boundary argument. -/
theorem target_ball_preimage_omits_source_ball
    (f : ℂ → ℂ) {a b : ℂ} {R : ℝ} (hf : ContinuousAt f a)
    (ha : f a ∉ closedBall b R) :
    ∃ δ : ℝ,0 < δ ∧ ∀ z ∈ f ⁻¹' ball b R,δ ≤ ‖z-a‖ := by
  have hN : f ⁻¹' (closedBall b R)ᶜ ∈ 𝓝 a :=
    hf.preimage_mem_nhds (isClosed_closedBall.isOpen_compl.mem_nhds ha)
  obtain ⟨δ,hδ,hsub⟩ := Metric.mem_nhds_iff.mp hN
  refine ⟨δ,hδ,?_⟩
  intro z hz
  apply le_of_not_gt
  intro hh
  have hzN := hsub (show z ∈ ball a δ by simpa only [mem_ball,dist_eq_norm] using hh)
  exact hzN (ball_subset_closedBall hz)

end MCWDClassification
