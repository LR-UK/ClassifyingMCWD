module
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Topology.Instances.Complex
public import Mathlib.Topology.MetricSpace.ProperSpace.Real
public import Mathlib.Tactic

@[expose] public section
open Set Filter Topology Metric MeasureTheory Complex Function
noncomputable section
namespace MCWDClassification

/-- Joint continuity on an open parameter set times an ACTUAL compact
planar carrier gives continuity of its parameter integral. The dominating
constant is constructed on a smaller compact product neighborhood. -/
theorem continuousOn_compact_parameter_integral
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K U : Set ℂ} (hK : IsCompact K) (hU : IsOpen U) (F : ℂ → ℂ → E)
    (hF : ContinuousOn (fun p : ℂ × ℂ => F p.1 p.2) (U ×ˢ K)) :
    ContinuousOn (fun z => ∫ w in K, F z w) U := by
  have hslice (z : ℂ) (hz : z ∈ U) : ContinuousOn (F z) K :=
    hF.comp (continuous_const.prodMk continuous_id).continuousOn (fun w hw => ⟨hz,hw⟩)
  intro z hz
  obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp hU z hz
  let r : ℝ := ε/2
  have hr : 0 < r := half_pos hε
  have hCB : closedBall z r ⊆ U :=
    (closedBall_subset_ball (by dsimp [r]; linarith)).trans hball
  obtain ⟨C,hC⟩ := ((isCompact_closedBall z r).prod hK).exists_bound_of_continuousOn
    (hF.mono (prod_mono hCB Subset.rfl))
  have hm : ∀ᶠ x in 𝓝 z, AEStronglyMeasurable (F x) (volume.restrict K) := by
    filter_upwards [hU.mem_nhds hz] with x hx
    exact (hslice x hx).aestronglyMeasurable hK.measurableSet
  have hb : ∀ᶠ x in 𝓝 z, ∀ᵐ w ∂volume.restrict K, ‖F x w‖ ≤ C := by
    filter_upwards [ball_mem_nhds z hr] with x hx
    filter_upwards [self_mem_ae_restrict hK.measurableSet] with w hw
    exact hC (x,w) ⟨ball_subset_closedBall hx,hw⟩
  have hc : ∀ᵐ w ∂volume.restrict K, Tendsto (fun x => F x w) (𝓝 z) (𝓝 (F z w)) := by
    filter_upwards [self_mem_ae_restrict hK.measurableSet] with w hw
    have hh : ContinuousOn (fun x => F x w) U :=
      hF.comp (continuous_id.prodMk continuous_const).continuousOn (fun x hx => ⟨hx,hw⟩)
    exact hh.continuousAt (hU.mem_nhds hz)
  exact (tendsto_integral_filter_of_dominated_convergence (fun _ => C) hm hb
    (integrableOn_const hK.measure_lt_top.ne) hc).mono_left nhdsWithin_le_nhds

/-- Ordinary complex differentiation under the ACTUAL compact-carrier
integral. Jointly continuous integrand and derivative kernels give the
needed local domination by compactness, not an extra integral-holomorphy
assumption. -/
theorem differentiableOn_compact_parameter_integral
    {K U : Set ℂ} (hK : IsCompact K) (hU : IsOpen U) (F F' : ℂ → ℂ → ℂ)
    (hF : ContinuousOn (fun p : ℂ × ℂ => F p.1 p.2) (U ×ˢ K))
    (hF' : ContinuousOn (fun p : ℂ × ℂ => F' p.1 p.2) (U ×ˢ K))
    (hd : ∀ z ∈ U, ∀ w ∈ K, HasDerivAt (fun x => F x w) (F' z w) z) :
    DifferentiableOn ℂ (fun z => ∫ w in K, F z w) U := by
  have hslice (z : ℂ) (hz : z ∈ U) : ContinuousOn (F z) K :=
    hF.comp (continuous_const.prodMk continuous_id).continuousOn (fun w hw => ⟨hz,hw⟩)
  have hslice' (z : ℂ) (hz : z ∈ U) : ContinuousOn (F' z) K :=
    hF'.comp (continuous_const.prodMk continuous_id).continuousOn (fun w hw => ⟨hz,hw⟩)
  intro z hz
  obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp hU z hz
  let r : ℝ := ε/2
  have hr : 0 < r := half_pos hε
  have hCB : closedBall z r ⊆ U :=
    (closedBall_subset_ball (by dsimp [r]; linarith)).trans hball
  obtain ⟨C,hC⟩ := ((isCompact_closedBall z r).prod hK).exists_bound_of_continuousOn
    (hF'.mono (prod_mono hCB Subset.rfl))
  have hm : ∀ᶠ x in 𝓝 z, AEStronglyMeasurable (F x) (volume.restrict K) := by
    filter_upwards [hU.mem_nhds hz] with x hx
    exact (hslice x hx).aestronglyMeasurable hK.measurableSet
  have hb : ∀ᵐ w ∂volume.restrict K, ∀ x ∈ ball z r, ‖F' x w‖ ≤ C := by
    filter_upwards [self_mem_ae_restrict hK.measurableSet] with w hw x hx
    exact hC (x,w) ⟨ball_subset_closedBall hx,hw⟩
  have hd' : ∀ᵐ w ∂volume.restrict K, ∀ x ∈ ball z r,
      HasDerivAt (fun y => F y w) (F' x w) x := by
    filter_upwards [self_mem_ae_restrict hK.measurableSet] with w hw x hx
    exact hd x (hCB (ball_subset_closedBall hx)) w hw
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (ball_mem_nhds z hr) hm ((hslice z hz).integrableOn_compact hK)
    ((hslice' z hz).aestronglyMeasurable hK.measurableSet) hb
    (integrableOn_const hK.measure_lt_top.ne) hd').2.differentiableAt.differentiableWithinAt

end MCWDClassification
