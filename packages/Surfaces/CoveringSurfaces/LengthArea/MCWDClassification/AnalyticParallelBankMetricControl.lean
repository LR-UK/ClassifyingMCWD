module
public import MCWDClassification.AnalyticAxisParallelBanks
public import MCWDClassification.AnalyticSphericalEdgeVariation
@[expose] public section
noncomputable section
open Set Function Metric MeasureTheory
open scoped ENNReal
namespace MCWDClassification

/-- Actual parallel analytic banks converge uniformly to the ORIGINAL
edge both in position and in its factor-two spherical speed. This supplies
metric control, beyond the C0 graph approximation available upstream. -/
theorem inverse_axis_parallel_banks_uniform_spherical_control
    (e : OpenPartialHomeomorph ℂ ℂ) (hei : AnalyticOnNhd ℂ e.symm e.target)
    {d a b : ℝ} (hd : d ≠ 0)
    (htarget : ∀ t ∈ Icc a b,inverseAxisOffsetCoord d 0 t ∈ e.target)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ η : ℝ,0 < η ∧
      (∀ h : ℝ,|h| ≤ η → ∀ t ∈ Icc a b,inverseAxisOffsetCoord d h t ∈ e.target) ∧
      (∀ h : ℝ,|h| ≤ η → AnalyticOnNhd ℝ (inverseAxisBank e d h) (Icc a b) ∧
        InjOn (inverseAxisBank e d h) (Icc a b) ∧
        ∀ t ∈ Icc a b,deriv (inverseAxisBank e d h) t ≠ 0 ∧
          e (inverseAxisBank e d h t) = inverseAxisOffsetCoord d h t ∧
          dist (inverseAxisBank e d h t) (inverseAxisBank e d 0 t) < ε ∧
          |2*‖deriv (inverseAxisBank e d h) t‖/(1+‖inverseAxisBank e d h t‖^2) -
            2*‖deriv (inverseAxisBank e d 0) t‖/(1+‖inverseAxisBank e d 0 t‖^2)| < ε) ∧
      ∀ h k : ℝ,|h| ≤ η → |k| ≤ η → h ≠ k →
        Disjoint ((inverseAxisBank e d h) '' Icc a b) ((inverseAxisBank e d k) '' Icc a b) := by
  obtain ⟨η₀,hη₀,K,hK,hKt,hcoord⟩ := inverse_axis_compact_offset_tube e d a b htarget
  let speed : ℂ → ℝ := fun z => 2*‖deriv e.symm z*((d : ℂ)*Complex.I)‖/(1+‖e.symm z‖^2)
  have hspeed : ContinuousOn speed e.target :=
    (continuousOn_const.mul (hei.deriv.continuousOn.mul continuousOn_const).norm).div
      (continuousOn_const.add (hei.continuousOn.norm.pow 2)) (fun _ _ => by positivity)
  let G : ℂ → ℂ × ℝ := fun z => (e.symm z,speed z)
  have hG : ContinuousOn G K := (hei.continuousOn.prodMk hspeed).mono hKt
  obtain ⟨δ,hδ,hδG⟩ := Metric.uniformContinuousOn_iff.mp (hK.uniformContinuousOn_of_continuous hG) ε hε
  let η := min η₀ (δ/2)
  have hη : 0 < η := lt_min hη₀ (half_pos hδ)
  have ht (h : ℝ) (hh : |h| ≤ η) (t : ℝ) (ht : t ∈ Icc a b) :
      inverseAxisOffsetCoord d h t ∈ e.target :=
    hKt (hcoord h (hh.trans (min_le_left _ _)) t ht)
  obtain ⟨hgeom,hdis⟩ := inverse_axis_offset_bank_geometry e hd ht
  refine ⟨η,hη,ht,?_,hdis⟩
  intro h hh
  refine ⟨fun t htt => (inverse_axis_offset_bank_regular e hei hd (ht h hh t htt)).1,
    (hgeom h hh).2.1,?_⟩
  intro t htt
  have hzero : |(0 : ℝ)| ≤ η₀ := by simpa using hη₀.le
  have hclose := hδG (inverseAxisOffsetCoord d h t)
    (hcoord h (hh.trans (min_le_left _ _)) t htt)
    (inverseAxisOffsetCoord d 0 t) (hcoord 0 hzero t htt)
    (show dist (inverseAxisOffsetCoord d h t) (inverseAxisOffsetCoord d 0 t) < δ by
      rw [inverseAxisOffsetCoord_dist_zero]
      exact (hh.trans (min_le_right _ _)).trans_lt (half_lt_self hδ))
  have hhpair : dist (inverseAxisBank e d h t) (inverseAxisBank e d 0 t) < ε ∧
      |speed (inverseAxisOffsetCoord d h t)-speed (inverseAxisOffsetCoord d 0 t)| < ε := by
    simpa only [G,Prod.dist_eq,max_lt_iff,Real.dist_eq,inverseAxisBank] using hclose
  have hdh := inverse_axis_offset_bank_regular e hei hd (ht h hh t htt)
  have hd0 := inverse_axis_offset_bank_regular e hei hd (htarget t htt)
  refine ⟨hdh.2.2,(hgeom h hh).2.2 t htt |>.2,hhpair.1,?_⟩
  simpa only [hdh.2.1,hd0.2.1,inverseAxisBank,speed] using hhpair.2
end MCWDClassification
