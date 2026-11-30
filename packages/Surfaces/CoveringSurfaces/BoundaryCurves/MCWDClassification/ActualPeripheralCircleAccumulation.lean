module
public import MCWDClassification.ActualBankCirclePairCoordinates
public import MCWDClassification.UnobstructedPeripheralFrontierCharts
@[expose] public section
noncomputable section
open Set Function Metric Filter
open scoped Topology
namespace MCWDClassification
/-- At a genuine transverse ORIGINAL peripheral-axis/circle crossing,
the untouched peripheral boundary accumulates on the actual inner frontier.
The points are constructed in the actual bank/radius coordinate. The radial
coordinate is positive, so they are outside the removed disk; a closed
remaining obstacle is excluded by its actual complement neighborhood. -/
theorem actual_peripheral_circle_frontier_accumulation
    (e : OpenPartialHomeomorph ℂ ℂ) (hei : AnalyticOnNhd ℂ e.symm e.target)
    {d t ρ : ℝ} (hd : d ≠ 0) (c : ℂ) (hρ : 0 < ρ)
    (ht : inverseAxisOffsetCoord d 0 t ∈ e.target)
    (hs : inverseAxisBank e d 0 t ∈ sphere c ρ)
    (hder : deriv (fun u => ‖inverseAxisBank e d 0 u-c‖^2) t ≠ 0)
    {Ω W Q : Set ℂ} (hQ : IsClosed Q) (hpQ : inverseAxisBank e d 0 t ∉ Q)
    (hfront : ∀ᶠ z in 𝓝 (inverseAxisBank e d 0 t),z ∈ frontier W ↔ (e z).re = 0)
    (hper : ∀ᶠ z in 𝓝 (inverseAxisBank e d 0 t),(e z).re = 0 → z ∈ frontier Ω) :
    inverseAxisBank e d 0 t ∈
      closure ((frontier ((W \ closedBall c ρ) \ Q) ∩ frontier Ω) \ {inverseAxisBank e d 0 t}) := by
  let p := inverseAxisBank e d 0 t
  obtain ⟨q,hpq,_hqe,hq0,hcoord⟩ := exists_actual_bank_circle_pair_coordinate e hei hd c ht hs hder
  apply _root_.mem_closure_iff.mpr
  intro O hO hpO
  have hn : {z | z ∈ q.source ∧ z ∈ O ∧ z ∉ Q ∧
      (z ∈ frontier W ↔ (e z).re = 0) ∧ ((e z).re = 0 → z ∈ frontier Ω)} ∈ 𝓝 p := by
    filter_upwards [q.open_source.mem_nhds hpq,hO.mem_nhds hpO,hQ.isOpen_compl.mem_nhds hpQ,hfront,hper]
      with z hzq hzO hzQ hzW hzper
    exact ⟨hzq,hzO,hzQ,hzW,hzper⟩
  obtain ⟨N,hNsub,hN,hpN⟩ := _root_.mem_nhds_iff.mp hn
  have hNq : N ⊆ q.source := fun _ hz => (hNsub hz).1
  have himO : IsOpen (q '' N) := q.isOpen_image_of_subset_source hN hNq
  have hzero : (0 : ℂ) ∈ q '' N := ⟨p,hpN,hq0⟩
  obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp himO 0 hzero
  let w : ℂ := ((ε/2 : ℝ) : ℂ)*Complex.I
  have hwball : w ∈ ball (0 : ℂ) ε := by
    rw [mem_ball,dist_zero_right]
    simp only [w,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (half_pos hε),Complex.norm_I,mul_one]
    exact half_lt_self hε
  obtain ⟨z,hzN,hqz⟩ := hball hwball
  have hzq := (hNsub hzN).1
  have hzO := (hNsub hzN).2.1
  have hzQ := (hNsub hzN).2.2.1
  have hzW := (hNsub hzN).2.2.2.1
  have hzper := (hNsub hzN).2.2.2.2
  have hre : (e z).re = 0 := by
    have hh := (hcoord z hzq).1
    rw [hqz] at hh
    simpa only [w,Complex.mul_re,Complex.ofReal_re,Complex.I_re,Complex.ofReal_im,
      Complex.I_im,mul_zero,zero_mul,sub_zero] using hh.symm
  have him : ‖z-c‖^2-ρ^2 = ε/2 := by
    have hh := (hcoord z hzq).2
    rw [hqz] at hh
    simpa only [w,Complex.mul_im,Complex.ofReal_re,Complex.I_im,Complex.ofReal_im,
      Complex.I_re,mul_one,mul_zero,add_zero] using hh.symm
  have hzdisc : z ∉ closedBall c ρ := by
    intro hz
    have hnorm : ‖z-c‖ ≤ ρ := by simpa only [mem_closedBall,dist_eq_norm] using hz
    nlinarith [norm_nonneg (z-c)]
  have hzfirst : z ∈ frontier (W \ closedBall c ρ) :=
    (frontier_sdiff_closed_eventually_eq_frontier isClosed_closedBall z hzdisc).self_of_nhds.mpr (hzW.mpr hre)
  have hzA : z ∈ frontier ((W \ closedBall c ρ) \ Q) :=
    (frontier_sdiff_closed_eventually_eq_frontier hQ z hzQ).self_of_nhds.mpr hzfirst
  refine ⟨z,hzO,⟨hzA,hzper hre⟩,?_⟩
  intro heq
  have hzp : z = p := heq
  have hw0 : w = 0 := hqz.symm.trans (hzp ▸ hq0)
  have hh := congrArg Complex.im hw0
  simp only [w,Complex.mul_im,Complex.ofReal_re,Complex.I_im,Complex.ofReal_im,
    Complex.I_re,mul_one,mul_zero,add_zero,Complex.zero_im] at hh
  linarith
end MCWDClassification
