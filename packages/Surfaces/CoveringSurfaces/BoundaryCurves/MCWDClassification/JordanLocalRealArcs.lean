module
public import MCWDClassification.LocallyInjectiveJordanSubcurve
public import MCWDClassification.CoordinateArcLocalSlice

@[expose] public section
open Set Function Filter
open scoped Topology
noncomputable section
namespace MCWDClassification

/-- A Jordan curve has a continuous real parametrisation through any of
its points which is injective on a two-sided interval around zero. -/
theorem jordan_curve_real_arc_through_point
    {X : Type*} [TopologicalSpace X] {J : Set X}
    (hJ : TauCeti.IsJordanCurve J) {p : X} (hp : p ∈ J) :
    ∃ α : ℝ → X, Continuous α ∧ α 0 = p ∧ range α ⊆ J ∧
      ∃ ε > 0, InjOn α (Icc (-ε) ε) := by
  obtain ⟨e⟩ := TauCeti.isJordanCurve_iff.mp hJ
  let c : Circle := e ⟨p, hp⟩
  let α : ℝ → X := fun t => TauCeti.jordanParam e (c * Circle.exp t)
  refine ⟨α, (TauCeti.continuous_jordanParam e).comp
    (continuous_const.mul Circle.exp.continuous), ?_, ?_, Real.pi / 2,
    half_pos Real.pi_pos, ?_⟩
  · simp [α, c]
  · rintro x ⟨t, rfl⟩
    simpa only [α, TauCeti.jordanParam_apply] using (e.symm (c * Circle.exp t)).property
  · intro s hs t ht h
    have he := TauCeti.jordanParam_injective e h
    have hexp : Circle.exp s = Circle.exp t := mul_left_cancel he
    exact Circle.exp_injOn_Icc (by linarith [Real.pi_pos]) hs ht hexp

/-- The local real arc can be chosen inside any prescribed open
neighbourhood of its base point. -/
theorem jordan_curve_real_arc_in_neighbourhood
    {X : Type*} [TopologicalSpace X] {J U : Set X}
    (hJ : TauCeti.IsJordanCurve J) {p : X} (hp : p ∈ J)
    (hU : IsOpen U) (hpU : p ∈ U) :
    ∃ α : ℝ → X, ∃ ε > 0, Continuous α ∧ α 0 = p ∧
      InjOn α (Icc (-ε) ε) ∧ MapsTo α (Icc (-ε) ε) (J ∩ U) := by
  obtain ⟨α, hc, h0, hr, δ, hδ, hi⟩ := jordan_curve_real_arc_through_point hJ hp
  have hn : α ⁻¹' U ∈ 𝓝 (0 : ℝ) :=
    (hU.preimage hc).mem_nhds (by simpa [h0] using hpU)
  obtain ⟨r, hrpos, hball⟩ := Metric.mem_nhds_iff.mp hn
  let ε := min δ (r / 2)
  have hε : 0 < ε := lt_min hδ (half_pos hrpos)
  refine ⟨α, ε, hε, hc, h0, hi.mono ?_, ?_⟩
  · intro t ht
    have heδ : ε ≤ δ := min_le_left _ _
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  · intro t ht
    refine ⟨hr (mem_range_self t), hball ?_⟩
    have her : ε ≤ r / 2 := min_le_right _ _
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩

end MCWDClassification


