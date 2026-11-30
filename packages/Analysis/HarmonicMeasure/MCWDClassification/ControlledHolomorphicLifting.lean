module
public import MCWDClassification.HolomorphicLocalCurveLift

@[expose] public section
open Set Function Filter Metric
open scoped Topology
noncomputable section
namespace MCWDClassification

/-- A neighbourhood form of local curve lifting. All curves staying in
the chosen target neighbourhood lift from any compatible starting point
in the chosen source neighbourhood, and the lift stays in that source
neighbourhood. This permits compactness-based continuation of lifts. -/
theorem exists_holomorphic_lifting_neighborhood_within
    (f : ℂ → ℂ) (z₀ : ℂ) (hf : AnalyticAt ℂ f z₀)
    (hnc : ¬ ∃ c : ℂ, f =ᶠ[𝓝 z₀] (fun _ => c))
    (S : Set ℂ) (hS : IsOpen S) (hzS : z₀ ∈ S) :
    ∃ U V : Set ℂ, U ⊆ S ∧ IsOpen U ∧ z₀ ∈ U ∧ IsOpen V ∧ f z₀ ∈ V ∧
      ∀ (γ : C(ℝ, ℂ)) (t₀ : ℝ) (a : ℂ), a ∈ U →
        (∀ t, γ t ∈ V) → γ t₀ = f a →
        ∃ δ : C(ℝ, ℂ), δ t₀ = a ∧ (∀ t, δ t ∈ U) ∧ ∀ t, f (δ t) = γ t := by
  obtain ⟨n, e₀, hn, hz₀, he₀, hpower₀⟩ := exists_local_power_coordinate f z₀ hf hnc
  let e := e₀.restr S
  have hes : e.source = e₀.source ∩ S := e₀.restr_source' S hS
  have hz : z₀ ∈ e.source := hes ▸ ⟨hz₀, hzS⟩
  have he0 : e z₀ = 0 := he₀
  have hpower : ∀ w ∈ e.source, f w = f z₀ + (e w) ^ n := by
    intro w hw
    exact hpower₀ w ((hes ▸ hw).1)

  have hzero : (0 : ℂ) ∈ e.target := he0 ▸ e.map_source hz
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (e.open_target.mem_nhds hzero)
  let U : Set ℂ := e.source ∩ e ⁻¹' ball 0 ε
  let V : Set ℂ := ball (f z₀) (ε ^ n)
  refine ⟨U, V, (fun w hw => (hes ▸ hw.1).2), e.isOpen_inter_preimage isOpen_ball, ?_, isOpen_ball,
    mem_ball_self (pow_pos hε n), ?_⟩
  · refine ⟨hz, ?_⟩
    change e z₀ ∈ ball (0 : ℂ) ε
    rw [he0]
    exact mem_ball_self hε
  · intro γ t₀ a ha hγ hγ0
    let g : C(ℝ, ℂ) := ⟨fun t => γ t - f z₀, by fun_prop⟩
    have heqa : (e a) ^ n = g t₀ := by
      change (e a) ^ n = γ t₀ - f z₀
      rw [hγ0, hpower a ha.1]
      ring
    obtain ⟨r, hr, hr0⟩ := exists_continuous_root_real_curve_at g n (Nat.ne_of_gt hn) t₀ (e a) heqa
    have hrball (t : ℝ) : r t ∈ ball (0 : ℂ) ε := by
      rw [mem_ball_zero_iff]
      have hsmall : ‖g t‖ < ε ^ n := by
        simpa only [g, ContinuousMap.coe_mk, V, mem_ball, dist_eq_norm] using hγ t
      by_contra h
      have hle : ε ^ n ≤ ‖r t‖ ^ n := pow_le_pow_left₀ hε.le (le_of_not_gt h) n
      rw [← norm_pow, hr t] at hle
      exact (not_lt_of_ge hle) hsmall
    have htarget (t : ℝ) : r t ∈ e.target := hball (hrball t)
    let δ : C(ℝ, ℂ) := ⟨e.symm ∘ r,
      continuousOn_univ.mp (e.symm.continuousOn.comp r.continuous.continuousOn
        (fun t _ => htarget t))⟩
    refine ⟨δ, ?_, ?_, ?_⟩
    · change e.symm (r t₀) = a
      rw [hr0]
      exact e.left_inv ha.1
    · intro t
      refine ⟨e.symm.map_source (htarget t), ?_⟩
      change e (e.symm (r t)) ∈ ball 0 ε
      rw [e.right_inv (htarget t)]
      exact hrball t
    · intro t
      change f (e.symm (r t)) = γ t
      rw [hpower _ (e.symm.map_source (htarget t)), e.right_inv (htarget t), hr t]
      change f z₀ + (γ t - f z₀) = γ t
      ring

end MCWDClassification
