module
public import MCWDClassification.HolomorphicLocalPower
public import MCWDClassification.PointedRealCurveRoots

@[expose] public section
open Set Function Filter
open scoped Topology
noncomputable section
namespace MCWDClassification

/-- A continuous curve has a local lift through any prescribed point of
a nonconstant holomorphic germ, including a critical point. The lift is
continuous on an open parameter neighbourhood and starts at that point. -/
theorem exists_holomorphic_local_curve_lift
    (f : ℂ → ℂ) (z₀ : ℂ) (hf : AnalyticAt ℂ f z₀)
    (hnc : ¬ ∃ c : ℂ, f =ᶠ[𝓝 z₀] (fun _ => c))
    (γ : C(ℝ, ℂ)) (t₀ : ℝ) (hγ : γ t₀ = f z₀) :
    ∃ (V : Set ℝ) (δ : ℝ → ℂ), IsOpen V ∧ t₀ ∈ V ∧
      ContinuousOn δ V ∧ δ t₀ = z₀ ∧ ∀ t ∈ V, f (δ t) = γ t := by
  obtain ⟨n, e, hn, hz, he0, hpower⟩ := exists_local_power_coordinate f z₀ hf hnc
  let g : C(ℝ, ℂ) := ⟨fun t => γ t - f z₀, by fun_prop⟩
  obtain ⟨r, hr, hr0⟩ := exists_continuous_root_real_curve_at g n
    (Nat.ne_of_gt hn) t₀ 0 (by simp [g, hγ, Nat.ne_of_gt hn])
  have hzero : (0 : ℂ) ∈ e.target := he0 ▸ e.map_source hz
  let V : Set ℝ := r ⁻¹' e.target
  let δ : ℝ → ℂ := e.symm ∘ r
  refine ⟨V, δ, e.open_target.preimage r.continuous, ?_, ?_, ?_, ?_⟩
  · change r t₀ ∈ e.target
    rw [hr0]
    exact hzero
  · exact e.symm.continuousOn.comp r.continuous.continuousOn (fun t ht => ht)
  · change e.symm (r t₀) = z₀
    rw [hr0, ← he0]
    exact e.left_inv hz
  · intro t ht
    change r t ∈ e.target at ht
    change f (e.symm (r t)) = γ t
    rw [hpower _ (e.symm.map_source ht), e.right_inv ht, hr t]
    change f z₀ + (γ t - f z₀) = γ t
    ring

end MCWDClassification
