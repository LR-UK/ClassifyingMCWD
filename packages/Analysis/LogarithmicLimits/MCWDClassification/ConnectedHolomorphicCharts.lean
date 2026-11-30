module
public import MCWDClassification.SurfaceLevelLocalConnectedness

@[expose] public section
open Set Function Metric AreaDeficit.Surfaces
open scoped Manifold
noncomputable section
namespace MCWDClassification
variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
  [IsManifold 𝓘(ℂ) 1 M]

/-- Shrink a surface chart inside a prescribed neighbourhood so its target
is a disc. Both directions retain their holomorphic coordinate structure. -/
theorem exists_connected_holomorphic_chart (a : M) (V : Set M)
    (hV : IsOpen V) (haV : a ∈ V) :
    ∃ e : OpenPartialHomeomorph M ℂ, a ∈ e.source ∧ e.source ⊆ V ∧
      IsConnected e.target ∧ MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) e e.source := by
  let E := (chartAt ℂ a).restrOpen V hV
  have haE : a ∈ E.source := ⟨mem_chart_source ℂ a, haV⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp E.open_target (E a) (E.map_source haE)
  let e := (E.symm.restrOpen (ball (E a) r) isOpen_ball).symm
  have hsource : e.source = E.source ∩ E ⁻¹' ball (E a) r := rfl
  have htarget : e.target = ball (E a) r := by
    change E.target ∩ ball (E a) r = ball (E a) r
    exact inter_eq_right.mpr hball
  have hes : e.source ⊆ E.source := by rw [hsource]; exact inter_subset_left
  refine ⟨e, ?_, fun x hx => (hes hx).2, ?_, ?_⟩
  · rw [hsource]
    exact ⟨haE, mem_ball_self hr⟩
  · rw [htarget]
    exact ⟨⟨E a, mem_ball_self hr⟩, (convex_ball (E a) r).isPreconnected⟩
  · exact (mdifferentiable_chart (I := 𝓘(ℂ)) a).1.mono
      (fun x hx => (hes hx).1)

/-- A holomorphic surface function is analytic in a holomorphic chart
contained in its domain. -/
theorem analyticOnNhd_comp_inverse_holomorphic_chart
    (e : OpenPartialHomeomorph M ℂ)
    (he : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) e e.source)
    (q : M → ℂ) (V : Set M) (hV : IsOpen V)
    (hq : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) q V) (hs : e.source ⊆ V) :
    AnalyticOnNhd ℂ (q ∘ e.symm) e.target := by
  have hi := AreaDeficit.Surfaces.mdifferentiableOn_symm he
  have hd : DifferentiableOn ℂ (q ∘ e.symm) e.target := by
    intro z hz
    have hy : e.symm z ∈ V := hs (e.map_target hz)
    have hq' := (hq _ hy).mdifferentiableAt (hV.mem_nhds hy)
    have hi' := (hi z hz).mdifferentiableAt (e.open_target.mem_nhds hz)
    exact (hq'.comp z hi').differentiableAt.differentiableWithinAt
  exact hd.analyticOnNhd e.open_target
end MCWDClassification
