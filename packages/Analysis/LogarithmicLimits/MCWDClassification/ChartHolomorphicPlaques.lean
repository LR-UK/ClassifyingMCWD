module
public import MCWDClassification.ChartConnectedComponents
public import MCWDClassification.HolomorphicPlaqueRefinement

@[expose] public section
open Set Function Filter Topology
noncomputable section
namespace MCWDClassification

/-- Read a local connected level component in chart coordinates. -/
theorem chart_image_level_component
    {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : OpenPartialHomeomorph X Y) (u : X → Z) (x : X) (hx : x ∈ e.source) :
    e '' connectedComponentIn ({w | u w = u x} ∩ e.source) x =
      connectedComponentIn ({z | u (e.symm z) = u x} ∩ e.target) (e x) := by
  rw [chart_image_connectedComponentIn e ({w | u w = u x} ∩ e.source)
    inter_subset_right x ⟨rfl, hx⟩]
  congr 1
  ext z
  constructor
  · rintro ⟨w, ⟨hw, hws⟩, rfl⟩
    exact ⟨by simpa only [Set.mem_ofPred_eq, e.left_inv hws] using hw, e.map_source hws⟩
  · rintro ⟨hz, hzt⟩
    exact ⟨e.symm z, ⟨hz, e.map_target hzt⟩, e.right_inv hzt⟩

/-- Local constancy along holomorphic plaques can be checked on the surface;
the resulting equality of plaques descends from a common connected chart. -/
theorem chart_holomorphic_plaques_eq
    {M : Type*} [TopologicalSpace M]
    (e : OpenPartialHomeomorph M ℂ) (p q : M → ℂ)
    (hc : IsConnected e.target)
    (hp : AnalyticOnNhd ℂ (p ∘ e.symm) e.target)
    (hq : AnalyticOnNhd ℂ (q ∘ e.symm) e.target)
    (a : M) (ha : a ∈ e.source)
    (hpn : ¬ ∃ c : ℂ, p =ᶠ[𝓝 a] (fun _ => c))
    (hqn : ¬ ∃ c : ℂ, q =ᶠ[𝓝 a] (fun _ => c))
    (hleaf : ∀ x ∈ e.source,
      ∀ y ∈ connectedComponentIn ({w | (p w).im = (p x).im} ∩ e.source) x,
        (q y).im = (q x).im) :
    ∀ x ∈ e.source,
      connectedComponentIn ({w | (p w).im = (p x).im} ∩ e.source) x =
      connectedComponentIn ({w | (q w).im = (q x).im} ∩ e.source) x := by
  have hplane := holomorphic_plaques_eq_of_leaf_constancy
    (p ∘ e.symm) (q ∘ e.symm) e.target e.open_target hc hp hq
    (e a) (e.map_source ha)
    (nonconstant_germ_comp_inverse_chart p e a ha hpn)
    (nonconstant_germ_comp_inverse_chart q e a ha hqn) (by
      intro z hz w hw
      have htransport := chart_image_level_component e (fun x => (p x).im)
        (e.symm z) (e.map_target hz)
      rw [e.right_inv hz] at htransport
      have hw' : w ∈ e '' connectedComponentIn
          ({x | (p x).im = (p (e.symm z)).im} ∩ e.source) (e.symm z) := by
        rw [htransport]
        exact hw
      obtain ⟨y, hy, rfl⟩ := hw'
      have hys := (connectedComponentIn_subset _ _ hy).2
      simpa only [comp_apply, e.left_inv hys] using
        hleaf (e.symm z) (e.map_target hz) y hy)
  intro x hx
  have himages : e '' connectedComponentIn
      ({w | (p w).im = (p x).im} ∩ e.source) x =
      e '' connectedComponentIn ({w | (q w).im = (q x).im} ∩ e.source) x := by
    rw [chart_image_level_component e (fun w => (p w).im) x hx,
      chart_image_level_component e (fun w => (q w).im) x hx]
    simpa only [comp_apply, e.left_inv hx] using hplane (e x) (e.map_source hx)
  apply Subset.antisymm
  · intro y hy
    have him : e y ∈ e '' connectedComponentIn
        ({w | (q w).im = (q x).im} ∩ e.source) x := by
      rw [← himages]
      exact ⟨y, hy, rfl⟩
    obtain ⟨z, hz, heq⟩ := him
    have hzy := e.injOn (connectedComponentIn_subset _ _ hz).2
      (connectedComponentIn_subset _ _ hy).2 heq
    simpa only [hzy] using hz
  · intro y hy
    have him : e y ∈ e '' connectedComponentIn
        ({w | (p w).im = (p x).im} ∩ e.source) x := by
      rw [himages]
      exact ⟨y, hy, rfl⟩
    obtain ⟨z, hz, heq⟩ := him
    have hzy := e.injOn (connectedComponentIn_subset _ _ hz).2
      (connectedComponentIn_subset _ _ hy).2 heq
    simpa only [hzy] using hz

end MCWDClassification
