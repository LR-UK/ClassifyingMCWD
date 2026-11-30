module
public import MCWDClassification.SurfaceRegularLevelMap
public import MCWDClassification.SystemOpenMaps
public import MCWDClassification.HolomorphicLocalPower

@[expose] public section
open Set Function Filter
open scoped Topology Manifold
namespace MCWDClassification

/-- An open surface map cannot have a constant germ in local charts.
This supplies the nonconstant germ needed for lifting through critical points. -/
theorem surfaceMapInCharts_not_eventually_constant
    {M N : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    [TopologicalSpace N] [ChartedSpace ℂ N]
    (f : M → N) (hf : Continuous f) (ho : IsOpenMap f) (x : M) :
    ¬ ∃ b : ℂ, surfaceMapInCharts f x =ᶠ[𝓝 (chartAt ℂ x x)] (fun _ => b) := by
  let c := chartAt ℂ x
  let d := chartAt ℂ (f x)
  have hc : c x ∈ c.target := c.map_source (mem_chart_source ℂ x)
  have hn : ∀ᶠ w in 𝓝 (c x), f (c.symm w) ∈ d.source := by
    apply (hf.continuousAt.comp (c.continuousAt_symm hc)).preimage_mem_nhds
    simpa only [comp_apply, c.left_inv (mem_chart_source ℂ x)] using
      d.open_source.mem_nhds (mem_chart_source ℂ (f x))
  rintro ⟨b, hb⟩
  obtain ⟨W, hWsub, hWo, hx⟩ := mem_nhds_iff.mp
    (inter_mem (c.open_target.mem_nhds hc) (inter_mem hn hb))
  have hWt : W ⊆ c.target := fun w hw => (hWsub hw).1
  have hds : f '' (c.symm '' W) ⊆ d.source := by
    rintro y ⟨a, ⟨w, hw, rfl⟩, rfl⟩
    exact (hWsub hw).2.1
  have hopen : IsOpen (d '' (f '' (c.symm '' W))) :=
    d.isOpen_image_of_subset_source (ho _ (c.isOpen_image_symm_of_subset_target hWo hWt)) hds
  have heq : d '' (f '' (c.symm '' W)) = {b} := by
    ext y
    constructor
    · rintro ⟨v, ⟨a, ⟨w, hw, rfl⟩, rfl⟩, rfl⟩
      exact (hWsub hw).2.2
    · intro hy
      have hyb : y = b := hy
      subst y
      exact ⟨f (c.symm (c x)), ⟨c.symm (c x), ⟨c x, hx, rfl⟩, rfl⟩,
        (hWsub hx).2.2⟩
  exact not_isOpen_singleton b (heq ▸ hopen)

/-- Local power coordinates for the chart expression of an actual system map,
including at critical points. Openness is derived from its preferred lift. -/
theorem PreferredDiscLift.system_map_local_power_coordinate
    {F : HyperbolicSystem} {z : F.U 0} (P : PreferredDiscLift F z)
    (n : ℕ) (x : F.U n) :
    ∃ m : ℕ, ∃ e : OpenPartialHomeomorph ℂ ℂ,
      0 < m ∧ chartAt ℂ x x ∈ e.source ∧ e (chartAt ℂ x x) = 0 ∧
      ∀ w ∈ e.source, surfaceMapInCharts (F.map n) x w =
        chartAt ℂ (F.map n x) (F.map n x) + (e w) ^ m := by
  obtain ⟨m, e, hm, hx, he, hp⟩ := exists_local_power_coordinate
    (surfaceMapInCharts (F.map n) x) (chartAt ℂ x x)
    (analyticAt_surfaceMapInCharts (F.map n) (F.holomorphic n) x)
    (surfaceMapInCharts_not_eventually_constant (F.map n) (F.holomorphic n).continuous
      (P.system_map_isOpenMap n) x)
  exact ⟨m, e, hm, hx, he, by simpa only [surfaceMapInCharts_at] using hp⟩

end MCWDClassification
