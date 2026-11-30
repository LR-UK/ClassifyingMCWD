module
public import MCWDClassification.SurfaceCriticalChartComparison

@[expose] public section
open Set Function Filter Metric
open scoped Topology Manifold
namespace MCWDClassification
variable {M N : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
  [IsManifold 𝓘(ℂ) 1 M] [TopologicalSpace N] [ChartedSpace ℂ N]
  [IsManifold 𝓘(ℂ) 1 N]

/-- Each point has an open neighbourhood with finitely many critical
points, obtained from a compact ball in a valid chart region. -/
theorem exists_neighborhood_finite_surface_critical_points
    (f : M → N) (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f) (ho : IsOpenMap f) (x : M) :
    ∃ U : Set M, IsOpen U ∧ x ∈ U ∧
      {y ∈ U | deriv (surfaceMapInCharts f y) (chartAt ℂ y y) = 0}.Finite := by
  let c := chartAt ℂ x
  let d := chartAt ℂ (f x)
  let W := c.target ∩ c.symm ⁻¹' (f ⁻¹' d.source)
  have hWo : IsOpen W := c.symm.isOpen_inter_preimage (d.open_source.preimage hf.continuous)
  have hxW : c x ∈ W := by
    refine ⟨c.map_source (mem_chart_source ℂ x), ?_⟩
    change f (c.symm (c x)) ∈ d.source
    rw [c.left_inv (mem_chart_source ℂ x)]
    exact mem_chart_source ℂ (f x)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (hWo.mem_nhds hxW)
  have hhalf : 0 < ε / 2 := half_pos hε
  have hclosed : closedBall (c x) (ε / 2) ⊆ W :=
    (closedBall_subset_ball (half_lt_self hε)).trans hball
  have htarget : ball (c x) (ε / 2) ⊆ c.target :=
    fun w hw => (hclosed (ball_subset_closedBall hw)).1
  let U := c.symm '' ball (c x) (ε / 2)
  refine ⟨U, c.isOpen_image_symm_of_subset_target isOpen_ball htarget,
    ⟨c x, mem_ball_self hhalf, c.left_inv (mem_chart_source ℂ x)⟩, ?_⟩
  have hfin := finite_centered_critical_points_in_chart_image f hf ho x (f x)
    (closedBall (c x) (ε / 2)) (isCompact_closedBall _ _) hclosed
  apply hfin.subset
  rintro y ⟨⟨w, hw, rfl⟩, hy⟩
  exact ⟨⟨w, ball_subset_closedBall hw, rfl⟩, hy⟩

/-- A compact source region of an open holomorphic surface map contains
only finitely many critical points, in the point-centred chart convention. -/
theorem finite_surface_critical_points_on_compact
    (f : M → N) (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f) (ho : IsOpenMap f)
    (K : Set M) (hK : IsCompact K) :
    {x ∈ K | deriv (surfaceMapInCharts f x) (chartAt ℂ x x) = 0}.Finite := by
  classical
  choose U hUo hxU hfin using (fun x : K =>
    exists_neighborhood_finite_surface_critical_points f hf ho x.val)
  have hcover : K ⊆ ⋃ x : K, U x := by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x, hx⟩, hxU ⟨x, hx⟩⟩
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover U hUo hcover
  have hfinite : (⋃ x ∈ s, {y ∈ U x |
      deriv (surfaceMapInCharts f y) (chartAt ℂ y y) = 0}).Finite :=
    s.finite_toSet.biUnion (fun x _ => hfin x)
  apply hfinite.subset
  intro y hy
  obtain ⟨x, hx⟩ := mem_iUnion.mp (hs hy.1)
  obtain ⟨hxs, hyU⟩ := mem_iUnion.mp hx
  exact mem_iUnion.mpr ⟨x, mem_iUnion.mpr ⟨hxs, ⟨hyU, hy.2⟩⟩⟩

/-- Choose a surface scalar level avoiding critical values from an entire
compact source region, after combining finitely many chart neighbourhoods. -/
theorem exists_level_avoiding_compact_surface_critical_values
    (f : M → N) (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f) (ho : IsOpenMap f)
    (v : N → ℝ) (K : Set M) (hK : IsCompact K)
    (l r : ℝ) (hlr : l < r) :
    ∃ c ∈ Ioo l r, ∀ x ∈ K, v (f x) = c →
      deriv (surfaceMapInCharts f x) (chartAt ℂ x x) ≠ 0 := by
  have hfinite := (finite_surface_critical_points_on_compact f hf ho K hK).image (v ∘ f)
  obtain ⟨c, hc, hnot⟩ := (Ioo_infinite hlr).exists_notMem_finite hfinite
  refine ⟨c, hc, ?_⟩
  intro x hx heq hcrit
  exact hnot ⟨x, ⟨hx, hcrit⟩, heq⟩

end MCWDClassification
