module
public import MCWDClassification.ProperSurfaceCompactPreimages
public import TauCeti.Topology.JordanCurve.Basic

@[expose] public section
open Set Function Filter Metric
open scoped Topology Manifold
noncomputable section
namespace MCWDClassification

/-- A round disc contained in a surface chart has its actual compact
closure and Jordan frontier given by the closed disc and circle in that
chart. No global planarity of the surface is required. -/
theorem surface_chart_disc_closure_frontier
    {N : Type*} [TopologicalSpace N] [ChartedSpace ℂ N] [T2Space N]
    (y : N) (r : ℝ) (hr : 0 < r)
    (ht : closedBall (chartAt ℂ y y) r ⊆ (chartAt ℂ y).target) :
    let c := chartAt ℂ y
    let Ω := c.symm '' ball (c y) r
    IsOpen Ω ∧ y ∈ Ω ∧
      closure Ω = c.symm '' closedBall (c y) r ∧
      IsCompact (closure Ω) ∧
      frontier Ω = c.symm '' sphere (c y) r ∧
      TauCeti.IsJordanCurve (frontier Ω) := by
  let c := chartAt ℂ y
  let Ω := c.symm '' ball (c y) r
  have hbt : ball (c y) r ⊆ c.target := ball_subset_closedBall.trans ht
  have hΩ : IsOpen Ω := c.isOpen_image_symm_of_subset_target isOpen_ball hbt
  have hy : y ∈ Ω := ⟨c y, mem_ball_self hr, c.left_inv (mem_chart_source ℂ y)⟩
  have hcomp : IsCompact (c.symm '' closedBall (c y) r) :=
    (isCompact_closedBall _ _).image_of_continuousOn (c.continuousOn_symm.mono ht)
  have hcl : closure Ω = c.symm '' closedBall (c y) r := by
    apply Subset.antisymm
    · exact closure_minimal (Set.image_mono ball_subset_closedBall) hcomp.isClosed
    · rintro z ⟨w, hw, rfl⟩
      apply mem_closure_image (c.continuousAt_symm (ht hw))
      rw [closure_ball _ hr.ne']
      exact hw
  have hfront : frontier Ω = c.symm '' sphere (c y) r := by
    ext z
    rw [frontier, hΩ.interior_eq, hcl]
    constructor
    · rintro ⟨⟨w, hw, rfl⟩, hn⟩
      refine ⟨w, ?_, rfl⟩
      apply mem_sphere.mpr
      apply le_antisymm (mem_closedBall.mp hw)
      apply le_of_not_gt
      intro hl
      exact hn ⟨w, mem_ball.mpr hl, rfl⟩
    · rintro ⟨w, hw, rfl⟩
      refine ⟨⟨w, sphere_subset_closedBall hw, rfl⟩, ?_⟩
      rintro ⟨v, hv, he⟩
      have hvw : v = w := c.symm.injOn (hbt hv) (ht (sphere_subset_closedBall hw)) he
      subst v
      exact (not_lt_of_ge (mem_sphere.mp hw).ge) (mem_ball.mp hv)
  refine ⟨hΩ, hy, hcl, hcl.symm ▸ hcomp, hfront, ?_⟩
  rw [hfront]
  exact (TauCeti.isJordanCurve_sphere (c y) hr).image
    (c.continuousOn_symm.mono (sphere_subset_closedBall.trans ht))
    (c.symm.injOn.mono (sphere_subset_closedBall.trans ht))

/-- Choose a relatively compact round chart neighbourhood whose boundary
contains no branch value of the proper open holomorphic surface map.
The radius is selected using the already proved finiteness of critical
values over a compact target chart disc. -/
theorem exists_small_regular_surface_chart_disc
    {M N : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    [IsManifold 𝓘(ℂ) 1 M] [TopologicalSpace N] [ChartedSpace ℂ N]
    [IsManifold 𝓘(ℂ) 1 N] [T2Space N]
    (f : M → N) (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f)
    (ho : IsOpenMap f) (hp : IsProperMap f)
    (y : N) (W : Set N) (hW : IsOpen W) (hy : y ∈ W) :
    ∃ r : ℝ, 0 < r ∧
      closedBall (chartAt ℂ y y) r ⊆ (chartAt ℂ y).target ∧
      (chartAt ℂ y).symm '' closedBall (chartAt ℂ y y) r ⊆ W ∧
      ∀ x, f x ∈ (chartAt ℂ y).symm '' sphere (chartAt ℂ y y) r →
        deriv (surfaceMapInCharts f x) (chartAt ℂ x x) ≠ 0 := by
  let c := chartAt ℂ y
  let V := c.target ∩ c.symm ⁻¹' W
  have hV : IsOpen V := c.isOpen_inter_preimage_symm hW
  have hyV : c y ∈ V := by
    refine ⟨c.map_source (mem_chart_source ℂ y), ?_⟩
    change c.symm (c y) ∈ W
    rw [c.left_inv (mem_chart_source ℂ y)]
    exact hy
  obtain ⟨R, hR, hball⟩ := nhds_basis_closedBall.mem_iff.mp (hV.mem_nhds hyV)
  let K := c.symm '' closedBall (c y) R
  have hbt : closedBall (c y) R ⊆ c.target := fun z hz => (hball hz).1
  have hK : IsCompact K :=
    (isCompact_closedBall _ _).image_of_continuousOn (c.continuousOn_symm.mono hbt)
  let S := K ∩ f '' {x | deriv (surfaceMapInCharts f x) (chartAt ℂ x x) = 0}
  have hS : S.Finite := finite_surface_critical_values_over_compact_of_proper f hf ho hp K hK
  have hdist : ((fun z : N => dist (c z) (c y)) '' S).Finite := hS.image _
  obtain ⟨r, hr, hrnot⟩ :=
    (Ioo_infinite (half_lt_self hR)).exists_notMem_finite hdist
  have hrpos : 0 < r := lt_trans (half_pos hR) hr.1
  have hrball : closedBall (c y) r ⊆ closedBall (c y) R := closedBall_subset_closedBall hr.2.le
  refine ⟨r, hrpos, hrball.trans hbt, ?_, ?_⟩
  · rintro z ⟨w, hw, rfl⟩
    exact (hball (hrball hw)).2
  · intro x hx hcrit
    obtain ⟨w, hw, hwe⟩ := hx
    have hwR : w ∈ closedBall (c y) R := hrball (sphere_subset_closedBall hw)
    have hxK : f x ∈ K := ⟨w, hwR, hwe⟩
    apply hrnot
    refine ⟨f x, ⟨hxK, x, hcrit, rfl⟩, ?_⟩
    change dist (c (f x)) (c y) = r
    rw [← hwe]
    change dist (c (c.symm w)) (c y) = r
    rw [c.right_inv (hbt hwR)]
    exact mem_sphere.mp hw

#print axioms surface_chart_disc_closure_frontier
#print axioms exists_small_regular_surface_chart_disc
end MCWDClassification
