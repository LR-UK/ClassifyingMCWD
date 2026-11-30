module
public import MCWDClassification.ProperSurfaceRegularChartDiscs
public import Mathlib.Order.Filter.Finite
public import Mathlib.Topology.Separation.Hausdorff

@[expose] public section
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric
open scoped Topology Manifold
noncomputable section
namespace MCWDClassification

/-- Select actual pairwise disjoint compact round chart discs about a
finite target set inside a prescribed open set. Their circle boundaries
avoid branch values of the given proper open holomorphic surface map.
The finite disjoint neighbourhoods are reused from Mathlib's filter
separation theorem. -/
theorem exists_disjoint_regular_surface_chart_discs
    {M N : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    [IsManifold 𝓘(ℂ) 1 M] [TopologicalSpace N] [ChartedSpace ℂ N]
    [IsManifold 𝓘(ℂ) 1 N] [T2Space N]
    (f : M → N) (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f)
    (ho : IsOpenMap f) (hp : IsProperMap f)
    (B Ω : Set N) (hB : B.Finite) (hΩ : IsOpen Ω) (hBΩ : B ⊆ Ω) :
    ∃ r : B → ℝ,
      (∀ b, 0 < r b ∧
        closedBall (chartAt ℂ b.val b.val) (r b) ⊆ (chartAt ℂ b.val).target ∧
        (chartAt ℂ b.val).symm '' closedBall (chartAt ℂ b.val b.val) (r b) ⊆ Ω ∧
        ∀ x, f x ∈ (chartAt ℂ b.val).symm '' sphere (chartAt ℂ b.val b.val) (r b) →
          deriv (surfaceMapInCharts f x) (chartAt ℂ x x) ≠ 0) ∧
      Pairwise (Disjoint on fun b : B =>
        (chartAt ℂ b.val).symm '' closedBall (chartAt ℂ b.val b.val) (r b)) := by
  classical
  let : Fintype B := hB.fintype
  have hsep : Pairwise (Disjoint on fun b : B => 𝓝 b.val) :=
    fun b c hbc => pairwise_disjoint_nhds (fun he => hbc (Subtype.ext he))
  obtain ⟨U, hU, hdis⟩ := hsep.exists_mem_filter_of_disjoint
  have hchoice (b : B) : ∃ r : ℝ, 0 < r ∧
      closedBall (chartAt ℂ b.val b.val) r ⊆ (chartAt ℂ b.val).target ∧
      (chartAt ℂ b.val).symm '' closedBall (chartAt ℂ b.val b.val) r ⊆ Ω ∩ U b ∧
      ∀ x, f x ∈ (chartAt ℂ b.val).symm '' sphere (chartAt ℂ b.val b.val) r →
        deriv (surfaceMapInCharts f x) (chartAt ℂ x x) ≠ 0 := by
    obtain ⟨V, hV, hVo, hbV⟩ :=
      _root_.mem_nhds_iff.mp (inter_mem (hΩ.mem_nhds (hBΩ b.property)) (hU b))
    obtain ⟨r, hr, ht, hVdisc, hreg⟩ :=
      exists_small_regular_surface_chart_disc f hf ho hp b.val V hVo hbV
    exact ⟨r, hr, ht, hVdisc.trans hV, hreg⟩
  choose r hr ht hdisc hreg using hchoice
  refine ⟨r, fun b => ⟨hr b, ht b, (hdisc b).trans inter_subset_left, hreg b⟩, ?_⟩
  intro b c hbc
  exact (hdis hbc).mono
    ((hdisc b).trans inter_subset_right) ((hdisc c).trans inter_subset_right)

#print axioms exists_disjoint_regular_surface_chart_discs
end MCWDClassification
