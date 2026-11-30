module
public import MCWDClassification.ProperSurfaceDisjointBranchDiscs
public import MCWDClassification.SurfaceDiscExcisionCompactCore

@[expose] public section
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric
open scoped Topology Manifold
noncomputable section
namespace MCWDClassification

/-- Excise actual disjoint branch-value chart discs from the compact
target core, retaining a specified regular point. The remaining actual
compact connected bordered closure contains only regular values.
No regular-core, compactness or triangulation conclusion is assumed. -/
theorem exists_compact_connected_regular_surface_excision
    {M N : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    [IsManifold 𝓘(ℂ) 1 M] [TopologicalSpace N] [ChartedSpace ℂ N]
    [IsManifold 𝓘(ℂ) 1 N] [T2Space N]
    (f : M → N) (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f)
    (ho : IsOpenMap f) (hp : IsProperMap f)
    (Ω : Set N) (hΩ : IsOpen Ω) (hΩconn : IsConnected Ω)
    (hcompact : IsCompact (closure Ω))
    (hboundary : ∀ p ∈ frontier Ω,
      ∃ e : OpenPartialHomeomorph N ℂ, p ∈ e.source ∧
        ∀ z ∈ e.source, z ∈ Ω ↔ 0 < (e z).re)
    (hfrontreg : ∀ x, f x ∈ frontier Ω →
      deriv (surfaceMapInCharts f x) (chartAt ℂ x x) ≠ 0)
    (a : N) (ha : a ∈ Ω)
    (hareg : ∀ x, f x = a →
      deriv (surfaceMapInCharts f x) (chartAt ℂ x x) ≠ 0) :
    ∃ F : Set N, IsOpen F ∧ a ∈ F ∧ closure F ⊆ closure Ω ∧
      IsCompact (closure F) ∧ IsConnected (closure F) ∧
      Nonempty (ChartedSpace (EuclideanHalfSpace 2) (closure F)) ∧
      ∀ x, f x ∈ closure F →
        deriv (surfaceMapInCharts f x) (chartAt ℂ x x) ≠ 0 := by
  classical
  let B := closure Ω ∩ f '' {x | deriv (surfaceMapInCharts f x) (chartAt ℂ x x) = 0}
  have hB : B.Finite := finite_surface_critical_values_over_compact_of_proper f hf ho hp
    (closure Ω) hcompact
  have hBΩ : B ⊆ Ω := by
    intro y hy
    by_contra hyΩ
    obtain ⟨x, hcrit, rfl⟩ := hy.2
    have hfx : f x ∈ frontier Ω := ⟨hy.1, by simpa only [hΩ.interior_eq] using hyΩ⟩
    exact hfrontreg x hfx hcrit
  have haB : a ∉ B := by
    rintro ⟨_, x, hcrit, hxa⟩
    exact hareg x hxa hcrit
  have hBpunctured : B ⊆ Ω \ {a} := fun y hy =>
    ⟨hBΩ hy, fun he => haB (he ▸ hy)⟩
  obtain ⟨r, hparams, hdis⟩ := exists_disjoint_regular_surface_chart_discs
    f hf ho hp B (Ω \ {a}) hB (hΩ.sdiff isClosed_singleton) hBpunctured
  let c := fun b : B => b.val
  let D := fun b : B => (chartAt ℂ b.val).symm ''
    ball (chartAt ℂ b.val b.val) (r b)
  let K := fun b : B => (chartAt ℂ b.val).symm ''
    closedBall (chartAt ℂ b.val b.val) (r b)
  let F := Ω \ ⋃ b : B, K b
  let : Fintype B := hB.fintype
  have hinside : ∀ b : B, K b ⊆ Ω := fun b => (hparams b).2.2.1.trans sdiff_subset
  have haK : ∀ b : B, a ∉ K b := fun b hb =>
    ((hparams b).2.2.1 hb).2 rfl
  obtain ⟨hFo, haF, hFc, hFconn, hFchart⟩ :=
    surface_disc_excision_compact_connected_bordered Ω hΩ hΩconn hcompact hboundary c r
      (fun b => (hparams b).1) (fun b => (hparams b).2.1) hinside hdis a ha haK
  have hcl : closure F = closure Ω \ ⋃ b : B, D b :=
    surface_disc_excision_closure Ω hΩ c r (fun b => (hparams b).1)
      (fun b => (hparams b).2.1) hinside hdis
  have hclΩ : closure F ⊆ closure Ω := closure_mono sdiff_subset
  refine ⟨F, hFo, haF, hclΩ, hFc, hFconn, hFchart, ?_⟩
  intro x hx hcrit
  have hxb : f x ∈ B := ⟨hclΩ hx, x, hcrit, rfl⟩
  let b : B := ⟨f x, hxb⟩
  have hcenter : f x ∈ D b :=
    (surface_chart_disc_closure_frontier b.val (r b) (hparams b).1
      (hparams b).2.1).2.1
  rw [hcl] at hx
  exact hx.2 (mem_iUnion.mpr ⟨b, hcenter⟩)

#print axioms exists_compact_connected_regular_surface_excision
end MCWDClassification
