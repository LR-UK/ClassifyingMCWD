module
public import MCWDClassification.FiniteSurfaceDiscCoveringRetraction
public import MCWDClassification.ProperSurfaceRegularCoreCovering
public import Mathlib.Topology.Homeomorph.Lemmas

@[expose] public section
set_option backward.isDefEq.respectTransparency false
open Set Function Metric
open scoped Topology ContinuousMap Manifold
noncomputable section
namespace MCWDClassification
open DifferentialGeometry.Topology

/-- For a proper open holomorphic surface map, the actual full preimage
of the disc-excised target is homotopy equivalent to the actual full
preimage of the target with its specified centres punctured. Regularity
is used on that punctured target to obtain the actual covering. -/
theorem surface_regular_chart_disc_preimage_homotopyEquiv
    {M N ι : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    [IsManifold 𝓘(ℂ) 1 M] [TopologicalSpace N] [ChartedSpace ℂ N]
    [IsManifold 𝓘(ℂ) 1 N] [T2Space M] [T2Space N] [Finite ι]
    (f : M → N) (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f)
    (ho : IsOpenMap f) (hp : IsProperMap f)
    (X : Set N) (c : ι → N) (r : ι → ℝ) (hr : ∀ i, 0 < r i)
    (ht : ∀ i, closedBall (chartAt ℂ (c i) (c i)) (r i) ⊆ (chartAt ℂ (c i)).target)
    (hsub : ∀ i, (chartAt ℂ (c i)).symm ''
      closedBall (chartAt ℂ (c i) (c i)) (r i) ⊆ X)
    (hdis : Pairwise (Disjoint on fun i =>
      (chartAt ℂ (c i)).symm '' closedBall (chartAt ℂ (c i) (c i)) (r i)))
    (hreg : ∀ x, f x ∈ X \ range c →
      deriv (surfaceMapInCharts f x) (chartAt ℂ x x) ≠ 0) :
    Nonempty (↥(f ⁻¹' (X \ ⋃ i, (chartAt ℂ (c i)).symm ''
      ball (chartAt ℂ (c i) (c i)) (r i))) ≃ₕ ↥(f ⁻¹' (X \ range c))) := by
  let D := fun i => (chartAt ℂ (c i)).symm ''
    ball (chartAt ℂ (c i) (c i)) (r i)
  let B := X \ range c
  let K := X \ ⋃ i, D i
  let T := f ⁻¹' B
  let p := B.restrictPreimage f
  have hcov : IsCoveringMap p :=
    isCoveringMap_restrictPreimage_surface_regular_set f hf ho hp B hreg
  obtain ⟨er, _⟩ := finite_surface_chart_disc_covering_puncture_retraction
    X c r hr ht hsub hdis p hcov
  have hKB : K ⊆ B := by
    intro z hz
    refine ⟨hz.1, ?_⟩
    rintro ⟨i, rfl⟩
    have hcD : c i ∈ D i :=
      (surface_chart_disc_closure_frontier (c i) (r i) (hr i) (ht i)).2.1
    exact hz.2 (mem_iUnion.mpr ⟨i, hcD⟩)
  have hrange : f ⁻¹' K ⊆ range (Subtype.val : T → M) := by
    intro z hz
    exact ⟨⟨z, hKB hz⟩, rfl⟩
  let eA : ↥((Subtype.val : T → M) ⁻¹' (f ⁻¹' K)) ≃ₜ ↥(f ⁻¹' K) :=
    Topology.IsEmbedding.subtypeVal.homeomorphOfSubsetRange hrange
  let eU := Homeomorph.Set.univ T
  exact ⟨eA.symm.toHomotopyEquiv.trans (er.trans eU.toHomotopyEquiv)⟩

#print axioms surface_regular_chart_disc_preimage_homotopyEquiv
end MCWDClassification
