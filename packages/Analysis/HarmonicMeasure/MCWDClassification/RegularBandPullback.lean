module
public import MCWDClassification.WholeLeafBandFrontier
public import MCWDClassification.RegularLevelPullback
public import Mathlib.Topology.Maps.Proper.Basic

@[expose] public section
open Set Function
open scoped Topology Manifold
namespace MCWDClassification

/-- Pulling back a compact whole-leaf band through a proper holomorphic open
map gives a compact band whose frontier is a finite union of whole regular
leaves, provided its target frontier is regular and avoids critical values. -/
theorem proper_regular_band_pullback
    {M N : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    [IsManifold 𝓘(ℂ) 1 M] [T2Space M]
    [TopologicalSpace N] [ChartedSpace ℂ N]
    [IsManifold 𝓘(ℂ) 1 N] [T2Space N]
    (f : M → N) (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f)
    (ho : IsOpenMap f) (hp : IsProperMap f)
    (u : M → ℝ) (v : N → ℝ) (hv : Continuous v) (hvo : IsOpenMap v)
    (hrec : ∀ x, u x = v (f x))
    (A W : Set N) (hA : IsCompact A) (hW : IsOpen W)
    (a b : ℝ) (hab : a < b) (hband : A = W ∩ v ⁻¹' Icc a b)
    (hsat : ∀ y ∈ A, levelComponent v y ⊆ A)
    (hh : ∀ x ∈ f ⁻¹' frontier A, RiemannDynamics.MHarmonicAt u x)
    (hvh : ∀ y ∈ frontier A, RiemannDynamics.MHarmonicAt v y)
    (hvr : ∀ y ∈ frontier A,
      fderiv ℝ (v ∘ (chartAt ℂ y).symm) (chartAt ℂ y y) ≠ 0)
    (hd : ∀ x ∈ f ⁻¹' frontier A,
      deriv (surfaceMapInCharts f x) (chartAt ℂ x x) ≠ 0) :
    IsCompact (f ⁻¹' A) ∧
    (∀ x ∈ frontier (f ⁻¹' A),
      fderiv ℝ (u ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) ≠ 0) ∧
    ∃ (s : Finset ↥(frontier (f ⁻¹' A) ∩ {x | u x = a}))
      (t : Finset ↥(frontier (f ⁻¹' A) ∩ {x | u x = b})),
      frontier (f ⁻¹' A) = (⋃ x ∈ s, levelComponent u x.val) ∪
        (⋃ x ∈ t, levelComponent u x.val) := by
  have he : u = v ∘ f := funext hrec
  have huc : Continuous u := he ▸ hv.comp hf.continuous
  have huo : IsOpenMap u := he ▸ hvo.comp ho
  have hfront := ho.preimage_frontier_eq_frontier_preimage hf.continuous A
  have hr : ∀ x ∈ frontier (f ⁻¹' A),
      fderiv ℝ (u ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) ≠ 0 := by
    intro x hx
    have hx' : f x ∈ frontier A := by rw [← hfront] at hx; exact hx
    exact surface_regular_pullback_of_noncritical f hf u v hrec x
      (hvh (f x) hx') (hd x hx') (hvr (f x) hx')
  refine ⟨hp.isCompact_preimage hA, hr, ?_⟩
  apply finite_whole_leaf_band_frontier u huc huo (f ⁻¹' A) (f ⁻¹' W)
    (hp.isCompact_preimage hA) (hW.preimage hf.continuous) a b hab
  · ext x
    simp only [mem_preimage, hband, mem_inter_iff]
    rw [hrec x]
  · intro x hx y hy
    exact hsat (f x) hx (mapsTo_levelComponent u v f hf.continuous hrec x hy)
  · intro x hx
    apply hh x
    rw [hfront]
    exact hx
  · exact hr

end MCWDClassification
