module
public import MCWDClassification.CoordinateBandCovering
public import MCWDClassification.SurfaceRegularLocalInverse

@[expose] public section
open Set Function
open scoped Topology Manifold
namespace MCWDClassification

/-- Regularity of the source harmonic coordinate gives a covering of an
entire compact coordinate band under a holomorphic surface map. -/
theorem isCoveringMap_compact_regular_surface_band
    {M N : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
    [IsManifold 𝓘(ℂ) 1 M] [TopologicalSpace N] [T2Space N] [ChartedSpace ℂ N]
    [IsManifold 𝓘(ℂ) 1 N]
    (f : M → N) (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f)
    (u : M → ℝ) (v : N → ℝ) (hrec : ∀ x, u x = v (f x))
    (I : Set ℝ) (A W : Set M) (B V : Set N)
    (hA : A = u ⁻¹' I ∩ W) (hB : B = v ⁻¹' I ∩ V)
    (hW : IsOpen W) (hV : IsOpen V) (hcompact : IsCompact A)
    (hmap : MapsTo f A B)
    (hv : ∀ x ∈ A, RiemannDynamics.MHarmonicAt v (f x))
    (hu : ∀ x ∈ A, fderiv ℝ (u ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) ≠ 0) :
    IsCoveringMap (fun x : A => (⟨f x, hmap x.property⟩ : B)) := by
  apply isCoveringMap_compact_coordinate_band_map f u v I A W B V hA hB hcompact hmap
  · intro x hx
    obtain ⟨e, hxe, he⟩ := surface_local_homeomorph_of_regular_level_recurrence
      f hf u v hrec x (hv x hx) (hu x hx)
    have hxW : x ∈ W := (hA ▸ hx).2
    have hxV : e x ∈ V := by rw [he]; exact (hB ▸ hmap hx).2
    obtain ⟨E, hxE, hEe, hEW, hEV⟩ :=
      exists_local_inverse_in_neighborhoods e x hxe W V hW hV hxW hxV
    exact ⟨E, hxE, hEe.trans he, hEW, hEV⟩
  · exact hrec

end MCWDClassification
