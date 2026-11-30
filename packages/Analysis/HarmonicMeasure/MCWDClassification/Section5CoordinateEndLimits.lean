module
public import MCWDClassification.Section5PreferredCoordinateBoundary
public import MCWDClassification.Section5RadialCurveWitness
public import MCWDClassification.Sections.Section05PositiveBoundary

@[expose] public section
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter Function Complex RiemannDynamics AreaDeficit.Surfaces MeasureTheory
open scoped Topology Manifold ContDiff
noncomputable section
namespace MCWDClassification

/-- For an actual positive-boundary surface, scalar radial limits yield the
intrinsic end-set witnesses used in Theorem5.5. No planar or genus assumption
is needed for this direction of boundary identification. -/
theorem DiscCover.ae_end_curveLimit_of_radial_values
    {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    [T2Space M] [ConnectedSpace M] [IsManifold 𝓘(ℂ) ω M] [NoncompactSpace M]
    (p : DiscCover M) {q : M} (hG : HasGreenFunction q)
    (u : M → ℝ) (S : Set ℝ)
    (hu : ∀ᵐ θ : ℝ, ∃ c ∈ S, Tendsto
      (fun r : Ico (0 : ℝ) 1 => u (p.projection
        (discRadiusPoint (circleMap 0 1 θ) (by simp) r))) radialApproach (𝓝 c)) :
    ∀ᵐ θ : ℝ, ∃ e : SurfaceEnd M,
      (∀ C : ℝ, 0 ≤ C → SurfaceEnd.TendsToEndAlong p.projection
        (stolzApproach (circleMap 0 1 θ) C) e) ∧
      ∃ c ∈ S, e.HasCurveLimit u (𝓝 c) := by
  filter_upwards [MCWDClassification.DiscCover.ae_unique_radial_end_of_hasGreenFunction p hG, hu]
    with θ he huθ
  obtain ⟨e, he, _⟩ := he
  obtain ⟨c, hc, hlim⟩ := huθ
  refine ⟨e, (radial_end_limit_iff_stolz_end_limits p (circleMap 0 1 θ) (by simp) e).mp he,
    c, hc, ?_⟩
  exact MCWDClassification.DiscCover.hasCurveLimit_of_radial_coordinate_limit p
    (circleMap 0 1 θ) (by simp) e u (𝓝 c) he hlim

/-- Descent of the actual half-plane preferred coordinates places almost
every covering boundary direction at a lower end of the harmonic potential. -/
theorem PreferredDiscLift.ae_halfPlane_lower_end
    {F : HyperbolicSystem} {z : F.U 0} (P : PreferredDiscLift F z)
    (hF : ¬ F.InfinitesimallyContracting) (hthin : F.EssentiallyThin)
    (hp : ∀ n, IsProperMap (F.map n)) (G : ℕ → ℂ → ℂ)
    (hGhol : ∀ k, DifferentiableOn ℂ (G k) (ball 0 1))
    (hGmap : ∀ k, MapsTo (G k) (ball (0 : ℂ) 1) (ball 0 1))
    (hGzero : ∀ k, G k 0 = 0)
    (hcompat : ∀ k (x : unitDisc), G k x = G (k + 1) (P.map k x : ℂ))
    (hTail : TendstoLocallyUniformlyOn G id atTop (ball (0 : ℂ) 1))
    (a : Circle) (k : ℕ) (u : F.U k → ℝ)
    (hu : ∀ x : unitDisc, u ((P.cover k).projection x) = (boundaryCayley a (G k x)).im) :
    ∀ᵐ θ : ℝ, ∃ e : SurfaceEnd (F.U k),
      (∀ C : ℝ, 0 ≤ C → SurfaceEnd.TendsToEndAlong (P.cover k).projection
        (stolzApproach (circleMap 0 1 θ) C) e) ∧ e.HasCurveLimit u (𝓝 0) := by
  let : NoncompactSpace (F.U k) := F.noncompact_of_thin_noncontracting hF hthin k
  have hcoord := P.ae_preferred_halfPlane_height_zero
    hF hthin hp G hGhol hGmap hGzero hcompat hTail a k
  have hvalues : ∀ᵐ θ : ℝ, ∃ c ∈ ({0} : Set ℝ), Tendsto
      (fun r : Ico (0 : ℝ) 1 => u ((P.cover k).projection
        (discRadiusPoint (circleMap 0 1 θ) (by simp) r))) radialApproach (𝓝 c) := by
    filter_upwards [hcoord] with θ hθ
    refine ⟨0, mem_singleton 0, ?_⟩
    exact hθ.congr' (Eventually.of_forall (fun r => (hu (discRadiusPoint (circleMap 0 1 θ) (by simp) r)).symm))
  filter_upwards [MCWDClassification.DiscCover.ae_end_curveLimit_of_radial_values (P.cover k)
    (F.hasGreenFunction_of_thin_noncontracting hF hthin k ((P.cover k).projection discZero))
    u {0} hvalues] with θ hθ
  obtain ⟨e, he, c, hc, hcu⟩ := hθ
  rw [mem_singleton_iff] at hc
  exact ⟨e, he, hc ▸ hcu⟩

/-- Descent of the actual normalised strip coordinates places almost every
covering boundary direction at either a lower or an upper end. Separation of
these two intrinsic end sets is the independent genus-zero part of5.3. -/
theorem PreferredDiscLift.ae_strip_lower_or_upper_end
    {F : HyperbolicSystem} {z : F.U 0} (P : PreferredDiscLift F z)
    (hF : ¬ F.InfinitesimallyContracting) (hthin : F.EssentiallyThin)
    (hp : ∀ n, IsProperMap (F.map n)) (G : ℕ → ℂ → ℂ)
    (hGhol : ∀ k, DifferentiableOn ℂ (G k) (ball 0 1))
    (hGmap : ∀ k, MapsTo (G k) (ball (0 : ℂ) 1) (ball 0 1))
    (hGzero : ∀ k, G k 0 = 0)
    (hcompat : ∀ k (x : unitDisc), G k x = G (k + 1) (P.map k x : ℂ))
    (hTail : TendstoLocallyUniformlyOn G id atTop (ball (0 : ℂ) 1))
    (a b : Circle) (hab : a ≠ b) (k : ℕ) (u : F.U k → ℝ)
    (hu : ∀ x : unitDisc, u ((P.cover k).projection x) =
      (boundaryStrip a (boundaryCayley a (b : ℂ)).re (G k x)).im / Real.pi) :
    ∀ᵐ θ : ℝ, ∃ e : SurfaceEnd (F.U k),
      (∀ C : ℝ, 0 ≤ C → SurfaceEnd.TendsToEndAlong (P.cover k).projection
        (stolzApproach (circleMap 0 1 θ) C) e) ∧
      (e.HasCurveLimit u (𝓝 0) ∨ e.HasCurveLimit u (𝓝 1)) := by
  let : NoncompactSpace (F.U k) := F.noncompact_of_thin_noncontracting hF hthin k
  have hcoord := P.ae_preferred_strip_height_zero_or_one
    hF hthin hp G hGhol hGmap hGzero hcompat hTail a b hab k
  have hvalues : ∀ᵐ θ : ℝ, ∃ c ∈ ({0, 1} : Set ℝ), Tendsto
      (fun r : Ico (0 : ℝ) 1 => u ((P.cover k).projection
        (discRadiusPoint (circleMap 0 1 θ) (by simp) r))) radialApproach (𝓝 c) := by
    filter_upwards [hcoord] with θ hθ
    obtain ⟨c, hc, hlim⟩ := hθ
    refine ⟨c, by simpa only [mem_insert_iff, mem_singleton_iff] using hc, ?_⟩
    exact hlim.congr' (Eventually.of_forall (fun r => (hu (discRadiusPoint (circleMap 0 1 θ) (by simp) r)).symm))
  filter_upwards [MCWDClassification.DiscCover.ae_end_curveLimit_of_radial_values (P.cover k)
    (F.hasGreenFunction_of_thin_noncontracting hF hthin k ((P.cover k).projection discZero))
    u {0, 1} hvalues] with θ hθ
  obtain ⟨e, he, c, hc, hcu⟩ := hθ
  refine ⟨e, he, ?_⟩
  rcases hc with hc | hc
  · exact Or.inl (hc ▸ hcu)
  · exact Or.inr ((mem_singleton_iff.mp hc) ▸ hcu)

end MCWDClassification

