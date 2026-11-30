module
public import MCWDClassification.Section5EveryCoverCoordinateBoundary

@[expose] public section
set_option backward.isDefEq.respectTransparency false
open Set Filter Function Metric Complex AreaDeficit.Surfaces MeasureTheory
open scoped Topology Manifold
noncomputable section
namespace MCWDClassification

/-- The normalized harmonic family itself, rather than a replacement
coordinate potential, has the source proof's radial endpoint values in
EVERY universal cover. The affine coordinate bridge and its normalization
are proved internally from harmonic uniqueness and the full union range. -/
theorem PreferredDiscLift.ae_every_cover_normalized_harmonic_boundary_values
    {F : HyperbolicSystem} {z : F.U 0} (P : PreferredDiscLift F z)
    (hF : ¬ F.InfinitesimallyContracting) (hthin : F.EssentiallyThin)
    (hp : ∀ n, IsProperMap (F.map n))
    (u : ∀ n, F.U n → ℝ)
    (hh : ∀ n, RiemannDynamics.MHarmonicOn (u n) univ)
    (hn : ∀ n, ∃ x y, u n x ≠ u n y)
    (hrec : ∀ n x, u n x = u (n + 1) (F.map n x))
    (hdist : ∀ k x y, u k x = u k y ↔
      Tendsto (fun j => (F.shift k).orbitDistance j x y) atTop (𝓝 0)) :
    (((⋃ n, range (u n)) = Ioo (0 : ℝ) 1) → ∀ k (p : DiscCover (F.U k)),
      ∀ᵐ θ : ℝ, ∃ d : ℝ, (d = 0 ∨ d = 1) ∧ Tendsto
        (fun r => u k (p.projection (discRadiusPoint (circleMap 0 1 θ) (by simp) r)))
        radialApproach (𝓝 d)) ∧
    (((⋃ n, range (u n)) = Ioi (0 : ℝ)) → ∀ k (p : DiscCover (F.U k)),
      ∀ᵐ θ : ℝ, Tendsto
        (fun r => u k (p.projection (discRadiusPoint (circleMap 0 1 θ) (by simp) r)))
        radialApproach (𝓝 0)) := by
  obtain ⟨G, H, c, v, A, hc, hdesc, hiter, hgeom, hfull, _, α, β, hα, hαβ⟩ :=
    P.exists_retained_family_affine_to_contraction_coordinate hF hthin u hh hn hrec hdist
  constructor
  · intro hrange k p
    obtain ⟨p₁, p₂, hpq, a, b, hab, hf⟩ :=
      A.normalized_interval_family_height_case hc hgeom hfull u (fun n => v n) hdesc α β hα hαβ hrange
    exact A.ae_every_cover_strip_two_values hF hthin hp hiter u p₁ p₂ hpq a b hab hf k p
  · intro hrange k p
    obtain ⟨p₁, a, _, hf⟩ :=
      A.normalized_halfline_family_height_case hc hgeom hfull u (fun n => v n) hdesc α β hα hαβ hrange
    exact A.ae_every_cover_halfPlane_zero hF hthin hp hiter u p₁ a hf k p

end MCWDClassification
