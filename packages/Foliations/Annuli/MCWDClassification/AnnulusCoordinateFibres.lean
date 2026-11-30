module
public import MCWDClassification.BandAnnulusDescent

@[expose] public section
open Set Function AreaDeficit.Surfaces
open scoped Topology Manifold
namespace MCWDClassification

/-- The descended exponential coordinate retains the exact integral-period
relation on covering fibres, including the vertical normalization of the band. -/
theorem annulus_coordinate_fibres_iff_period
    {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ) 1 M]
    (p : DiscCover M) (B : TopologicalSpace.Opens M) (a : unitDisc)
    (q : unitDisc → ℂ) (l t : ℝ) (ht : 0 < t)
    (e : OpenPartialHomeomorph B ℂ) (hs : e.source = univ)
    (he : ∀ x : liftedOpenRegion p B a,
      e ⟨p.projection x, connectedComponentIn_subset
        (p.projection ⁻¹' (B : Set M)) a x.property⟩ =
        translationExp t (q x - (⟨0, l⟩ : ℂ))) :
    ∀ b ∈ liftedOpenRegion p B a, ∀ c ∈ liftedOpenRegion p B a,
      p.projection b = p.projection c ↔
        ∃ k : ℤ, q c = q b + ((k • t : ℝ) : ℂ) := by
  intro b hb c hc
  let b' : B := ⟨p.projection b, connectedComponentIn_subset _ a hb⟩
  let c' : B := ⟨p.projection c, connectedComponentIn_subset _ a hc⟩
  have hex : e c' = e b' ↔ ∃ k : ℤ, q c = q b + ((k • t : ℝ) : ℂ) := by
    rw [show e c' = translationExp t (q c - (⟨0, l⟩ : ℂ)) from he ⟨c, hc⟩,
      show e b' = translationExp t (q b - (⟨0, l⟩ : ℂ)) from he ⟨b, hb⟩,
      translationExp_eq_iff t (ne_of_gt ht)]
    constructor
    · rintro ⟨k, hk⟩
      refine ⟨k, ?_⟩
      linear_combination hk
    · rintro ⟨k, hk⟩
      refine ⟨k, ?_⟩
      rw [hk]
      abel
  constructor
  · intro h
    apply hex.mp
    exact congrArg e (Subtype.ext h.symm)
  · intro h
    have hh : c' = b' := e.injOn (by rw [hs]; trivial) (by rw [hs]; trivial) (hex.mpr h)
    exact (congrArg Subtype.val hh).symm

/-- The descended exponential coordinate retains its exact height-to-radius
formula downstairs, for restricting a larger annulus to a closed inner band. -/
theorem annulus_coordinate_norm_from_cover
    {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ) 1 M]
    (p : DiscCover M) (B : TopologicalSpace.Opens M) (a : unitDisc)
    (q : unitDisc → ℂ) (u : M → ℝ) (l t : ℝ)
    (hu : ∀ x, u (p.projection x) = (q x).im)
    (honto : p.projection '' (liftedOpenRegion p B a : Set unitDisc) = B)
    (e : OpenPartialHomeomorph B ℂ)
    (he : ∀ x : liftedOpenRegion p B a,
      e ⟨p.projection x, connectedComponentIn_subset
        (p.projection ⁻¹' (B : Set M)) a x.property⟩ =
        translationExp t (q x - (⟨0, l⟩ : ℂ))) :
    ∀ x : B, ‖e x‖ = Real.exp (-(2 * Real.pi / t) * (u x - l)) := by
  intro x
  have hx : (x : M) ∈ p.projection '' (liftedOpenRegion p B a : Set unitDisc) := by
    rw [honto]
    exact x.property
  obtain ⟨w, hw, hproj⟩ := hx
  let wB : B := ⟨p.projection w, connectedComponentIn_subset _ a hw⟩
  have hwB : wB = x := Subtype.ext hproj
  have hexp : e x = translationExp t (q w - (⟨0, l⟩ : ℂ)) := by
    rw [← hwB]
    exact he ⟨w, hw⟩
  rw [hexp, norm_translationExp]
  congr 1
  rw [Complex.sub_im]
  change -(2 * Real.pi / t) * ((q w).im - l) = _
  rw [← hu w, hproj]

end MCWDClassification
