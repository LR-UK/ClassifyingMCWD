module
public import MCWDClassification.SurfaceRegularLeafMap

@[expose] public section
open Set Function
open scoped Manifold
noncomputable section
namespace MCWDClassification
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A proper local homeomorphism from a nonempty space onto a connected
target has full image: its image is nonempty, open and closed. -/
theorem surjective_of_proper_localHomeomorph
    [Nonempty X] [PreconnectedSpace Y] (f : X → Y)
    (hp : IsProperMap f) (hl : IsLocalHomeomorph f) : Surjective f := by
  have hc : IsClopen (range f) := ⟨hp.isClosedMap.isClosed_range, hl.isOpenMap.isOpen_range⟩
  exact range_eq_univ.mp (hc.eq_univ (range_nonempty f))

/-- The fibres of a proper local homeomorphism are finite, since they
are both compact and discrete. -/
theorem finite_fibres_of_proper_localHomeomorph
    (f : X → Y) (hp : IsProperMap f) (hl : IsLocalHomeomorph f) (y : Y) :
    (f ⁻¹' {y}).Finite := by
  apply (hp.isCompact_preimage isCompact_singleton).finite
  apply (hl.isLocalHomeomorphOn.mono (subset_univ _)).isDiscrete_of_image
  apply Set.Subsingleton.isDiscrete
  rintro b ⟨x, hx, rfl⟩ c ⟨z, hz, rfl⟩
  exact (mem_singleton_iff.mp hx).trans (mem_singleton_iff.mp hz).symm

/--Source: source/MCWD.pdf.                 
                                                                         
                                     -/
theorem regular_levelLeafMap_surjective_finite
    {M N : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    [IsManifold 𝓘(ℂ) 1 M] [TopologicalSpace N] [ChartedSpace ℂ N]
    [IsManifold 𝓘(ℂ) 1 N]
    (f : M → N) (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f) (hp : IsProperMap f)
    (u : M → ℝ) (v : N → ℝ) (huc : Continuous u)
    (hrec : ∀ y, u y = v (f y)) (a : M)
    (hv : ∀ x ∈ levelComponent u a, RiemannDynamics.MHarmonicAt v (f x))
    (hu : ∀ x ∈ levelComponent u a,
      fderiv ℝ (u ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) ≠ 0) :
    Surjective (levelLeafMap f u v hf.continuous hrec a) ∧
      ∀ y, ((levelLeafMap f u v hf.continuous hrec a) ⁻¹' {y}).Finite := by
  let : Nonempty (levelComponent u a) := ⟨⟨a, mem_levelComponent u a⟩⟩
  let : PreconnectedSpace (levelComponent v (f a)) :=
    isPreconnected_iff_preconnectedSpace.mp (isConnected_levelComponent v (f a)).isPreconnected
  have hl := isLocalHomeomorph_surface_regular_levelLeafMap f hf u v hrec a hv hu
  have hproper := isProperMap_levelLeafMap f u v hp huc hrec a
  exact ⟨surjective_of_proper_localHomeomorph _ hproper hl,
    finite_fibres_of_proper_localHomeomorph _ hproper hl⟩

end MCWDClassification
