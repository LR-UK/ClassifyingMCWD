module
public import MCWDClassification.SurfaceHarmonicPullback
public import MCWDClassification.HarmonicAffineFromLeaves
public import MCWDClassification.HarmonicSequenceAffineEquivalence

@[expose] public section
open Set Function Metric InnerProductSpace AreaDeficit.Surfaces
open scoped Manifold
noncomputable section
namespace MCWDClassification

/-- Continuous pullback sends each connected level component within the
source domain into a connected level component of the surface function. -/
theorem mapsTo_levelComponent_of_continuousOn
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : X → Y) (U : Set X) (hf : ContinuousOn f U) (u : Y → ℝ)
    {x : X} (hx : x ∈ U) :
    MapsTo f (connectedComponentIn ({w | (u ∘ f) w = (u ∘ f) x} ∩ U) x)
      (levelComponent u (f x)) := by
  intro y hy
  have hc : ContinuousOn f ({w | (u ∘ f) w = (u ∘ f) x} ∩ U) :=
    hf.mono inter_subset_right
  have hm := hc.mapsTo_connectedComponentIn (show x ∈ {w | (u ∘ f) w = (u ∘ f) x} ∩ U from ⟨rfl, hx⟩) hy
  apply connectedComponentIn_mono (f x) (F := f '' ({w | (u ∘ f) w = (u ∘ f) x} ∩ U))
    (G := {w | u w = u (f x)}) ?_ hm
  rintro w ⟨t, ht, rfl⟩
  exact ht.1

/-- Surface affine uniqueness from constancy on connected leaves. The
plane proof follows the manuscript's regular-point factorisation and
continuation; covering surjectivity descends its affine coefficients. -/
theorem affine_relation_of_surface_harmonic_leaves
    {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ) 1 M]
    (p : DiscCover M) (u v : M → ℝ)
    (hu : RiemannDynamics.MHarmonicOn u univ)
    (hv : RiemannDynamics.MHarmonicOn v univ)
    (hnon : ∃ x y : M, u x ≠ u y)
    (hleaf : ∀ x y : M, y ∈ levelComponent u x → v y = v x) :
    ∃ a b : ℝ, ∀ y, v y = a * u y + b := by
  let f := discMapExtension p.projection
  have hf : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f (ball (0 : ℂ) 1) :=
    discMapExtension_mdifferentiableOn p.projection p.holomorphic
  have hun := harmonicOnNhd_comp_surface_harmonic u hu f _ isOpen_ball hf
  have hvn := harmonicOnNhd_comp_surface_harmonic v hv f _ isOpen_ball hf
  have hnc : ∃ x ∈ ball (0 : ℂ) 1, ∃ y ∈ ball (0 : ℂ) 1,
      (u ∘ f) x ≠ (u ∘ f) y := by
    obtain ⟨x, y, hxy⟩ := hnon
    obtain ⟨a, ha⟩ := p.surjective x
    obtain ⟨b, hb⟩ := p.surjective y
    refine ⟨a, a.property, b, b.property, ?_⟩
    simpa [f, comp_apply, ha, hb] using hxy
  obtain ⟨a, b, hab⟩ := affine_relation_of_nonconstant_harmonic_leaves
    (u ∘ f) (v ∘ f) (ball (0 : ℂ) 1) isOpen_ball
    (convex_ball (0 : ℂ) 1).isPreconnected hun hvn hnc (by
      intro x hx y hy
      exact hleaf (f x) (f y) (mapsTo_levelComponent_of_continuousOn f _ hf.continuousOn u hx hy))
  refine ⟨a, b, ?_⟩
  intro y
  obtain ⟨x, rfl⟩ := p.surjective y
  simpa [f, comp_apply] using hab x.property

/-- Equal connected harmonic leaves on a connected surface are equivalent
to a nonconstant affine relation. -/
theorem surface_harmonic_leaves_iff_nonzero_affine
    {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ) 1 M]
    [ConnectedSpace M] (p : DiscCover M) (u v : M → ℝ)
    (hu : RiemannDynamics.MHarmonicOn u univ)
    (hv : RiemannDynamics.MHarmonicOn v univ)
    (hnon : ∃ x y : M, u x ≠ u y) :
    (∀ x, levelComponent u x = levelComponent v x) ↔
      ∃ a b : ℝ, a ≠ 0 ∧ ∀ x, v x = a * u x + b := by
  constructor
  · intro hl
    obtain ⟨a, b, hab⟩ := affine_relation_of_surface_harmonic_leaves p u v hu hv hnon (by
      intro x y hy
      rw [hl x] at hy
      exact levelComponent_subset v x hy)
    refine ⟨a, b, ?_, hab⟩
    intro ha
    have hconst : ∀ w, v w = b := by simpa only [ha, zero_mul, zero_add] using hab
    obtain ⟨x, y, hxy⟩ := hnon
    have hsub : (univ : Set M) ⊆ {w | v w = v x} :=
      fun w _ => (hconst w).trans (hconst x).symm
    have hm : y ∈ levelComponent v x :=
      isPreconnected_univ.subset_connectedComponentIn (mem_univ x) hsub (mem_univ y)
    rw [← hl x] at hm
    exact hxy (levelComponent_subset u x hm).symm
  · rintro ⟨a, b, ha, hab⟩ x
    exact levelComponent_eq_of_nonzero_affine u v a b ha hab x
/-- Sequence uniqueness from connected harmonic leaves, with one common
nonconstant affine map forced by the two recursion identities. -/
theorem harmonic_sequence_leaves_iff_common_nonzero_affine
    (F : HyperbolicSystem) (p : ∀ n, DiscCover (F.U n))
    (u v : ∀ n, F.U n → ℝ)
    (hu : ∀ n, RiemannDynamics.MHarmonicOn (u n) univ)
    (hv : ∀ n, RiemannDynamics.MHarmonicOn (v n) univ)
    (hn : ∀ n, ∃ x y, u n x ≠ u n y)
    (hur : ∀ n x, u n x = u (n + 1) (F.map n x))
    (hvr : ∀ n x, v n x = v (n + 1) (F.map n x)) :
    (∀ n x, levelComponent (u n) x = levelComponent (v n) x) ↔
      ∃ a b : ℝ, a ≠ 0 ∧ ∀ n x, v n x = a * u n x + b := by
  constructor
  · intro hl
    have hex : ∀ n, ∃ a b : ℝ, a ≠ 0 ∧ ∀ x, v n x = a * u n x + b :=
      fun n => (surface_harmonic_leaves_iff_nonzero_affine
        (p n) (u n) (v n) (hu n) (hv n) (hn n)).mp (hl n)
    choose a b ha hab using hex
    have hc := affine_sequence_coefficients_constant F.U F.map u v a b hn hur hvr hab
    refine ⟨a 0, b 0, ha 0, ?_⟩
    intro n x
    simpa only [(hc n).1, (hc n).2] using hab n x
  · rintro ⟨a, b, ha, hab⟩ n x
    exact levelComponent_eq_of_nonzero_affine (u n) (v n) a b ha (hab n) x
end MCWDClassification


