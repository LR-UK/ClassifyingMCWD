module
public import MCWDClassification.CoverHarmonicUniqueness

@[expose] public section
open Set Function InnerProductSpace AreaDeficit.Surfaces
open scoped Manifold
noncomputable section
namespace MCWDClassification

/--Source: source/MCWD.pdf.                            -/
theorem levels_iff_of_nonzero_affine {X : Type*} (u v : X → ℝ)
    (a b : ℝ) (ha : a ≠ 0) (h : ∀ x, v x = a * u x + b) :
    ∀ x y, u x = u y ↔ v x = v y := by
  intro x y
  rw [h x, h y, add_left_inj, mul_right_inj' ha]

/-- The corrected equivalence in the plane-domain paragraph at line 1135.
The forward proof reuses the paper's regular-point factorisation and harmonic
continuation; constant functions and the empty domain are handled separately. -/
theorem harmonic_levels_iff_nonzero_affine
    (u v : ℂ → ℝ) (U : Set ℂ) (hUo : IsOpen U) (hU : IsPreconnected U)
    (hu : HarmonicOnNhd u U) (hv : HarmonicOnNhd v U) :
    (∀ x ∈ U, ∀ y ∈ U, u x = u y ↔ v x = v y) ↔
      ∃ a b : ℝ, a ≠ 0 ∧ EqOn v (fun x => a * u x + b) U := by
  constructor
  · intro hl
    by_cases hn : ∃ x ∈ U, ∃ y ∈ U, u x ≠ u y
    · obtain ⟨a, b, hab⟩ := affine_relation_of_nonconstant_harmonic_levels
        u v U hUo hU hu hv hn (fun x hx y hy hxy => (hl x hx y hy).mp hxy)
      refine ⟨a, b, ?_, hab⟩
      intro ha
      obtain ⟨x, hx, y, hy, hxy⟩ := hn
      apply hxy
      apply (hl x hx y hy).mpr
      simp only [ha, zero_mul, zero_add] at hab
      exact (hab hx).trans ((hab hy).symm)
    · push Not at hn
      by_cases hne : U.Nonempty
      · obtain ⟨x, hx⟩ := hne
        refine ⟨1, v x - u x, one_ne_zero, ?_⟩
        intro y hy
        have huv := (hl y hy x hx).mp (hn y hy x hx)
        dsimp
        rw [huv, hn y hy x hx]
        ring
      · exact ⟨1, 0, one_ne_zero, fun x hx => False.elim (hne ⟨x, hx⟩)⟩
  · rintro ⟨a, b, ha, hab⟩ x hx y hy
    rw [hab hx, hab hy, add_left_inj, mul_right_inj' ha]

/-- The nonconstant surface version used by the harmonic sequence. -/
theorem surface_harmonic_levels_iff_nonzero_affine
    {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ) 1 M]
    (p : DiscCover M) (u v : M → ℝ)
    (hu : RiemannDynamics.MHarmonicOn u univ)
    (hv : RiemannDynamics.MHarmonicOn v univ)
    (hn : ∃ x y : M, u x ≠ u y) :
    (∀ x y, u x = u y ↔ v x = v y) ↔
      ∃ a b : ℝ, a ≠ 0 ∧ ∀ x, v x = a * u x + b := by
  constructor
  · intro hl
    obtain ⟨a, b, hab⟩ := affine_relation_of_surface_harmonic_levels p u v hu hv hn
      (fun x y hxy => (hl x y).mp hxy)
    refine ⟨a, b, ?_, hab⟩
    intro ha
    obtain ⟨x, y, hxy⟩ := hn
    apply hxy
    apply (hl x y).mpr
    simp only [ha, zero_mul, zero_add] at hab
    exact (hab x).trans ((hab y).symm)
  · rintro ⟨a, b, ha, hab⟩
    exact levels_iff_of_nonzero_affine u v a b ha hab

end MCWDClassification
