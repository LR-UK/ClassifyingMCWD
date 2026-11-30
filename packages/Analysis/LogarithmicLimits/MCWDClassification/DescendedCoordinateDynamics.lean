module
public import MCWDClassification.PreferredLimitSequence
public import MCWDClassification.DiscLocallyUniformConvergence
public import MCWDClassification.ImaginaryCoordinateNonconstant
public import MCWDClassification.ShiftedHarmonicContraction
public import MCWDClassification.HarmonicOrbitLevels

@[expose] public section
open Set Function Filter AreaDeficit.Surfaces
open scoped Topology Manifold
namespace MCWDClassification.PreferredDiscLift

/-- The same descended coordinates used for the annular neighbourhoods
satisfy recurrence, nonconstancy, and the all-times contraction criterion. -/
theorem descended_coordinate_dynamics
    {F : HyperbolicSystem} {z : F.U 0} (P : PreferredDiscLift F z)
    (G : ℕ → unitDisc → unitDisc)
    (hG : ∀ n, TendstoLocallyUniformly (fun k => liftedDiscIterate P.map n k) (G n) atTop)
    (H : ClosedSubgroup DiscAut)
    (hg : EventuallyGeometricallyConverges
      (fun n => (discDeckGroup (P.cover n) : Set DiscAut)) (H : Set DiscAut))
    (c : unitDisc → ℂ) (hi : Injective c)
    (ht : ∀ γ : H, ∃ t : ℝ, ∀ a, c (γ.val.val a) = c a + (t : ℂ))
    (hf : ∀ t : ℝ, ∃ γ : H, ∀ a, c (γ.val.val a) = c a + (t : ℂ))
    (hhol : ∀ n, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (c ∘ G n))
    (hnon : ∀ n, ¬ ∃ v : ℂ, ∀ a, c (G n a) = v)
    (u : ∀ n, F.U n → ℝ)
    (hu : ∀ n a, u n ((P.cover n).projection a) = (c (G n a)).im) :
    (∀ n x, u n x = u (n + 1) (F.map n x)) ∧
    (∀ n, ∃ x y, u n x ≠ u n y) ∧
    (∀ k x y, u k x = u k y ↔
      Tendsto (fun j => (F.shift k).orbitDistance j x y) atTop (𝓝 0)) := by
  have hcompat : ∀ n a, G n a = G (n + 1) (P.map n a) := by
    intro n a
    apply Subtype.ext
    have h := P.limit_sequence_compatible
      (fun j => planeExtension (fun b => (G j b : ℂ)))
      (fun j => (locallyUniform_disc_iff_planeExtension _ _).mp (hG j)) n a
    simpa only [planeExtension_coe] using h
  refine ⟨descended_coordinate_recursion F z P c G u hu hcompat, ?_, ?_⟩
  · intro n
    by_contra hn
    push Not at hn
    apply nonconstant_of_cover_imaginary_descent (P.cover n) (c ∘ G n)
      (hhol n) (hnon n) (u n) (hu n)
    exact ⟨u n ((P.cover n).projection discZero), fun x => hn x _⟩
  · apply P.level_eq_iff_shifted_orbitDistance_tendsto_zero G hG H hg u
    intro n a b
    rw [hu, hu]
    exact imaginary_eq_iff_translation_orbit H c hi ht hf (G n a) (G n b)

end MCWDClassification.PreferredDiscLift
