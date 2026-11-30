module
public import MCWDClassification.VanishingTranslationPeriods

@[expose] public section
open Set Function Filter Metric Topology AreaDeficit.Surfaces
open scoped Manifold
noncomputable section
namespace MCWDClassification

/-- In a fixed strip translation model, nonidentity deck transformations
converging to the identity produce conformal annuli whose round moduli
tend to infinity. Periods are chosen in the same conformal coordinate. -/
theorem cyclic_strip_annuli_moduli_tendsto_atTop
    {M : ℕ → Type*} [∀ n, TopologicalSpace (M n)] [∀ n, T2Space (M n)]
    [∀ n, ChartedSpace ℂ (M n)] [∀ n, IsManifold 𝓘(ℂ) 1 (M n)]
    (p : ∀ n, DiscCover (M n))
    [∀ n, IsCyclic (discDeckGroup (p n))] [∀ n, Nontrivial (discDeckGroup (p n))]
    (H : ClosedSubgroup DiscAut) (height : ℝ) (hh : 0 < height)
    (hH : ConformallyConjugateToTranslations H (translationStrip height))
    (hsub : ∀ n, discDeckGroup (p n) ≤ H.toSubgroup)
    (γ : ∀ n, discDeckGroup (p n))
    (hγ : Tendsto (fun n => (γ n).val) atTop (𝓝 1))
    (hne : ∀ᶠ n in atTop, γ n ≠ 1) :
    ∃ (r : ℕ → ℝ) (e : ∀ n, OpenPartialHomeomorph (M n) ℂ),
      (∀ n, 0 < r n ∧ r n < 1 ∧ (e n).source = univ ∧
        (e n).target = {w : ℂ | r n < ‖w‖ ∧ ‖w‖ < 1} ∧
        MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (e n) (e n).source ∧
        MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (e n).symm (e n).target) ∧
      Tendsto (fun n => roundAnnulusModulus (r n) 1) atTop atTop := by
  obtain ⟨φ, ψ, hφ, hψ, hmφ, hmψ, hl, hr, htrans, _⟩ := hH
  have hinj : InjOn φ (ball (0 : ℂ) 1) := by
    intro a ha b hb he
    exact (hl a ha).symm.trans ((congrArg ψ he).trans (hl b hb))
  let E := translationCoordinateHomeomorph (translationStrip height) φ ψ
    hφ.continuousOn hψ.continuousOn hmφ hmψ hl hr
  have hE : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (fun z : unitDisc => (E z : ℂ)) := by
    intro x
    exact (hφ x x.property).differentiableAt.mdifferentiableAt.comp x
      (mdifferentiable_subtype_val unitDisc x)
  have hex (j : ℕ) : ∃ t : ℝ, 0 < t ∧ ∀ a b : unitDisc,
      (p j).projection a = (p j).projection b ↔
        ∃ n : ℤ, φ (b : ℂ) = φ (a : ℂ) + ((n • t : ℝ) : ℂ) := by
    obtain ⟨t, ht, hp⟩ := exists_covering_translation_period (p j) φ hinj
      (fun δ => htrans δ.val (hsub j δ.property))
    rcases lt_or_gt_of_ne ht with hn | hp'
    · refine ⟨-t, neg_pos.mpr hn, fun a b => ?_⟩
      rw [int_translation_neg_iff]
      exact hp a b
    · exact ⟨t, hp', hp⟩
  choose t ht hp using hex
  have htlim := covering_periods_tendsto_zero p φ hφ.continuousOn hinj t
    (Eventually.of_forall ht) (Eventually.of_forall hp) γ hγ hne
  have hexA (n : ℕ) := strip_quotient_conformal_coordinate_and_modulus
    (p n) height hh E hE (t n) (ht n) (hp n)
  choose r e hr0 hr1 hes het he hei hmod using hexA
  refine ⟨r, e, fun n => ⟨hr0 n, hr1 n, hes n, het n, he n, hei n⟩, ?_⟩
  have hlim := strip_quotient_modulus_tendsto_atTop height hh t (Eventually.of_forall ht) htlim
  have hsame : (fun n => roundAnnulusModulus (r n) 1) =
      (fun n => roundAnnulusModulus (Real.exp (-(2 * Real.pi / t n) * height)) 1) := by
    funext n
    rw [hmod n, roundAnnulusModulus_strip_radius height (t n) (ne_of_gt (ht n))]
  rw [hsame]
  exact hlim
end MCWDClassification
