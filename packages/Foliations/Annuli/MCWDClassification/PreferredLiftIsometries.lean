module
public import MCWDClassification.PreferredLiftData
public import MCWDClassification.DiscSchwarzRigidity
public import MCWDClassification.DeckHomIndex

@[expose] public section
open Set Function
open scoped Manifold
noncomputable section
namespace MCWDClassification
open AreaDeficit.Surfaces
namespace PreferredDiscLift

/-- The Schwarz--Pick equality case gives an actual disc homeomorphism. -/
theorem exists_homeomorph_of_distortion_eq_one
    {F : HyperbolicSystem} {z : F.U 0} (L : PreferredDiscLift F z)
    (n : ℕ) (hn : F.distortion n z = 1) :
    ∃ e : unitDisc ≃ₜ unitDisc, L.map n = e := by
  obtain ⟨e, he, _⟩ := unitDisc_homeomorph_of_deriv_norm_one
    (L.holomorphic n) (L.map_zero n) ((L.derivative_norm n).trans hn)
  exact ⟨e, he⟩

/-- The preferred-lift maps are eventually bijective in the infinitesimally
 eventually isometric case. This uses only the checked Schwarz--Pick theorem. -/
theorem eventually_bijective_of_infinitesimallyEventuallyIsometric
    {F : HyperbolicSystem} {z : F.U 0} (L : PreferredDiscLift F z)
    (hF : F.InfinitesimallyEventuallyIsometric) :
    ∃ N : ℕ, ∀ n ≥ N, Bijective (L.map n) := by
  obtain ⟨N, hN⟩ := hF
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨e, he⟩ := L.exists_homeomorph_of_distortion_eq_one n (hN n hn z)
  rw [he]
  exact e.bijective

/-- Consequently the successive intertwined deck homomorphisms are eventually
faithful. Existence of these homomorphisms was checked separately. -/
theorem eventually_deck_hom_injective
    {F : HyperbolicSystem} {z : F.U 0} (L : PreferredDiscLift F z)
    (hF : F.InfinitesimallyEventuallyIsometric)
    (Φ : ∀ n, discDeckGroup (L.cover n) →* discDeckGroup (L.cover (n + 1)))
    (hΦ : ∀ n γ u, (Φ n γ).val.val (L.map n u) = L.map n (γ.val.val u)) :
    ∃ N : ℕ, ∀ n ≥ N, Injective (Φ n) := by
  obtain ⟨N, hN⟩ := L.eventually_bijective_of_infinitesimallyEventuallyIsometric hF
  exact ⟨N, fun n hn => intertwined_deck_hom_injective (L.cover n) (L.cover (n + 1))
    (L.map n) (hN n hn).1 (Φ n) (hΦ n)⟩

end PreferredDiscLift
end MCWDClassification
