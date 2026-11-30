module
public import MCWDClassification.PreferredLiftData
public import MCWDClassification.Sections.Section02Preferred
public import MCWDClassification.DeckHomIterates

@[expose] public section
open Set Function
open scoped Manifold
noncomputable section
namespace MCWDClassification
open AreaDeficit.Surfaces

/-- Reuse the author's recursive preferred-lift construction, rather than
 assume a lift in the data for a hyperbolic system. -/
theorem nonempty_preferredDiscLift (F : HyperbolicSystem) (z : F.U 0) :
    Nonempty (PreferredDiscLift F z) := by
  obtain ⟨p, g, h⟩ := lemma_2_6 F z
  refine ⟨⟨p, g, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  all_goals
    intro n
    rcases h n with ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
    assumption

namespace PreferredDiscLift
variable {F : HyperbolicSystem} {z : F.U 0} (L : PreferredDiscLift F z)

/-- Every finite preferred-lift iterate fixes the origin. -/
theorem iterate_zero (k n : ℕ) : liftedDiscIterate L.map k n discZero = discZero := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change L.map (k + n) (liftedDiscIterate L.map k n discZero) = discZero
    rw [ih, L.map_zero]

/-- The chosen preferred lift has the successive deck homomorphisms used in 4.3. -/
theorem exists_deck_homs :
    ∃ ψ : ∀ n, discDeckGroup (L.cover n) →* discDeckGroup (L.cover (n + 1)),
      ∀ n γ u, (ψ n γ).val.val (L.map n u) = L.map n (γ.val.val u) :=
  exists_system_deck_homs F L.cover L.map (fun n => (L.holomorphic n).continuous)
    L.intertwines

/-- Compatibility with the already defined non-autonomous surface iterates. -/
theorem iterate_projects (k n : ℕ) (u : unitDisc) :
    (L.cover (k + n)).projection (liftedDiscIterate L.map k n u) =
      F.iterate k n ((L.cover k).projection u) :=
  liftedDiscIterate_projects F L.cover L.map L.intertwines k n u

end PreferredDiscLift
end MCWDClassification
