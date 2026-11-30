module
public import MCWDClassification.PreferredLimitFactorisation

@[expose] public section
open Set Function AreaDeficit.Surfaces
open scoped Manifold
noncomputable section
namespace MCWDClassification.PreferredDiscLift
variable {F : HyperbolicSystem} {z : F.U 0} (L : PreferredDiscLift F z)
variable (ψ : ∀ n, discDeckGroup (L.cover n) →* discDeckGroup (L.cover (n + 1)))
variable (hψ : ∀ n γ x, (ψ n γ).val.val (L.map n x) = L.map n (γ.val.val x))

include hψ

/-- Propagated deck maps at zero, using the preferred pointed lifts. -/
theorem deck_iterate_apply_zero (k n : ℕ) (γ : discDeckGroup (L.cover k)) :
    (deckHomIterate F L.cover ψ k n γ).val.val discZero =
      liftedDiscIterate L.map k n (γ.val.val discZero) := by
  simpa only [(L.pointed_lifted_iterate k n).2] using
    deckHomIterate_intertwines F L.cover L.map ψ hψ k n γ discZero

/-- Splitting finite deck propagation into successive tails. The equality
is stated in Aut(D), avoiding dependent indexing casts in later limits. -/
theorem deck_iterate_add (k n m : ℕ) (γ : discDeckGroup (L.cover k)) :
    (deckHomIterate F L.cover ψ k (n + m) γ).val =
      (deckHomIterate F L.cover ψ (k + n) m
        (deckHomIterate F L.cover ψ k n γ)).val := by
  let δ := deckHomIterate F L.cover ψ (k + n) m (deckHomIterate F L.cover ψ k n γ)
  have hδ : δ.val ∈ discDeckGroup (L.cover (k + (n + m))) := by
    have heq := congrArg (fun i => discDeckGroup (L.cover i)) (Nat.add_assoc k n m)
    exact (congrArg (fun H : Subgroup DiscAut => δ.val ∈ H) heq).mp δ.property
  have he : deckHomIterate F L.cover ψ k (n + m) γ = ⟨δ.val, hδ⟩ := by
    apply discDeckGroup_eval_injective (L.cover (k + (n + m))) discZero
    change (deckHomIterate F L.cover ψ k (n + m) γ).val.val discZero = δ.val.val discZero
    rw [L.deck_iterate_apply_zero ψ hψ]
    dsimp [δ]
    rw [L.deck_iterate_apply_zero ψ hψ, L.deck_iterate_apply_zero ψ hψ,
      liftedDiscIterate_add]
    rfl
  exact congrArg Subtype.val he

end MCWDClassification.PreferredDiscLift


