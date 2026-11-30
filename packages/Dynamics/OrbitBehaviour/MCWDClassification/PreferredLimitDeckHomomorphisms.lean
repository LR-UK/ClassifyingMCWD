module
public import MCWDClassification.PreferredDeckLimitConvergence
public import MCWDClassification.DeckLimitHomomorphism

@[expose] public section
open Set Function Filter AreaDeficit.Surfaces
open scoped Topology Manifold
noncomputable section
namespace MCWDClassification.PreferredDiscLift

/-- The limit homomorphisms Ψ_k into Aut(D), before defining their common
closed target subgroup. Both convergence and intertwining are proved. -/
theorem exists_limit_deck_homs
    {F : HyperbolicSystem} {z : F.U 0} (L : PreferredDiscLift F z)
    (hs : Summable (fun i => 1 - F.distortion i z))
    (ψ : ∀ n, discDeckGroup (L.cover n) →* discDeckGroup (L.cover (n + 1)))
    (hψ : ∀ n γ x, (ψ n γ).val.val (L.map n x) = L.map n (γ.val.val x))
    (G : ℕ → unitDisc → unitDisc)
    (hG : ∀ k, TendstoLocallyUniformly (fun n => liftedDiscIterate L.map k n) (G k) atTop) :
    ∃ Ψ : ∀ k, discDeckGroup (L.cover k) →* DiscAut,
      (∀ k γ, Tendsto (fun n => (deckHomIterate F L.cover ψ k n γ).val)
        atTop (𝓝 (Ψ k γ))) ∧
      (∀ k γ x, (Ψ k γ).val (G k x) = G k (γ.val.val x)) := by
  choose E hE hinter using fun k γ => L.deck_iterates_tendsto hs ψ hψ k γ (G k) (hG k)
  exact ⟨fun k => deckHomLimit L ψ k (E k) (hE k), hE, hinter⟩

end MCWDClassification.PreferredDiscLift
