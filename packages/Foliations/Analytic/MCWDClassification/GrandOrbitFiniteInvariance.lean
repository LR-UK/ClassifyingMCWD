module
public import MCWDClassification.GrandOrbitFiniteIdentity
public import MCWDClassification.GrandOrbitClosureTransfer
public import MCWDClassification.LimitDeckCompatibility
public import MCWDClassification.DiscNonconstantComposition

@[expose] public section
open Set Function Filter AreaDeficit.Surfaces
open scoped Topology Manifold
noncomputable section
namespace MCWDClassification.PreferredDiscLift

/-- The finite union-of-images orbit preimage is invariant under the
initial deck group, by compatibility of the limit homomorphisms. -/
theorem finite_limit_orbit_deckInvariant
    {F : HyperbolicSystem} {z : F.U 0} (L : PreferredDiscLift F z)
    (G : ℕ → unitDisc → unitDisc)
    (ψ : ∀ n, discDeckGroup (L.cover n) →* discDeckGroup (L.cover (n + 1)))
    (H : ClosedSubgroup DiscAut) (Ψ : ∀ n, discDeckGroup (L.cover n) →* H)
    (hc : ∀ n γ, (Ψ n γ).val = (Ψ (n + 1) (ψ n γ)).val)
    (hΨ : ∀ n γ u, G n (γ.val.val u) = (Ψ n γ).val.val (G n u))
    (a : unitDisc) :
    DeckInvariant (L.cover 0) ((G 0) ⁻¹'
      {v | ∃ k : ℕ, ∃ γ : discDeckGroup (L.cover k), (Ψ k γ).val.val (G 0 a) = v}) := by
  have hm := L.limit_deck_ranges_monotone ψ
    (fun n => H.toSubgroup.subtype.comp (Ψ n)) hc
  intro η u hu
  obtain ⟨k, γ, hγ⟩ := hu
  have hmem : (Ψ 0 η).val ∈ (H.toSubgroup.subtype.comp (Ψ k)).range :=
    hm (Nat.zero_le k) ⟨η, rfl⟩
  obtain ⟨δ, hδ⟩ := hmem
  refine ⟨k, δ * γ, ?_⟩
  rw [hΨ 0 η u, ← hγ, map_mul]
  change (Ψ k δ).val.val ((Ψ k γ).val.val (G 0 a)) =
    (Ψ 0 η).val.val ((Ψ k γ).val.val (G 0 a))
  exact congrArg (fun e : DiscAut => e.val ((Ψ k γ).val.val (G 0 a))) hδ

end MCWDClassification.PreferredDiscLift
