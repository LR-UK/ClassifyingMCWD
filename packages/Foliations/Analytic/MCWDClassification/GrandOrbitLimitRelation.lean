module
public import MCWDClassification.GrandOrbits

@[expose] public section
open Set Function AreaDeficit.Surfaces
noncomputable section
namespace MCWDClassification.PreferredDiscLift

/-- Successive limit-map factorisations give the finite-time factorisation
used in the grand-orbit proof. -/
theorem limit_factor_through_iterate
    {F : HyperbolicSystem} {z : F.U 0} (L : PreferredDiscLift F z)
    (G : ℕ → unitDisc → unitDisc)
    (hG : ∀ k u, G k u = G (k + 1) (L.map k u))
    (k n : ℕ) (u : unitDisc) :
    G k u = G (k + n) (liftedDiscIterate L.map k n u) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [ih, hG (k + n)]
    rfl

/-- The forward inclusion in the author's revised grand-orbit identity:
eventual coincidence gives equality under a finite-stage limit deck map. -/
theorem grandOrbit_implies_limit_deck_relation
    {F : HyperbolicSystem} {z : F.U 0} (L : PreferredDiscLift F z)
    (G : ℕ → unitDisc → unitDisc)
    (hG : ∀ k u, G k u = G (k + 1) (L.map k u))
    (H : ClosedSubgroup DiscAut) (Ψ : ∀ k, discDeckGroup (L.cover k) →* H)
    (hΨ : ∀ k γ u, G k (γ.val.val u) = (Ψ k γ).val.val (G k u))
    (a b : unitDisc)
    (hb : (L.cover 0).projection b ∈ F.grandOrbit ((L.cover 0).projection a)) :
    ∃ k : ℕ, ∃ γ : discDeckGroup (L.cover k),
      G 0 a = (Ψ k γ).val.val (G 0 b) := by
  obtain ⟨k, γ, hγ⟩ := (L.mem_grandOrbit_iff_deck a b).mp hb
  refine ⟨k, γ, ?_⟩
  have ha := L.limit_factor_through_iterate G hG 0 k a
  have hb' := L.limit_factor_through_iterate G hG 0 k b
  simp only [Nat.zero_add] at ha hb'
  rw [ha, hb', hγ, hΨ]

end MCWDClassification.PreferredDiscLift
