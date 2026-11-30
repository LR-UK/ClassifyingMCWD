module
public import MCWDClassification.GrandOrbitLiftCancellation

@[expose] public section
open Set Function Filter AreaDeficit.Surfaces
open scoped Topology Manifold
noncomputable section
namespace MCWDClassification.PreferredDiscLift

/-- Compatibility of the limit homomorphisms persists through every finite
propagation of a deck transformation. -/
theorem limit_deck_compatible_iterate
    {F : HyperbolicSystem} {z : F.U 0} (L : PreferredDiscLift F z)
    (ψ : ∀ n, discDeckGroup (L.cover n) →* discDeckGroup (L.cover (n + 1)))
    (Ψ : ∀ n, discDeckGroup (L.cover n) →* DiscAut)
    (hc : ∀ n γ, Ψ n γ = Ψ (n + 1) (ψ n γ))
    (k m : ℕ) (γ : discDeckGroup (L.cover k)) :
    Ψ k γ = Ψ (k + m) (deckHomIterate F L.cover ψ k m γ) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    exact ih.trans (hc (k + m) (deckHomIterate F L.cover ψ k m γ))

/--Source: source/MCWD.pdf.                      
                                                                             
                                                                -/
theorem limit_deck_relation_implies_grandOrbit
    {F : HyperbolicSystem} {z : F.U 0} (L : PreferredDiscLift F z)
    (G : ℕ → unitDisc → unitDisc)
    (hG : ∀ n, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (G n))
    (hlim : TendstoLocallyUniformly G id atTop)
    (hfac : ∀ n u, G n u = G (n + 1) (L.map n u))
    (ψ : ∀ n, discDeckGroup (L.cover n) →* discDeckGroup (L.cover (n + 1)))
    (Ψ : ∀ n, discDeckGroup (L.cover n) →* DiscAut)
    (hc : ∀ n γ, Ψ n γ = Ψ (n + 1) (ψ n γ))
    (hΨ : ∀ n γ u, G n (γ.val.val u) = (Ψ n γ).val (G n u))
    (ht : ∀ n γ, Tendsto (fun m => (deckHomIterate F L.cover ψ n m γ).val)
      atTop (𝓝 (Ψ n γ)))
    (a b : unitDisc) (k : ℕ) (γ : discDeckGroup (L.cover k))
    (hab : G 0 a = (Ψ k γ).val (G 0 b)) :
    (L.cover 0).projection b ∈ F.grandOrbit ((L.cover 0).projection a) := by
  let e : ℕ → DiscAut := fun n => (deckHomIterate F L.cover ψ k (n - k) γ).val
  have he : Tendsto e atTop (𝓝 (Ψ k γ)) := by
    apply (ht k γ).comp
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [eventually_ge_atTop (b + k)] with n hn
    exact (Nat.le_sub_iff_add_le (le_trans (Nat.le_add_left k b) hn)).2 hn
  have hdeck : ∀ᶠ n in atTop, e n ∈ discDeckGroup (L.cover n) := by
    filter_upwards [eventually_ge_atTop k] with n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
    dsimp only [e]
    rw [Nat.add_sub_cancel_left]
    exact (deckHomIterate F L.cover ψ k m γ).property
  apply L.grandOrbit_of_convergent_deck_equal_limit_images G hG hlim e (Ψ k γ) he hdeck a b
  filter_upwards [eventually_ge_atTop k] with n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  have hcomp := L.limit_deck_compatible_iterate ψ Ψ hc k m γ
  have ha := L.limit_factor_through_iterate G hfac 0 (k + m) a
  have hb := L.limit_factor_through_iterate G hfac 0 (k + m) b
  simp only [Nat.zero_add] at ha hb
  change G (k + m) ((deckHomIterate F L.cover ψ k (k + m - k) γ).val.val
    (liftedDiscIterate L.map 0 (k + m) b)) = _
  rw [Nat.add_sub_cancel_left, hΨ, ← hcomp, ← hb, ← ha]
  exact hab.symm

end MCWDClassification.PreferredDiscLift

