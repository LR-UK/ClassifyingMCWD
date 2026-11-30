module
public import MCWDClassification.DeckIterateComposition
public import MCWDClassification.DiscAutomorphismTopology

@[expose] public section
open Set Function Filter AreaDeficit.Surfaces
open scoped Topology Manifold
noncomputable section
namespace MCWDClassification.PreferredDiscLift

/-- Consecutive limit homomorphisms agree after one deck propagation,
as in the increasing-union construction at original line 728. -/
theorem limit_deck_homs_compatible
    {F : HyperbolicSystem} {z : F.U 0} (L : PreferredDiscLift F z)
    (ψ : ∀ n, discDeckGroup (L.cover n) →* discDeckGroup (L.cover (n + 1)))
    (hψ : ∀ n γ x, (ψ n γ).val.val (L.map n x) = L.map n (γ.val.val x))
    (Ψ : ∀ k, discDeckGroup (L.cover k) →* DiscAut)
    (hΨ : ∀ k γ, Tendsto (fun n => (deckHomIterate F L.cover ψ k n γ).val)
      atTop (𝓝 (Ψ k γ))) :
    ∀ k γ, Ψ k γ = Ψ (k + 1) (ψ k γ) := by
  intro k γ
  have hsucc : Tendsto (fun n : ℕ => n + 1) atTop atTop :=
    (show StrictMono (fun n : ℕ => n + 1) from fun i j hij => Nat.add_lt_add_right hij 1).tendsto_atTop
  have hleft := (hΨ k γ).comp hsucc
  have hright := hΨ (k + 1) (ψ k γ)
  apply tendsto_nhds_unique hleft
  apply hright.congr'
  filter_upwards [] with n
  have he := L.deck_iterate_add ψ hψ k 1 n γ
  have hone : deckHomIterate F L.cover ψ k 1 γ = ψ k γ := rfl
  rw [hone] at he
  exact he.symm.trans (congrArg (fun r => (deckHomIterate F L.cover ψ k r γ).val)
    (Nat.add_comm 1 n))
/-- The images of the compatible limit homomorphisms are increasing. -/
theorem limit_deck_ranges_monotone
    {F : HyperbolicSystem} {z : F.U 0} (L : PreferredDiscLift F z)
    (ψ : ∀ n, discDeckGroup (L.cover n) →* discDeckGroup (L.cover (n + 1)))
    (Ψ : ∀ k, discDeckGroup (L.cover k) →* DiscAut)
    (hc : ∀ k γ, Ψ k γ = Ψ (k + 1) (ψ k γ)) :
    Monotone (fun k => (Ψ k).range) := by
  apply monotone_nat_of_le_succ
  intro k a ha
  obtain ⟨γ, rfl⟩ := ha
  exact ⟨ψ k γ, (hc k γ).symm⟩

end MCWDClassification.PreferredDiscLift

