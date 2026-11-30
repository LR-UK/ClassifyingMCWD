module
public import MCWDClassification.DeckIterateComposition
public import MCWDClassification.PreferredDeckTailConvergence

@[expose] public section
open Set Function Filter AreaDeficit.Surfaces
open scoped Topology Manifold
noncomputable section
namespace MCWDClassification.PreferredDiscLift

/-- A convergent propagated subsequence has the same limit after arbitrary
further propagation; this is the tail comparison in the Cauchy argument. -/
theorem deck_iterates_further_tendsto
    {F : HyperbolicSystem} {z : F.U 0} (L : PreferredDiscLift F z)
    (hs : Summable (fun i => 1 - F.distortion i z))
    (ψ : ∀ n, discDeckGroup (L.cover n) →* discDeckGroup (L.cover (n + 1)))
    (hψ : ∀ n γ x, (ψ n γ).val.val (L.map n x) = L.map n (γ.val.val x))
    (k : ℕ) (γ : discDeckGroup (L.cover k))
    (s t : ℕ → ℕ) (hsTop : Tendsto s atTop atTop) (hst : ∀ j, s j ≤ t j)
    (E : DiscAut)
    (he : Tendsto (fun j => (deckHomIterate F L.cover ψ k (s j) γ).val) atTop (𝓝 E)) :
    Tendsto (fun j => (deckHomIterate F L.cover ψ k (t j) γ).val) atTop (𝓝 E) := by
  have hstart : Tendsto (fun j => k + s j) atTop atTop :=
    tendsto_atTop_mono (fun j => Nat.le_add_left (s j) k) hsTop
  have ht := L.selected_deck_iterates_tendsto hs ψ hψ
    (fun j => k + s j) (fun j => t j - s j) hstart
    (fun j => deckHomIterate F L.cover ψ k (s j) γ) E he
  apply ht.congr'
  filter_upwards [] with j
  exact (L.deck_iterate_add ψ hψ k (s j) (t j - s j) γ).symm.trans
    (congrArg (fun r => (deckHomIterate F L.cover ψ k r γ).val) (Nat.add_sub_of_le (hst j)))
end MCWDClassification.PreferredDiscLift



