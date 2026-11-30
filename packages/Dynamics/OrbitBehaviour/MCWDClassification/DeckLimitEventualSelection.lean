module
public import MCWDClassification.PreferredLimitDeckHomomorphisms

@[expose] public section
open Set Function Filter AreaDeficit.Surfaces
open scoped Topology Manifold
noncomputable section
namespace MCWDClassification.PreferredDiscLift

/-- A limit of deck propagation from a fixed starting time is approximated
by deck maps indexed by absolute time. This is the range-point step in
the lower geometric-limit clause of Lemma 4.3. -/
theorem deck_limit_eventual_selection
    {F : HyperbolicSystem} {z : F.U 0} (L : PreferredDiscLift F z)
    (ψ : ∀ n, discDeckGroup (L.cover n) →* discDeckGroup (L.cover (n + 1)))
    (k : ℕ) (γ : discDeckGroup (L.cover k)) (E : DiscAut)
    (he : Tendsto (fun n => (deckHomIterate F L.cover ψ k n γ).val) atTop (𝓝 E)) :
    ∃ x : ℕ → DiscAut, (∀ᶠ n in atTop, x n ∈ discDeckGroup (L.cover n)) ∧
      Tendsto x atTop (𝓝 E) := by
  let x : ℕ → DiscAut := fun n => (deckHomIterate F L.cover ψ k (n - k) γ).val
  refine ⟨x, ?_, he.comp ?_⟩
  · filter_upwards [eventually_ge_atTop k] with n hn
    have h := (deckHomIterate F L.cover ψ k (n - k) γ).property
    have ht : k + (n - k) = n := Nat.add_sub_of_le hn
    exact (congrArg (fun i => x n ∈ discDeckGroup (L.cover i)) ht).mp h
  · refine tendsto_atTop.2 fun b => ?_
    filter_upwards [eventually_ge_atTop (b + k)] with n hn
    exact (Nat.le_sub_iff_add_le (le_trans (Nat.le_add_left k b) hn)).2 hn

end MCWDClassification.PreferredDiscLift
