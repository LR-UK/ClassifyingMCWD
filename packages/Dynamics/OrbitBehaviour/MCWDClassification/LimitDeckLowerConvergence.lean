module
public import MCWDClassification.SlowDiagonalSelection
public import MCWDClassification.DeckLimitEventualSelection
public import MCWDClassification.DiscSubgroupCompactness

@[expose] public section
open Set Function Filter AreaDeficit.Surfaces
open scoped Topology Manifold
noncomputable section
namespace MCWDClassification

/-- Extend eventual selections to the closure by the slow diagonal argument. -/
theorem closure_eventual_selection {X : Type*} [MetricSpace X]
    (C : ℕ → Set X) (D : Set X)
    (hD : ∀ a ∈ D, ∃ b : ℕ → X, (∀ᶠ n in atTop, b n ∈ C n) ∧
      Tendsto b atTop (𝓝 a)) {x : X} (hx : x ∈ closure D) :
    ∃ b : ℕ → X, (∀ᶠ n in atTop, b n ∈ C n) ∧ Tendsto b atTop (𝓝 x) := by
  obtain ⟨a, ha, ht⟩ := mem_closure_iff_seq_limit.1 hx
  choose b hm hb using fun k => hD (a k) (ha k)
  obtain ⟨k, _, hmem, hlim⟩ := exists_diagonal_selection C a b x ht hb hm
  exact ⟨fun n => b (k n) n, hmem, hlim⟩

namespace PreferredDiscLift
/-- Lower geometric-limit clause of Lemma 4.3, original lines 728--739.
Each range point is a limit of propagated deck maps; a slow diagonal
choice extends this to their closure. -/
theorem limit_deck_lower_condition
    {F : HyperbolicSystem} {z : F.U 0} (L : PreferredDiscLift F z)
    (ψ : ∀ n, discDeckGroup (L.cover n) →* discDeckGroup (L.cover (n + 1)))
    (Γ : ClosedSubgroup DiscAut) (Ψ : ∀ k, discDeckGroup (L.cover k) →* Γ)
    (he : ∀ k γ, Tendsto (fun n => (deckHomIterate F L.cover ψ k n γ).val)
      atTop (𝓝 (Ψ k γ).val))
    (hclosure : (Γ : Set DiscAut) = closure (⋃ k, Set.range (fun γ => (Ψ k γ).val)))
    (A : DiscAut) (hA : A ∈ Γ) :
    ∃ x : ℕ → DiscAut, (∀ᶠ n in atTop, x n ∈ discDeckGroup (L.cover n)) ∧
      Tendsto x atTop (𝓝 A) := by
  let : MetricSpace DiscAut := TopologicalSpace.metrizableSpaceMetric DiscAut
  apply closure_eventual_selection (fun n => (discDeckGroup (L.cover n) : Set DiscAut))
    (⋃ k, Set.range (fun γ => (Ψ k γ).val)) ?_ (hclosure ▸ hA)
  intro B hB
  obtain ⟨k, γ, rfl⟩ := Set.mem_iUnion.1 hB
  exact L.deck_limit_eventual_selection ψ k γ _ (he k γ)

end PreferredDiscLift
end MCWDClassification
