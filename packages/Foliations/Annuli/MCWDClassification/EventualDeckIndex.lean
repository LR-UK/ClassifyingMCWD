module
public import MCWDClassification.PreferredLiftIsometries

@[expose] public section
open Set Function
noncomputable section
namespace MCWDClassification

/-- The eventual image-index conclusion at source line 798. The integer
isomorphisms are the explicit output of the preceding deck-group step;
identification of this index with covering degree remains separate. -/
theorem eventually_deck_hom_range_finiteIndex
    (F : HyperbolicSystem) (z : F.U 0) (L : PreferredDiscLift F z)
    (hF : F.InfinitesimallyEventuallyIsometric)
    (Φ : ∀ n, discDeckGroup (L.cover n) →* discDeckGroup (L.cover (n + 1)))
    (hΦ : ∀ n γ u, (Φ n γ).val.val (L.map n u) = L.map n (γ.val.val u))
    (hZ : ∃ N : ℕ, ∀ n ≥ N, Nonempty (Multiplicative ℤ ≃* discDeckGroup (L.cover n))) :
    ∃ N : ℕ, ∀ n ≥ N, (Φ n).range.FiniteIndex := by
  obtain ⟨N, hN⟩ := L.eventually_deck_hom_injective hF Φ hΦ
  obtain ⟨M, hM⟩ := hZ
  refine ⟨max N M, fun n hn => ?_⟩
  obtain ⟨e⟩ := hM n (le_trans (le_max_right N M) hn)
  obtain ⟨e'⟩ := hM (n + 1) (le_trans (le_trans (le_max_right N M) hn) (Nat.le_succ n))
  let : Nontrivial (discDeckGroup (L.cover n)) := e.injective.nontrivial
  let : IsCyclic (discDeckGroup (L.cover (n + 1))) :=
    isCyclic_of_surjective e'.toMonoidHom e'.surjective
  exact hom_range_finiteIndex_of_injective_cyclic (Φ n)
    (hN n (le_trans (le_max_left N M) hn))

end MCWDClassification
