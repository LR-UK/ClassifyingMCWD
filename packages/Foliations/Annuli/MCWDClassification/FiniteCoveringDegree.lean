module
public import MCWDClassification.CoverFibreIndex
public import MCWDClassification.EventualDeckIndex
public import MCWDClassification.EventualCoverings

@[expose] public section
open Set Function
open scoped Manifold
noncomputable section
namespace MCWDClassification
open AreaDeficit.Surfaces

/-- Finite image index implies finite fibres, with no normality hypothesis. -/
theorem finite_fibre_of_deck_image_finiteIndex
    {M N : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ) 1 M]
    [TopologicalSpace N] [ChartedSpace ℂ N] [IsManifold 𝓘(ℂ) 1 N]
    (p : DiscCover M) (q : DiscCover N) (f : M → N)
    (e : unitDisc ≃ₜ unitDisc) (hfac : ∀ u, q.projection (e u) = f (p.projection u))
    (Φ : discDeckGroup p →* discDeckGroup q)
    (hΦ : ∀ γ u, (Φ γ).val.val (e u) = e (γ.val.val u))
    [Φ.range.FiniteIndex] (y : N) : Finite {x : M // f x = y} := by
  obtain ⟨a, rfl⟩ := q.surjective y
  exact Finite.of_equiv (discDeckGroup q ⧸ Φ.range)
    (coverFibreQuotientEquiv p q f e hfac Φ hΦ a)

/-- The finite-degree part of Corollary 4.4 at line 798, conditional on the
explicit eventual integer deck-group conclusion from the preceding step.
The surface double-connectivity conclusion is not asserted here. -/
theorem eventually_finite_covering_of_integer_deck_groups
    (F : HyperbolicSystem) (z : F.U 0) (L : PreferredDiscLift F z)
    (hF : F.InfinitesimallyEventuallyIsometric)
    (Φ : ∀ n, discDeckGroup (L.cover n) →* discDeckGroup (L.cover (n + 1)))
    (hΦ : ∀ n γ u, (Φ n γ).val.val (L.map n u) = L.map n (γ.val.val u))
    (hZ : ∃ N : ℕ, ∀ n ≥ N, Nonempty (Multiplicative ℤ ≃* discDeckGroup (L.cover n))) :
    ∃ N : ℕ, ∀ n ≥ N, IsCoveringMap (F.map n) ∧ Surjective (F.map n) ∧
      ∀ y : F.U (n + 1), Finite {x : F.U n // F.map n x = y} := by
  obtain ⟨A, hA⟩ := eventually_deck_hom_range_finiteIndex F z L hF Φ hΦ hZ
  obtain ⟨B, hB⟩ := F.infinitesimallyEventuallyIsometric_iff_eventually_covering.mp hF
  obtain ⟨C, hC⟩ := hF
  refine ⟨max A (max B C), fun n hn => ?_⟩
  have ha : A ≤ n := le_trans (le_max_left A (max B C)) hn
  have hb : B ≤ n := le_trans (le_trans (le_max_left B C) (le_max_right A (max B C))) hn
  have hc : C ≤ n := le_trans (le_trans (le_max_right B C) (le_max_right A (max B C))) hn
  refine ⟨(hB n hb).1, (hB n hb).2, ?_⟩
  intro y
  let : (Φ n).range.FiniteIndex := hA n ha
  obtain ⟨e, he⟩ := L.exists_homeomorph_of_distortion_eq_one n (hC n hc z)
  have hfac (u : unitDisc) : (L.cover (n + 1)).projection (e u) =
      F.map n ((L.cover n).projection u) := by
    have h := congrFun (L.intertwines n) u
    change F.map n ((L.cover n).projection u) = (L.cover (n + 1)).projection (L.map n u) at h
    rw [he] at h
    exact h.symm
  have hdeck : ∀ γ u, (Φ n γ).val.val (e u) = e (γ.val.val u) := by
    simpa only [he] using hΦ n
  exact finite_fibre_of_deck_image_finiteIndex (L.cover n) (L.cover (n + 1))
    (F.map n) e hfac (Φ n) hdeck y

end MCWDClassification
