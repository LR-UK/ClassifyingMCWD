module
public import MCWDClassification.DeckFurtherPropagation
public import MCWDClassification.DeckLimitIntertwining

@[expose] public section
open Set Function Filter AreaDeficit.Surfaces
open scoped Topology Manifold
noncomputable section
namespace MCWDClassification.PreferredDiscLift

/-- The propagated deck sequence from a fixed starting time converges.
Comparing two subsequences at a common later time supplies the Cauchy
argument of Lemma 4.3, with compactness providing a limit in Aut(D). -/
theorem deck_iterates_tendsto
    {F : HyperbolicSystem} {z : F.U 0} (L : PreferredDiscLift F z)
    (hs : Summable (fun i => 1 - F.distortion i z))
    (ψ : ∀ n, discDeckGroup (L.cover n) →* discDeckGroup (L.cover (n + 1)))
    (hψ : ∀ n γ x, (ψ n γ).val.val (L.map n x) = L.map n (γ.val.val x))
    (k : ℕ) (γ : discDeckGroup (L.cover k)) (G : unitDisc → unitDisc)
    (hG : TendstoLocallyUniformly (fun n => liftedDiscIterate L.map k n) G atTop) :
    ∃ E : DiscAut, Tendsto (fun n => (deckHomIterate F L.cover ψ k n γ).val) atTop (𝓝 E) ∧
      ∀ x, E.val (G x) = G (γ.val.val x) := by
  obtain ⟨E, s, hsmono, he, hinter⟩ := L.deck_iterates_subsequence ψ hψ k γ G hG
  refine ⟨E, ?_, hinter⟩
  rw [Filter.tendsto_def]
  intro S hS
  by_contra hnot
  obtain ⟨t, ht, hbad⟩ := extraction_of_frequently_atTop (not_eventually.mp hnot)
  have hzero : Tendsto (fun n => (deckHomIterate F L.cover ψ k n γ).val.val discZero)
      atTop (𝓝 (G (γ.val.val discZero))) := by
    have hp := (tendstoLocallyUniformlyOn_univ.mpr hG).tendsto_at (mem_univ (γ.val.val discZero))
    simpa only [L.deck_iterate_apply_zero ψ hψ] using hp
  obtain ⟨B, u, hu, hb⟩ := discAut_tendsto_subseq_of_moving_point_images
    (fun n => (deckHomIterate F L.cover ψ k (t n) γ).val)
    (fun _ => discZero) discZero (G (γ.val.val discZero))
    tendsto_const_nhds (hzero.comp ht.tendsto_atTop)
  let r : ℕ → ℕ := fun j => max (s j) (t (u j))
  have hrE := L.deck_iterates_further_tendsto hs ψ hψ k γ s r
    hsmono.tendsto_atTop (fun j => le_max_left _ _) E he
  have hrB := L.deck_iterates_further_tendsto hs ψ hψ k γ (t ∘ u) r
    (ht.comp hu).tendsto_atTop (fun j => le_max_right _ _) B hb
  have hEB : E = B := tendsto_nhds_unique hrE hrB
  rw [← hEB] at hb
  obtain ⟨j, hj⟩ := (hb.eventually hS).exists
  exact hbad (u j) hj

end MCWDClassification.PreferredDiscLift
