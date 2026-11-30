module
public import MCWDClassification.DiscAutomorphismActionCompactness
public import MCWDClassification.DiscPreferredLimitSequence

@[expose] public section
open Set Function Filter AreaDeficit.Surfaces
open scoped Topology Manifold
noncomputable section
namespace MCWDClassification

/-- Passing to the limit in the deck intertwining relation, using joint
continuity of the disc-automorphism action. -/
theorem discAut_limit_intertwines
    (g : ℕ → unitDisc → unitDisc) (G : unitDisc → unitDisc)
    (hg : ∀ x, Tendsto (fun n => g n x) atTop (𝓝 (G x)))
    (γ : DiscAut) (e : ℕ → DiscAut) (E : DiscAut)
    (he : Tendsto e atTop (𝓝 E))
    (hinter : ∀ n x, (e n).val (g n x) = g n (γ.val x)) :
    ∀ x, E.val (G x) = G (γ.val x) := by
  intro x
  have ht := continuous_discAut_apply.continuousAt.tendsto.comp
    (he.prodMk_nhds (hg x))
  apply tendsto_nhds_unique ht
  exact (hg (γ.val x)).congr' (Eventually.of_forall fun n => (hinter n x).symm)

/-- The propagated deck maps have a convergent subsequence: their images
of zero converge to the limit map's value at the original deck image. -/
theorem PreferredDiscLift.deck_iterates_subsequence
    {F : HyperbolicSystem} {z : F.U 0} (L : PreferredDiscLift F z)
    (ψ : ∀ n, discDeckGroup (L.cover n) →* discDeckGroup (L.cover (n + 1)))
    (hψ : ∀ n γ x, (ψ n γ).val.val (L.map n x) = L.map n (γ.val.val x))
    (k : ℕ) (γ : discDeckGroup (L.cover k)) (G : unitDisc → unitDisc)
    (hG : TendstoLocallyUniformly (fun n => liftedDiscIterate L.map k n) G atTop) :
    ∃ E : DiscAut, ∃ s : ℕ → ℕ, StrictMono s ∧
      Tendsto (fun j => (deckHomIterate F L.cover ψ k (s j) γ).val) atTop (𝓝 E) ∧
      ∀ x, E.val (G x) = G (γ.val.val x) := by
  let e : ℕ → DiscAut := fun n => (deckHomIterate F L.cover ψ k n γ).val
  have hp (x : unitDisc) : Tendsto (fun n => liftedDiscIterate L.map k n x)
      atTop (𝓝 (G x)) :=
    (tendstoLocallyUniformlyOn_univ.mpr hG).tendsto_at (mem_univ x)
  have hinter (n : ℕ) (x : unitDisc) :
      (e n).val (liftedDiscIterate L.map k n x) =
        liftedDiscIterate L.map k n (γ.val.val x) :=
    deckHomIterate_intertwines F L.cover L.map ψ hψ k n γ x
  have hz : Tendsto (fun n => (e n).val discZero) atTop (𝓝 (G (γ.val.val discZero))) := by
    apply (hp (γ.val.val discZero)).congr'
    filter_upwards [] with n
    simpa only [(L.pointed_lifted_iterate k n).2] using (hinter n discZero).symm
  obtain ⟨E, s, hs, he⟩ := discAut_tendsto_subseq_of_moving_point_images e
    (fun _ => discZero) discZero (G (γ.val.val discZero)) tendsto_const_nhds hz
  refine ⟨E, s, hs, he, ?_⟩
  exact discAut_limit_intertwines (fun j => liftedDiscIterate L.map k (s j)) G
    (fun x => (hp x).comp hs.tendsto_atTop) γ.val (e ∘ s) E he
    (fun j x => hinter (s j) x)

end MCWDClassification
