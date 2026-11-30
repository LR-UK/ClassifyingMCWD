module
public import MCWDClassification.NearIdentityIntertwiningLimits

@[expose] public section
open Set Function Filter AreaDeficit.Surfaces
open scoped Topology
noncomputable section
namespace MCWDClassification

/-- The uniform-closeness step in the deck argument, expressed along
arbitrary convergent sequences of original automorphisms. -/
theorem discAut_tendsto_of_nearIdentity_intertwining
    (g : ℕ → unitDisc → unitDisc) (hg : TendstoLocallyUniformly g id atTop)
    (γ e : ℕ → DiscAut) (A : DiscAut) (hγ : Tendsto γ atTop (𝓝 A))
    (hi : ∀ n x, (e n).val (g n x) = g n ((γ n).val x)) :
    Tendsto e atTop (𝓝 A) := by
  have hx : Tendsto (fun n => g n discZero) atTop (𝓝 discZero) := by
    simpa only [id_eq] using
      (tendstoLocallyUniformlyOn_univ.mpr hg).tendsto_at (mem_univ discZero)
  have hγ0 := (continuous_discAut_eval discZero).continuousAt.tendsto.comp hγ
  have hy : Tendsto (fun n => (e n).val (g n discZero)) atTop (𝓝 (A.val discZero)) :=
    (locallyUniform_tendsto_moving_point g id hg
      (fun n => (γ n).val discZero) (A.val discZero) hγ0 continuousAt_id).congr'
      (Eventually.of_forall fun n => (hi n discZero).symm)
  rw [Filter.tendsto_def]
  intro S hS
  by_contra hnot
  obtain ⟨s, hs, hbad⟩ := extraction_of_frequently_atTop (not_eventually.mp hnot)
  obtain ⟨E, t, ht, he⟩ := discAut_tendsto_subseq_of_moving_point_images (e ∘ s)
    (fun n => g (s n) discZero) discZero (A.val discZero)
    (hx.comp hs.tendsto_atTop) (hy.comp hs.tendsto_atTop)
  have hg' : TendstoLocallyUniformly (fun n => g (s (t n))) id atTop := by
    intro u hu x
    obtain ⟨V, hV, hv⟩ := hg u hu x
    exact ⟨V, hV, ((hs.comp ht).tendsto_atTop).eventually hv⟩
  have hEA : E = A := discAut_limits_eq_of_nearIdentity_intertwining
    (fun n => g (s (t n))) hg' (fun n => γ (s (t n)))
    (fun n => e (s (t n))) A E
    (hγ.comp (hs.comp ht).tendsto_atTop) he (fun n x => hi (s (t n)) x)
  rw [hEA] at he
  obtain ⟨n, hn⟩ := (he.eventually hS).exists
  exact hbad (t n) hn

end MCWDClassification
