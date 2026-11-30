module
public import MCWDClassification.GrandOrbitCompactCancellation
public import MCWDClassification.DiscLocallyUniformConvergence

@[expose] public section
open Set Function Filter Metric AreaDeficit.Surfaces
open scoped Topology Manifold
noncomputable section
namespace MCWDClassification

/-- Compact injectivity for disc-valued holomorphic maps tending locally
uniformly to the identity, as used in Theorem 4.7, lines 906--908. -/
theorem eventually_disc_map_injOn_compact
    (G : ℕ → unitDisc → unitDisc)
    (hG : ∀ n, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (G n))
    (hlim : TendstoLocallyUniformly G id atTop)
    (K : Set unitDisc) (hK : IsCompact K) :
    ∀ᶠ n in atTop, InjOn (G n) K := by
  let g : ℕ → ℂ → ℂ := fun n => planeExtension (fun u => (G n u : ℂ))
  have hg : ∀ n, DifferentiableOn ℂ (g n) (ball (0 : ℂ) 1) := fun n =>
    planeExtension_differentiableOn ((mdifferentiable_subtype_val unitDisc).comp (hG n))
  have ht : TendstoLocallyUniformlyOn g id atTop (ball (0 : ℂ) 1) := by
    apply ((locallyUniform_disc_iff_planeExtension G id).mp hlim).congr_right
    intro x hx
    exact planeExtension_coe (fun u : unitDisc => (u : ℂ)) ⟨x, hx⟩
  obtain ⟨r, hr, hb⟩ := compact_disc_norm_bound K hK
  filter_upwards [eventually_injOn_closedDisc_of_locallyUniform_id g hg ht hr] with n hn
  intro a ha b hbK hab
  apply Subtype.ext
  apply hn (mem_closedBall_zero_iff.mpr (hb a ha))
    (mem_closedBall_zero_iff.mpr (hb b hbK))
  simpa only [g, planeExtension_coe] using congrArg (fun u : unitDisc => (u : ℂ)) hab

/-- The nontriviality step of Theorem 4.7 (lines 905--910). A moving
non-fixed point cannot be identified with zero by the near-identity maps;
therefore the corresponding intertwined automorphism is nontrivial. -/
theorem eventually_intertwined_aut_ne_one
    (G : ℕ → unitDisc → unitDisc)
    (hG : ∀ n, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (G n))
    (hlim : TendstoLocallyUniformly G id atTop)
    (e E : ℕ → DiscAut) (he : Tendsto e atTop (𝓝 1))
    (hne : ∀ᶠ n in atTop, (e n).val discZero ≠ discZero)
    (hrel : ∀ n, G n ((e n).val discZero) = (E n).val (G n discZero)) :
    ∀ᶠ n in atTop, E n ≠ 1 := by
  let K : Set unitDisc := insert discZero (range (fun n => (e n).val discZero))
  have ht : Tendsto (fun n => (e n).val discZero) atTop (𝓝 discZero) := by
    exact ((continuous_discAut_eval discZero).tendsto (1 : DiscAut)).comp he
  have hK : IsCompact K := ht.isCompact_insert_range
  filter_upwards [eventually_disc_map_injOn_compact G hG hlim K hK, hne] with n hi hn
  intro hE
  apply hn
  apply hi (Or.inr ⟨n, rfl⟩) (Or.inl rfl)
  simpa [hE] using hrel n

/-- Deck-group form of the nontriviality conclusion in Theorem 4.7. -/
theorem eventually_limit_deck_image_ne_one
    {M : ℕ → Type*} [∀ n, TopologicalSpace (M n)]
    [∀ n, ChartedSpace ℂ (M n)] [∀ n, IsManifold 𝓘(ℂ) 1 (M n)]
    (p : ∀ n, DiscCover (M n))
    (G : ℕ → unitDisc → unitDisc)
    (hG : ∀ n, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (G n))
    (hlim : TendstoLocallyUniformly G id atTop)
    (e : ∀ n, discDeckGroup (p n))
    (he : Tendsto (fun n => (e n).val) atTop (𝓝 1))
    (hne : ∀ᶠ n in atTop, e n ≠ 1)
    (Ψ : ∀ n, discDeckGroup (p n) →* DiscAut)
    (hΨ : ∀ n γ a, G n (γ.val.val a) = (Ψ n γ).val (G n a)) :
    ∀ᶠ n in atTop, Ψ n (e n) ≠ 1 := by
  apply eventually_intertwined_aut_ne_one G hG hlim (fun n => (e n).val)
    (fun n => Ψ n (e n)) he
  · exact hne.mono (fun n hn => discDeckGroup_fixed_point_free (p n) (e n) hn discZero)
  · exact fun n => hΨ n (e n) discZero

/-- Small automorphisms carry a fixed hyperbolic disc into a slightly
larger disc (Theorem 4.7, original lines 901--902). -/
theorem eventually_discAut_mapsTo_larger_disc
    (e : ℕ → DiscAut) (he : Tendsto e atTop (𝓝 1))
    (R ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, MapsTo (e n).val
      {a : unitDisc | RiemannDynamics.hyperbolicDistDisk 0 (a : ℂ) < R}
      {a : unitDisc | RiemannDynamics.hyperbolicDistDisk 0 (a : ℂ) < R + ε} := by
  have ht : Tendsto (fun n => (e n).val discZero) atTop (𝓝 discZero) :=
    ((continuous_discAut_eval discZero).tendsto (1 : DiscAut)).comp he
  have hd : Tendsto (fun n => RiemannDynamics.hyperbolicDistDisk 0
      ((e n).val discZero : ℂ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, discZero, RiemannDynamics.hyperbolicDistDisk_self] using
      ((disc_distance_continuous discZero).tendsto discZero).comp ht
  filter_upwards [hd.eventually (gt_mem_nhds hε)] with n hn
  intro a ha
  have htri := RiemannDynamics.hyperbolicDistDisk_triangle
    discZero.property ((e n).val discZero).property ((e n).val a).property
  have hi := holomorphic_disc_homeomorph_distance (e n).val
    (e n).property.1 (e n).property.2 discZero a
  change RiemannDynamics.hyperbolicDistDisk 0 ((e n).val a : ℂ) < R + ε
  change RiemannDynamics.hyperbolicDistDisk 0 (a : ℂ) < R at ha
  rw [hi] at htri
  simp only [discZero] at htri hn
  linarith
end MCWDClassification




