module
public import MCWDClassification.ThickMinimisingLifts
public import MCWDClassification.DiscPreferredLimitSequence
public import MCWDClassification.NearIdentityCompactInjectivity

@[expose] public section
open Set Filter Metric AreaDeficit.Surfaces
open scoped Topology Manifold
noncomputable section
namespace MCWDClassification.PreferredDiscLift

/-- An eventually coherent orbit tending to zero has zero image under each
sufficiently late limit map, as in the revised Theorem 6.1 proof. -/
theorem eventually_limit_eq_zero_of_coherent
    {F : HyperbolicSystem} {z : F.U 0} (P : PreferredDiscLift F z)
    (G : ℕ → unitDisc → unitDisc)
    (hG : ∀ k, TendstoLocallyUniformly (fun n => liftedDiscIterate P.map k n) (G k) atTop)
    (b : ℕ → unitDisc) (hb : Tendsto b atTop (𝓝 discZero))
    (hc : ∀ᶠ n in atTop, P.map n (b n) = b (n + 1)) :
    ∀ᶠ n in atTop, G n (b n) = discZero := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp hc
  apply eventually_atTop.mpr
  refine ⟨N, fun k hk => ?_⟩
  have hi (n : ℕ) : liftedDiscIterate P.map k n (b k) = b (k + n) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      change P.map (k + n) (liftedDiscIterate P.map k n (b k)) = b (k + (n + 1))
      rw [ih, hN (k + n) (by omega)]
      rfl
  have ht := (hG k).tendstoLocallyUniformlyOn.tendsto_at (Set.mem_univ (b k))
  have htzero : Tendsto (fun n => b (k + n)) atTop (𝓝 discZero) :=
    hb.comp ((show StrictMono (fun n : ℕ => k + n) from fun i j hij => Nat.add_lt_add_left hij k).tendsto_atTop)
  simp only [hi] at ht
  exact tendsto_nhds_unique ht htzero

/-- In the thick noncontracting case a contracting pair must eventually
coincide. The proof follows the author's nearest-lift, deck-correction,
limit-map and compact injectivity argument. -/
theorem eventually_coincident_of_thick_contracting_pair
    {F : HyperbolicSystem} {z : F.U 0} (P : PreferredDiscLift F z)
    (hs : Summable (fun i => 1 - F.distortion i z)) (hthick : F.EssentiallyThick)
    (w : F.U 0) (hzero : Tendsto (fun n => F.orbitDistance n z w) atTop (𝓝 0)) :
    ∀ᶠ n in atTop, F.orbit z n = F.orbit w n := by
  obtain ⟨b, hb, hd, ht, hc⟩ := P.exists_eventually_coherent_minimising_lifts hs hthick w hzero
  obtain ⟨G, hG, hlim⟩ := P.exists_disc_limit_sequence_of_summable hs
  have hGzero := P.eventually_limit_eq_zero_of_coherent G (fun k => (hG k).2.2.1) b ht hc
  let g : ℕ → ℂ → ℂ := fun n => planeExtension (fun u => (G n u : ℂ))
  have hg : ∀ n, DifferentiableOn ℂ (g n) (ball (0 : ℂ) 1) := fun n =>
    planeExtension_differentiableOn ((mdifferentiable_subtype_val unitDisc).comp (hG n).1)
  have hgp : TendstoLocallyUniformlyOn g id atTop (ball (0 : ℂ) 1) := by
    apply ((locallyUniform_disc_iff_planeExtension G id).mp hlim).congr_right
    intro x hx
    exact planeExtension_coe (fun u : unitDisc => (u : ℂ)) ⟨x, hx⟩
  have hbplane : Tendsto (fun n => (b n : ℂ)) atTop (𝓝 (0 : ℂ)) :=
    continuous_subtype_val.continuousAt.tendsto.comp ht
  have hbound : ∀ᶠ n in atTop, (b n : ℂ) ∈ closedBall (0 : ℂ) (1 / 2) :=
    (hbplane.eventually (ball_mem_nhds _ (by norm_num : (0 : ℝ) < 1 / 2))).mono
      (fun _ hn => ball_subset_closedBall hn)
  have heq : ∀ᶠ n in atTop, g n (b n : ℂ) = g n 0 := by
    filter_upwards [hGzero] with n hn
    change planeExtension (fun u => (G n u : ℂ)) (b n : ℂ) =
      planeExtension (fun u => (G n u : ℂ)) (discZero : ℂ)
    simp only [planeExtension_coe, hn, (hG n).2.1]
  have h := eventually_eq_of_nearIdentity_equal_images g hg hgp
    (by norm_num : (1 / 2 : ℝ) < 1) (fun n => (b n : ℂ)) (fun _ => 0)
    hbound (Eventually.of_forall fun _ => mem_closedBall_self (by norm_num)) heq
  filter_upwards [h] with n hn
  have hbn : b n = discZero := Subtype.ext hn
  rw [← P.cover_zero n, ← hb n, hbn]

end MCWDClassification.PreferredDiscLift

