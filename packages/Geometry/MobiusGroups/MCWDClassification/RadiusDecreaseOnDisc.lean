module
public import MCWDClassification.DeckRadiusStep
public import MCWDClassification.MinimisingDeckDisplacement

@[expose] public section
open Set Function AreaDeficit.Surfaces
open scoped Topology Manifold
noncomputable section
namespace MCWDClassification.PreferredDiscLift

/-- The one-step radius decrease in Lemma 4.3, original lines 764--778.
A shortest deck displacement lies in the disc of injectivity, survives
propagation, and Schwarz--Pick bounds its new displacement. -/
theorem radius_le_of_injOn_hyperbolic_disc
    {F : HyperbolicSystem} {z : F.U 0} (L : PreferredDiscLift F z)
    (k : ℕ) (hnot : ¬ SimplyConnectedSpace (F.U k))
    (ψ : discDeckGroup (L.cover k) →* discDeckGroup (L.cover (k + 1)))
    (hψ : ∀ γ u, (ψ γ).val.val (L.map k u) = L.map k (γ.val.val u))
    (R : ℝ) (hR : 0 ≤ R)
    (hinj : InjOn (L.map k) {u : unitDisc | RiemannDynamics.hyperbolicDistDisk 0 (u : ℂ) ≤ R})
    (hr : injectivityRadius (L.cover k) ((L.cover k).projection discZero) ≤
      ENNReal.ofReal (R / 2)) :
    injectivityRadius (L.cover (k + 1)) ((L.cover (k + 1)).projection discZero) ≤
      injectivityRadius (L.cover k) ((L.cover k).projection discZero) := by
  obtain ⟨γ, hγ, heq⟩ := exists_minimising_deck_displacement (L.cover k) hnot
  have hmem : RiemannDynamics.hyperbolicDistDisk 0 (γ.val.val discZero : ℂ) ≤ R := by
    rw [heq] at hr
    have h := (ENNReal.ofReal_le_ofReal_iff (div_nonneg hR (by norm_num))).1 hr
    linarith
  have hzero : discZero ∈ {u : unitDisc | RiemannDynamics.hyperbolicDistDisk 0 (u : ℂ) ≤ R} := by
    simpa only [mem_ofPred_eq, discZero, RiemannDynamics.hyperbolicDistDisk_self] using hR
  have hne := L.deck_image_ne_one_of_injOn k ψ hψ _ hinj hzero γ hγ hmem
  rw [heq]
  exact L.next_radius_le_deck_displacement k ψ hψ γ hne

end MCWDClassification.PreferredDiscLift
