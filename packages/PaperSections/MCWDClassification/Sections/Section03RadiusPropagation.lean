module
public import MCWDClassification.SmallDeckSelection
public import MCWDClassification.InjectivityCoverIndependence
public import MCWDClassification.PreferredLiftBridges

@[expose] public section
open Set Function Filter Topology
open scoped ENNReal
noncomputable section
namespace MCWDClassification
open AreaDeficit.Surfaces

/-- The main deck-transformation argument of Proposition 3.4 after the
author's reduction to multiply connected selected surfaces. -/
theorem proposition_3_4_of_multiplyConnected
    (F : HyperbolicSystem) (z : F.U 0) (nk : ℕ → ℕ)
    (hnot : ∀ n, ¬ SimplyConnectedSpace (F.U (nk n)))
    (hz : Tendsto (fun n => injectivityRadius (F.discCover (nk n)) (F.orbit z (nk n)))
      atTop (𝓝 0)) (w : F.U 0) :
    Tendsto (fun n => injectivityRadius (F.discCover (nk n)) (F.orbit w (nk n)))
      atTop (𝓝 0) := by
  obtain ⟨L⟩ := nonempty_preferredDiscLift F z
  let p (n : ℕ) := L.cover (nk n)
  have hzeq (n : ℕ) : injectivityRadius (p n) ((p n).projection discZero) =
      injectivityRadius (F.discCover (nk n)) (F.orbit z (nk n)) := by
    rw [show (p n).projection discZero = F.orbit z (nk n) from L.cover_zero (nk n)]
    exact injectivityRadius_independent (p n) (F.discCover (nk n)) _
  have hz' : Tendsto (fun n => injectivityRadius (p n) ((p n).projection discZero))
      atTop (𝓝 0) := by simpa only [hzeq] using hz
  obtain ⟨e, hne, hzero⟩ := exists_small_deck_maps_of_radius_tendsto_zero F nk p hnot hz'
  choose x hpx hdist using fun n => exists_minimising_lift (p n) discZero (F.orbit w (nk n))
  have hbound (n : ℕ) : RiemannDynamics.hyperbolicDistDisk 0 (x n : ℂ) ≤
      F.orbitDistance 0 z w := by
    change RiemannDynamics.hyperbolicDistDisk (discZero : ℂ) (x n : ℂ) ≤ _
    rw [← hdist n, show (p n).projection discZero = F.orbit z (nk n) from L.cover_zero (nk n)]
    rw [coverDistance_independent (p n) (F.discCover (nk n))]
    exact F.orbitDistance_le_initial (nk n) z w
  have hw := injectivityRadius_tendsto_zero_of_small_deck_maps F nk p e hne hzero
    x (F.orbitDistance 0 z w) hbound
  have hweq (n : ℕ) : injectivityRadius (p n) ((p n).projection (x n)) =
      injectivityRadius (F.discCover (nk n)) (F.orbit w (nk n)) := by
    rw [hpx n]
    exact injectivityRadius_independent (p n) (F.discCover (nk n)) _
  simpa only [hweq] using hw

/--Source: source/MCWD.pdf.                     
                                                                       
                                                                        
                                                  -/
theorem proposition_3_4 (F : HyperbolicSystem) (z : F.U 0) (nk : ℕ → ℕ)
    (hz : Tendsto (fun k => injectivityRadius (F.discCover (nk k)) (F.orbit z (nk k)))
      atTop (𝓝 0)) :
    ∀ w : F.U 0,
      Tendsto (fun k => injectivityRadius (F.discCover (nk k)) (F.orbit w (nk k)))
        atTop (𝓝 0) := by
  have hfinite : ∀ᶠ k in atTop,
      injectivityRadius (F.discCover (nk k)) (F.orbit z (nk k)) < 1 :=
    hz.eventually (gt_mem_nhds (by norm_num : (0 : ℝ≥0∞) < 1))
  obtain ⟨N, hN⟩ := eventually_atTop.mp hfinite
  have hnot (k : ℕ) : ¬ SimplyConnectedSpace (F.U (nk (k + N))) := by
    intro hsc
    let := hsc
    have h := hN (k + N) (by omega)
    rw [injectivityRadius_eq_top_of_simplyConnected] at h
    exact (not_lt_of_ge le_top) h
  intro w
  apply (tendsto_add_atTop_iff_nat N).mp
  exact proposition_3_4_of_multiplyConnected F z (fun k => nk (k + N)) hnot
    (hz.comp (tendsto_add_atTop_nat N)) w

end MCWDClassification
