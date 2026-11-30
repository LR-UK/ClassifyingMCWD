module
public import MCWDClassification.PreferredRadiusDichotomy
public import MCWDClassification.EventualGeometricLimits

@[expose] public section
open Set Function Filter AreaDeficit.Surfaces
open scoped Topology Manifold ENNReal
noncomputable section
namespace MCWDClassification.PreferredDiscLift

/-- If the orbit radii tend to infinity, every element of the geometric
limit group is the identity (Lemma 4.3, original lines 779--781).
A nonidentity limit would be approximated by nonidentity deck maps with
bounded displacement, contradicting the injectivity-radius bound. -/
theorem limit_group_trivial_of_radius_tendsto_top
    {F : HyperbolicSystem} {z : F.U 0} (L : PreferredDiscLift F z)
    (Γ : ClosedSubgroup DiscAut)
    (hg : EventuallyGeometricallyConverges
      (fun n => (discDeckGroup (L.cover n) : Set DiscAut)) (Γ : Set DiscAut))
    (hr : Tendsto (fun n => F.orbitInjectivityRadius n z) atTop (𝓝 ⊤)) :
    (Γ : Set DiscAut) = {1} := by
  apply Set.Subset.antisymm
  · intro A hA
    change A = 1
    by_contra hne
    obtain ⟨e, he, ht⟩ := hg.2 A hA
    have hne' : ∀ᶠ n in atTop, e n ≠ 1 :=
      ht.eventually (isClosed_singleton.isOpen_compl.mem_nhds hne)
    let d : DiscAut → ℝ := fun B => RiemannDynamics.hyperbolicDistDisk 0 (B.val discZero : ℂ) / 2
    have hd : Continuous d :=
      ((disc_distance_continuous discZero).comp (continuous_discAut_eval discZero)).div_const 2
    have hb := ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hd.tendsto A |>.comp ht)
    have hle : ∀ᶠ n in atTop, F.orbitInjectivityRadius n z ≤ ENNReal.ofReal (d (e n)) := by
      filter_upwards [he, hne'] with n hen hnen
      let γ : discDeckGroup (L.cover n) := ⟨e n, hen⟩
      have hγ : γ ≠ 1 := fun h => hnen (congrArg Subtype.val h)
      have h := injectivityRadius_le_half_deck_displacement (L.cover n) γ hγ discZero
      rw [L.cover_zero] at h
      rw [injectivityRadius_independent (L.cover n) (F.discCover n)] at h
      exact h
    have htop : (⊤ : ℝ≥0∞) ≤ ENNReal.ofReal (d A) := le_of_tendsto_of_tendsto hr hb hle
    exact ENNReal.ofReal_ne_top (top_le_iff.mp htop)
  · intro A hA
    rw [Set.mem_singleton_iff.mp hA]
    exact Γ.one_mem

end MCWDClassification.PreferredDiscLift
