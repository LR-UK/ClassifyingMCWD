module
public import MCWDClassification.Prop52CompactTargetSelection

/-! Reuse the checked one-omitted-value univalent Montel theorem on
punctured subdiscs. No classical compactness or nonconstant limit is assumed. -/
@[expose] public section
open Set Filter Function Complex OnePoint Metric
open scoped Topology
noncomputable section
namespace MCWDClassification
open NoWanderingDomains

/-- Maps fixing zero and eventually univalent on every compact subdisc
form a spherically normal family away from zero. -/
theorem prop52_normalAt_eventually_univalent_zero_disc
    (f : ℕ → ℂ → ℂ)
    (hf : ∀ n, DifferentiableOn ℂ (f n) (ball 0 1))
    (h0 : ∀ n, f n 0 = 0)
    (hi : ∀ r : ℝ, 0 < r → r < 1 → ∀ᶠ n in atTop, InjOn (f n) (ball 0 r))
    (z : ((ball (0 : ℂ) 1 \ {0}) : Set ℂ)) :
    IsNormalAt (range (fun n (x : ((ball (0 : ℂ) 1 \ {0}) : Set ℂ)) =>
      ((f n x : ℂ) : ℂ̂))) z := by
  have hz1 : ‖(z : ℂ)‖ < 1 := by simpa only [mem_ball,dist_zero_right] using z.2.1
  obtain ⟨r,hzr,hr1⟩ := exists_between hz1
  have hr : 0 < r := (norm_nonneg _).trans_lt hzr
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hi r hr hr1)
  let U : Set ℂ := ball 0 r \ {0}
  have hU : IsOpen U := isOpen_ball.sdiff isClosed_singleton
  have hzU : (z : ℂ) ∈ U := ⟨by simpa only [mem_ball,dist_zero_right] using hzr,z.2.2⟩
  have hsub : U ⊆ ball (0 : ℂ) 1 := fun _ hw =>
    (ball_subset_ball hr1.le) hw.1
  have hraw : IsNormalAt (range (fun n w => ((f (n+N) w : ℂ) : ℂ̂))) (z : ℂ) := by
    apply isNormalAt_of_univalent_one_omitted_value hU
    · rintro _ ⟨n,rfl⟩
      exact ((hf _).mono hsub).sphereHolomorphicOn hU
    · rintro _ ⟨n,rfl⟩ x hx y hy heq
      exact hN (n+N) (by omega) hx.1 hy.1 (OnePoint.coe_injective heq)
    · rintro _ ⟨n,rfl⟩ w hw
      refine ⟨?_,OnePoint.coe_ne_infty _⟩
      intro heq
      have hw0 : f (n+N) w = f (n+N) 0 := by simpa only [h0] using OnePoint.coe_injective heq
      have hh := hN (n+N) (by omega) hw.1 (mem_ball_self hr) hw0
      exact hw.2 hh
    · exact hzU
  have hfull := isNormalAt_range_of_tail
    (F := fun n (w : ℂ) => ((f n w : ℂ) : ℂ̂)) N hraw
  exact isNormalAt_range_comp continuous_subtype_val hfull

/-- The actual (unclamped) disc maps have a continuous spherical limit
on the punctured unit disc along a strictly increasing subsequence. -/
theorem prop52_exists_spherical_limit_eventually_univalent_disc
    (f : ℕ → ℂ → ℂ)
    (hf : ∀ n, DifferentiableOn ℂ (f n) (ball 0 1))
    (h0 : ∀ n, f n 0 = 0)
    (hi : ∀ r : ℝ, 0 < r → r < 1 → ∀ᶠ n in atTop, InjOn (f n) (ball 0 r)) :
    ∃ (φ : ℕ → ℕ) (g : C(((ball (0 : ℂ) 1 \ {0}) : Set ℂ), ℂ̂)), StrictMono φ ∧
      TendstoLocallyUniformly (fun n (z : ((ball (0 : ℂ) 1 \ {0}) : Set ℂ)) =>
        ((f (φ n) z : ℂ) : ℂ̂)) g atTop := by
  let X : Set ℂ := ball 0 1 \ {0}
  have hX : IsOpen X := isOpen_ball.sdiff isClosed_singleton
  let : LocallyCompactSpace X := hX.locallyCompactSpace
  let F : ℕ → C(X, ℂ̂) := fun n => ⟨fun z => ((f n z : ℂ) : ℂ̂),
    OnePoint.continuous_coe.comp ((hf n).continuousOn.comp_continuous
      continuous_subtype_val (fun z => z.2.1))⟩
  exact exists_locallyUniform_subsequence_of_local_normality
    (F := F) (prop52_normalAt_eventually_univalent_zero_disc f hf h0 hi)
end MCWDClassification


