module
public import BoundedWanderingDomains.NormalFamilies
public import MCWDClassification.DiscSchwarzRigidity

@[expose] public section
open Set Function Filter Metric
open scoped Topology Manifold
noncomputable section
namespace MCWDClassification
open AreaDeficit.Surfaces

/-- Schwarz's bound for a disc self-map fixing zero, in the plane
coordinates used for locally uniform convergence in Lemma 4.1. -/
theorem pointed_discMap_norm_le (g : unitDisc → unitDisc)
    (hg : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) g) (hzero : g discZero = discZero)
    (z : unitDisc) : ‖(g z : ℂ)‖ ≤ ‖(z : ℂ)‖ := by
  let f := planeExtension (fun u => (g u : ℂ))
  have hd : DifferentiableOn ℂ f (ball (0 : ℂ) 1) :=
    planeExtension_differentiableOn ((mdifferentiable_subtype_val unitDisc).comp hg)
  have h0 : f 0 = 0 := by
    rw [show f 0 = (g discZero : ℂ) from planeExtension_coe _ discZero, hzero]
    rfl
  have hm : MapsTo f (ball (0 : ℂ) 1) (closedBall (0 : ℂ) 1) := by
    intro a ha
    rw [show f a = (g ⟨a, ha⟩ : ℂ) from planeExtension_coe _ ⟨a, ha⟩]
    exact ball_subset_closedBall (g ⟨a, ha⟩).property
  have h := Complex.norm_le_norm_of_mapsTo_ball hd hm h0
    (mem_ball_zero_iff.mp z.property)
  simpa only [f, planeExtension_coe] using h

/-- The compactness step at manuscript line 641: every sequence of
holomorphic disc self-maps fixing zero has a locally uniform holomorphic
subsequential limit which still takes values in the open disc and fixes zero.
The Montel input is reused from BoundedWanderingDomains. -/
theorem pointed_discMaps_subsequence
    (g : ℕ → unitDisc → unitDisc)
    (hg : ∀ n, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (g n))
    (hzero : ∀ n, g n discZero = discZero) :
    ∃ (k : ℕ → ℕ) (G : ℂ → ℂ), StrictMono k ∧
      TendstoLocallyUniformlyOn
        (fun n => planeExtension (fun u => (g (k n) u : ℂ))) G atTop (ball (0 : ℂ) 1) ∧
      DifferentiableOn ℂ G (ball (0 : ℂ) 1) ∧
      MapsTo G (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) ∧ G 0 = 0 := by
  let f (n : ℕ) := planeExtension (fun u => (g n u : ℂ))
  have hd (n : ℕ) : DifferentiableOn ℂ (f n) (ball (0 : ℂ) 1) :=
    planeExtension_differentiableOn ((mdifferentiable_subtype_val unitDisc).comp (hg n))
  have hb (n : ℕ) (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1) : ‖f n z‖ ≤ 1 := by
    rw [show f n z = (g n ⟨z, hz⟩ : ℂ) from planeExtension_coe _ ⟨z, hz⟩]
    exact le_of_lt (mem_ball_zero_iff.mp (g n ⟨z, hz⟩).property)
  obtain ⟨k, G, hk, hG, hGhol⟩ := AreaDeficit.bounded_holomorphic_subsequence isOpen_ball hd hb
  have hbound (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1) : ‖G z‖ ≤ ‖z‖ := by
    apply le_of_tendsto (hG.tendsto_at hz).norm
    exact Eventually.of_forall (fun n => by
      change ‖f (k n) z‖ ≤ ‖z‖
      rw [show f (k n) z = (g (k n) ⟨z, hz⟩ : ℂ) from planeExtension_coe _ ⟨z, hz⟩]
      exact pointed_discMap_norm_le (g (k n)) (hg (k n)) (hzero (k n)) ⟨z, hz⟩)
  refine ⟨k, G, hk, hG, hGhol, ?_, ?_⟩
  · intro z hz
    exact mem_ball_zero_iff.mpr (lt_of_le_of_lt (hbound z hz) (mem_ball_zero_iff.mp hz))
  · apply norm_eq_zero.mp
    exact le_antisymm (by simpa using hbound 0 (mem_ball_self (by norm_num))) (norm_nonneg _)

end MCWDClassification
