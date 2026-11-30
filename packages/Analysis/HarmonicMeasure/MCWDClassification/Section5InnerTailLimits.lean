module
public import MCWDClassification.Section5ProperLiftInner
public import MCWDClassification.PreferredLimitSequence
public import Mathlib.Topology.Order.IntermediateValue

@[expose] public section
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter Function Complex AreaDeficit.Surfaces MeasureTheory
open scoped Topology Manifold ContDiff
noncomputable section
namespace MCWDClassification

/-- The level-crossing argument of Ferreira, *A note on forward iteration of
inner functions*, Theorem 1.1, in the tail-factorization form needed here.
Holomorphic pointed prefixes have unimodular radial norms; their remaining
tails tend locally uniformly to the identity. Every radial Fatou value of
the resulting bounded holomorphic function consequently has norm one.
The near-identity tails are already supplied by Lemma 4.1 in the paper. -/
theorem inner_radial_limits_of_pointed_tail_factorizations
    (P : ℕ → unitDisc → unitDisc)
    (hPhol : ∀ n, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (P n))
    (hPzero : ∀ n, P n discZero = discZero)
    (hPinner : ∀ n, ∀ᵐ θ : ℝ, Tendsto
      (fun r => ‖(P n (discRadiusPoint (circleMap 0 1 θ) (by simp) r) : ℂ)‖)
      radialApproach (𝓝 1))
    (H : ℕ → ℂ → ℂ) (hH : TendstoLocallyUniformlyOn H id atTop (ball (0 : ℂ) 1))
    (G : ℂ → ℂ) (hGhol : DifferentiableOn ℂ G (ball 0 1))
    (hGbound : ∀ z ∈ ball (0 : ℂ) 1, ‖G z‖ ≤ 1)
    (hcomp : ∀ n (z : unitDisc), G z = H n (P n z : ℂ)) :
    ∀ᵐ θ : ℝ, ∃ w : ℂ, ‖w‖ = 1 ∧
      Tendsto (fun r : Ico (0 : ℝ) 1 => G ((r : ℂ) * circleMap 0 1 θ))
        radialApproach (𝓝 w) := by
  have hAll : ∀ᵐ θ : ℝ, ∀ n, Tendsto
      (fun r => ‖(P n (discRadiusPoint (circleMap 0 1 θ) (by simp) r) : ℂ)‖)
      radialApproach (𝓝 1) := ae_all_iff.mpr hPinner
  filter_upwards [hAll, bounded_holomorphic_radial_limits_ae G hGhol 1 zero_le_one hGbound]
    with θ hθ hlim
  obtain ⟨w, hw⟩ := hlim
  have hwR := hw.comp tendsto_radius_coe_nhdsLT_one
  refine ⟨w, le_antisymm (norm_radial_limit_le hGbound hw) ?_, hwR⟩
  by_contra hbad
  have hc : ‖w‖ < 1 := lt_of_not_ge hbad
  let b : ℝ := (‖w‖ + 1) / 2
  have hcb : ‖w‖ < b := by dsimp [b]; linarith
  have hb1 : b < 1 := by dsimp [b]; linarith
  have hsmall : ∀ᶠ r : Ico (0 : ℝ) 1 in radialApproach,
      ‖G ((r : ℂ) * circleMap 0 1 θ)‖ < b :=
    hwR.norm.eventually (gt_mem_nhds hcb)
  rw [radialApproach_eq_atTop] at hsmall
  obtain ⟨r₀, hr₀⟩ := eventually_atTop.mp hsmall
  obtain ⟨R, hRlow, hR1⟩ := exists_between (max_lt r₀.property.2 hb1)
  have hR0 : 0 < R := lt_of_le_of_lt r₀.property.1 ((le_max_left _ _).trans_lt hRlow)
  have hRr : (r₀ : ℝ) < R := (le_max_left _ _).trans_lt hRlow
  have hRb : b < R := (le_max_right _ _).trans_lt hRlow
  let ε := (R - b) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  have hK : closedBall (0 : ℂ) R ⊆ ball 0 1 := closedBall_subset_ball hR1
  have hu := (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).mp hH
    (closedBall (0 : ℂ) R) hK (isCompact_closedBall _ _)
  obtain ⟨N, hN⟩ := (Metric.tendstoUniformlyOn_iff.mp hu ε hε).exists
  let R' : Ico (0 : ℝ) 1 := ⟨R, hR0.le, hR1⟩
  have hlarge := (hθ N).eventually (lt_mem_nhds hR1)
  rw [radialApproach_eq_atTop] at hlarge
  obtain ⟨ρ, hρR, hρ⟩ := ((eventually_ge_atTop R').and hlarge).exists
  let V := planeExtension (fun u => (P N u : ℂ))
  have hV : DifferentiableOn ℂ V (ball 0 1) :=
    planeExtension_differentiableOn ((mdifferentiable_subtype_val unitDisc).comp (hPhol N))
  let φ : ℝ → ℝ := fun t => ‖V ((t : ℂ) * circleMap 0 1 θ)‖
  have hmap : MapsTo (fun t : ℝ => (t : ℂ) * circleMap 0 1 θ) (Icc 0 (ρ : ℝ))
      (ball (0 : ℂ) 1) := by
    intro t ht
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg ht.1, norm_circleMap_zero, abs_one, mul_one]
    exact ht.2.trans_lt ρ.property.2
  have hφ : ContinuousOn φ (Icc 0 (ρ : ℝ)) :=
    (hV.continuousOn.comp
      ((Complex.continuous_ofReal.continuousOn).mul continuousOn_const) hmap).norm
  have hφ0 : φ 0 = 0 := by
    simp only [φ, Complex.ofReal_zero, zero_mul]
    change ‖planeExtension (fun u => (P N u : ℂ)) (discZero : ℂ)‖ = 0
    rw [planeExtension_coe, hPzero N]
    exact norm_zero
  have hφρ : R < φ ρ := by
    change R < ‖V ((ρ : ℂ) * circleMap 0 1 θ)‖
    rw [show V ((ρ : ℂ) * circleMap 0 1 θ) =
      (P N (discRadiusPoint (circleMap 0 1 θ) (by simp) ρ) : ℂ) from
        planeExtension_coe _ (discRadiusPoint (circleMap 0 1 θ) (by simp) ρ)]
    exact hρ
  obtain ⟨σ, hσ, hσeq⟩ := intermediate_value_Icc ρ.property.1 hφ
    (show R ∈ Icc (φ 0) (φ ρ) from ⟨by rw [hφ0]; exact hR0.le, hφρ.le⟩)
  let σ' : Ico (0 : ℝ) 1 := ⟨σ, hσ.1, hσ.2.trans_lt ρ.property.2⟩
  let x := discRadiusPoint (circleMap 0 1 θ) (by simp) σ'
  have hx : ‖(P N x : ℂ)‖ = R := by
    change ‖V ((σ : ℂ) * circleMap 0 1 θ)‖ = R at hσeq
    change ‖planeExtension (fun u => (P N u : ℂ)) (x : ℂ)‖ = R at hσeq
    rw [planeExtension_coe] at hσeq
    exact hσeq
  have hinput : ‖(x : ℂ)‖ = σ := by
    simp only [x, discRadiusPoint, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      norm_circleMap_zero, abs_one, mul_one]
    change |σ| = σ
    exact abs_of_nonneg hσ.1
  have hσR : R ≤ σ := by
    have h := pointed_discMap_norm_le (P N) (hPhol N) (hPzero N) x
    simpa only [hx, hinput] using h
  have hnear : ‖(P N x : ℂ) - H N (P N x : ℂ)‖ < ε := by
    have h := hN (P N x : ℂ) (mem_closedBall_zero_iff.mpr hx.le)
    simpa only [id_eq, dist_eq_norm, norm_sub_rev] using h
  have hnorm := norm_sub_norm_le (P N x : ℂ) (H N (P N x : ℂ))
  rw [hx, ← hcomp N x] at hnorm
  have hsmallσ := hr₀ σ' (by change (r₀ : ℝ) ≤ σ; linarith)
  change ‖G (x : ℂ)‖ < b at hsmallσ
  rw [← hcomp N x] at hnear
  dsimp [ε] at hnear
  linarith

end MCWDClassification
