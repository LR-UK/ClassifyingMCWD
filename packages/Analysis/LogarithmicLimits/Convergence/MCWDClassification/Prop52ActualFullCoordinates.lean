module
public import MCWDClassification.Prop52ActualPositiveParabolicFamily
public import MCWDClassification.Prop52ActualHarmonicStripFamily
public import MCWDClassification.Prop52ActualPowerLimitSetup

@[expose] public section
open Set Function Filter Topology Metric AreaDeficit.Surfaces
open scoped Topology Manifold
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace MCWDClassification.PreferredDiscLift.AnnularCoordinateData

/-- Actual full-coordinate input for Proposition5.2 in BOTH retained-limit
branches: minimizing nonidentity returns, normalized full strip/half-plane
coordinates converging locally uniformly, SAME retained harmonic ratio,
and SAME positive late periods tending to0. No endpoint model, coordinate
convergence or positive period is assumed in the conclusion's construction. -/
theorem prop52_exists_positive_harmonic_full_coordinates
    {F : HyperbolicSystem} {z : F.U 0} {P : PreferredDiscLift F z}
    {G : ℕ → unitDisc → unitDisc} {H : ClosedSubgroup DiscAut}
    {c : C(unitDisc, ℂ)} (A : AnnularCoordinateData P G H c)
    (hc : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) c)
    (hgeom : EventuallyGeometricallyConverges
      (fun n => (discDeckGroup (P.cover n) : Set DiscAut)) (H : Set DiscAut)) :
    ∃ (δ : ∀ n, discDeckGroup (P.cover (n + A.cutoff)))
      (f : ℕ → ℂ → ℂ) (f₀ : unitDisc → ℂ) (t : ℕ → ℝ),
      (∀ n, δ n ≠ 1) ∧ Tendsto (fun n => (δ n).val) atTop (𝓝 1) ∧
      (∀ n (χ : discDeckGroup (P.cover (n + A.cutoff))), χ ≠ 1 →
        ‖((δ n).val.val discZero : ℂ)‖ ≤ ‖(χ.val.val discZero : ℂ)‖) ∧
      (∀ n, AnalyticOnNhd ℂ (f n) (ball 0 1) ∧ InjOn (f n) (ball 0 1) ∧ f n 0 = 0 ∧
        ((f n '' ball (0 : ℂ) 1 = {w : ℂ | -1 < w.im}) ∨
          ∃ height : ℝ, 0 < height ∧ f n '' ball (0 : ℂ) 1 =
            {w : ℂ | -1 < w.im ∧ w.im < height})) ∧
      TendstoLocallyUniformly (fun n (v : unitDisc) => f n v) f₀ atTop ∧
      (∀ v : unitDisc, (f₀ v).im = (c v).im / (c discZero).im - 1) ∧
      Tendsto t atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, 0 < t n ∧ ∀ v : unitDisc,
        f n ((δ n).val.val v) = f n v + (t n : ℂ) := by
  obtain ⟨γ, hγne, hγlim, hγmin, hpowers⟩ := A.prop52_minimizing_deck_power_limits hgeom
  obtain ⟨σ, m, k, hσ, hσU, hk, hpow⟩ := hpowers univ (show (univ : Set DiscAut) ∈ 𝓝 (1 : DiscAut) from univ_mem)
  have hfreeσ := P.limit_deck_fixed_point_free H hgeom σ.val σ.property (fun h => hσ (Subtype.ext h))
  rcases discBoundaryFixedPoints_singleton_or_pair σ.val hfreeσ with ⟨p, hfixed⟩ | ⟨p, q, hpq, hfixed⟩
  · have hp : p ∈ discBoundaryFixedPoints σ.val := by rw [hfixed]; exact mem_singleton _
    let pC : Circle := ⟨(p : ℂ), mem_sphere_zero_iff_norm.mpr hp.1⟩
    have hfixedC : discBoundaryFixedPoints σ.val = {⟨pC, by simp⟩} := hfixed
    obtain ⟨δ, f, t, hδchoice, hδne, hδlim, hδnorm, hf, hconv, hmatch, ht, hshift⟩ :=
      A.prop52_actual_positive_harmonic_parabolic_family hc hgeom σ hσ pC hfixedC γ hγne hγlim
    refine ⟨δ, f, fun v => boundaryCayley pC v - Complex.I, t,
      hδne, hδlim, ?_, hf, hconv, hmatch, ht, hshift⟩
    intro n χ hχ
    rw [hδnorm n]
    exact hγmin n χ hχ
  · have hp : p ∈ discBoundaryFixedPoints σ.val := by rw [hfixed]; exact mem_insert _ _
    have hq : q ∈ discBoundaryFixedPoints σ.val := by rw [hfixed]; exact mem_insert_of_mem _ (mem_singleton _)
    let pC : Circle := ⟨(p : ℂ), mem_sphere_zero_iff_norm.mpr hp.1⟩
    let qC : Circle := ⟨(q : ℂ), mem_sphere_zero_iff_norm.mpr hq.1⟩
    have hpqC : pC ≠ qC := fun h => hpq (Subtype.ext (congrArg (fun r : Circle => (r : ℂ)) h))
    have hfixedC : discBoundaryFixedPoints σ.val = {⟨pC, by simp⟩, ⟨qC, by simp⟩} := hfixed
    obtain ⟨δ, f, f₀, t, hδchoice, hδne, hδlim, hδnorm, hf, hconv, hmatch, ht, hshift⟩ :=
      A.prop52_actual_positive_harmonic_strip_family hc hgeom σ hσ pC qC hpqC hfixedC γ hγne hγlim
    refine ⟨δ, f, f₀, t, hδne, hδlim, ?_, ?_, hconv, hmatch, ht, hshift⟩
    · intro n χ hχ
      rw [hδnorm n]
      exact hγmin n χ hχ
    · intro n
      exact ⟨(hf n).1, (hf n).2.1, (hf n).2.2.1, Or.inr (hf n).2.2.2⟩

end MCWDClassification.PreferredDiscLift.AnnularCoordinateData
