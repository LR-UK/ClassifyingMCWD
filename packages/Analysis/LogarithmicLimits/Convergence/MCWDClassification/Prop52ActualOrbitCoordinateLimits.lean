module
public import MCWDClassification.Prop52RetainedComplexLimit
public import MCWDClassification.Prop52ActualOrbitHeights

@[expose] public section
open Set Function Filter Topology Metric AreaDeficit.Surfaces
open scoped Topology Manifold
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace MCWDClassification.PreferredDiscLift.AnnularCoordinateData

/-- Uniform imaginary-coordinate convergence for ACTUAL orbit lifts on
every compact initial set. Both bounded lifts and the harmonic comparison
are derived from the retained system, not supplied as convergence hypotheses. -/
theorem prop52_full_coordinate_heights_on_actual_orbits
    {F : HyperbolicSystem} {z : F.U 0} {P : PreferredDiscLift F z}
    {G : ℕ → unitDisc → unitDisc} {H : ClosedSubgroup DiscAut}
    {c : C(unitDisc, ℂ)} (A : AnnularCoordinateData P G H c)
    (u : ∀ n, C(F.U n, ℝ))
    (hu : ∀ n a, u n ((P.cover n).projection a) = (c (G n a)).im)
    (hrec : ∀ n x, u n x = u (n + 1) (F.map n x))
    (f : ℕ → ℂ → ℂ)
    (hconv : TendstoLocallyUniformly (fun n (v : unitDisc) => f n v)
      (fun v : unitDisc => (c v - c discZero) / ((c discZero).im : ℂ)) atTop) :
    ∀ K : Set (F.U 0), IsCompact K → ∃ R : ℝ, 0 < R ∧
      (∀ n x, x ∈ K → ∃ a : unitDisc,
        RiemannDynamics.hyperbolicDistDisk 0 (a : ℂ) ≤ R ∧
        (P.cover (n + A.cutoff)).projection a = F.orbit x (n + A.cutoff)) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ x ∈ K, ∀ a : unitDisc,
        RiemannDynamics.hyperbolicDistDisk 0 (a : ℂ) ≤ R →
        (P.cover (n + A.cutoff)).projection a = F.orbit x (n + A.cutoff) →
        |(f n a).im - (u 0 x / u 0 z - 1)| < ε := by
  have hpos : 0 < (c discZero).im := A.prop52_coordinate_im_pos discZero
  have him := Complex.imCLM.uniformContinuous.comp_tendstoLocallyUniformly hconv
  have him' : TendstoLocallyUniformly (fun n (a : unitDisc) => (f n a).im)
      (fun a : unitDisc => (c a - c discZero).im / (c discZero).im) atTop := by
    simpa only [Function.comp_def, Complex.imCLM_apply, Complex.div_ofReal_im] using him
  have him'' : TendstoLocallyUniformly (fun n (a : unitDisc) => (f n a).im)
      (fun a : unitDisc => (c a).im / (c discZero).im - 1) atTop :=
    him'.congr_right (fun a => by rw [Complex.sub_im, sub_div, div_self hpos.ne'])
  intro K hK
  obtain ⟨R, hR, hcover, hheight⟩ := A.prop52_compact_orbit_lift_heights u hu hrec K hK
  let L : Set unitDisc := {a | RiemannDynamics.hyperbolicDistDisk 0 (a : ℂ) ≤ R}
  have hL : IsCompact L := disc_sublevel_isCompact discZero R
  have hU : TendstoUniformlyOn (fun n (a : unitDisc) => (f n a).im)
      (fun a : unitDisc => (c a).im / (c discZero).im - 1) atTop L :=
    (tendstoLocallyUniformly_iff_forall_isCompact.mp him'') L hL
  refine ⟨R, hR, fun n x hx => hcover (n + A.cutoff) x hx, ?_⟩
  intro ε hε
  have hlate := (tendsto_add_atTop_nat A.cutoff).eventually (hheight (ε / 2) (half_pos hε))
  filter_upwards [(Metric.tendstoUniformlyOn_iff.mp hU) (ε / 2) (half_pos hε), hlate] with n hn huN
  intro x hx a ha hpa
  have h1 : |(f n a).im - ((c a).im / (c discZero).im - 1)| < ε / 2 := by
    simpa only [Real.dist_eq, abs_sub_comm] using hn a ha
  have h2 : |((c a).im / (c discZero).im - 1) - (u 0 x / u 0 z - 1)| < ε / 2 := by
    simpa only [A.prop52_base_height_eq u hu hrec] using huN x hx a ha hpa
  calc
    |(f n a).im - (u 0 x / u 0 z - 1)| ≤
        |(f n a).im - ((c a).im / (c discZero).im - 1)| +
          |((c a).im / (c discZero).im - 1) - (u 0 x / u 0 z - 1)| := abs_sub_le _ _ _
    _ < ε := by linarith

/-- Actual normalized full coordinates in both branches, positive
minimizing-generator periods, and the author's locally uniform harmonic
height limit on bounded actual orbit lifts are obtained simultaneously. -/
theorem prop52_exists_full_coordinates_with_compact_orbit_heights
    {F : HyperbolicSystem} {z : F.U 0} {P : PreferredDiscLift F z}
    {G : ℕ → unitDisc → unitDisc} {H : ClosedSubgroup DiscAut}
    {c : C(unitDisc, ℂ)} (A : AnnularCoordinateData P G H c)
    (hc : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) c)
    (hgeom : EventuallyGeometricallyConverges
      (fun n => (discDeckGroup (P.cover n) : Set DiscAut)) (H : Set DiscAut))
    (u : ∀ n, C(F.U n, ℝ))
    (hu : ∀ n a, u n ((P.cover n).projection a) = (c (G n a)).im)
    (hrec : ∀ n x, u n x = u (n + 1) (F.map n x)) :
    ∃ (δ : ∀ n, discDeckGroup (P.cover (n + A.cutoff))) (f : ℕ → ℂ → ℂ) (t : ℕ → ℝ),
      (∀ n, δ n ≠ 1) ∧ Tendsto (fun n => (δ n).val) atTop (𝓝 1) ∧
      (∀ n (χ : discDeckGroup (P.cover (n + A.cutoff))), χ ≠ 1 →
        ‖((δ n).val.val discZero : ℂ)‖ ≤ ‖(χ.val.val discZero : ℂ)‖) ∧
      (∀ n, AnalyticOnNhd ℂ (f n) (ball 0 1) ∧ InjOn (f n) (ball 0 1) ∧ f n 0 = 0 ∧
        ((f n '' ball (0 : ℂ) 1 = {w : ℂ | -1 < w.im}) ∨
          ∃ height : ℝ, 0 < height ∧ f n '' ball (0 : ℂ) 1 = {w : ℂ | -1 < w.im ∧ w.im < height})) ∧
      TendstoLocallyUniformly (fun n (v : unitDisc) => f n v)
        (fun v : unitDisc => (c v - c discZero) / ((c discZero).im : ℂ)) atTop ∧
      Tendsto t atTop (𝓝 0) ∧
      (∀ᶠ n in atTop, 0 < t n ∧ ∀ v : unitDisc, f n ((δ n).val.val v) = f n v + (t n : ℂ)) ∧
      ∀ K : Set (F.U 0), IsCompact K → ∃ R : ℝ, 0 < R ∧
        (∀ n x, x ∈ K → ∃ a : unitDisc, RiemannDynamics.hyperbolicDistDisk 0 (a : ℂ) ≤ R ∧
          (P.cover (n + A.cutoff)).projection a = F.orbit x (n + A.cutoff)) ∧
        ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ x ∈ K, ∀ a : unitDisc,
          RiemannDynamics.hyperbolicDistDisk 0 (a : ℂ) ≤ R →
          (P.cover (n + A.cutoff)).projection a = F.orbit x (n + A.cutoff) →
          |(f n a).im - (u 0 x / u 0 z - 1)| < ε := by
  obtain ⟨δ, f, t, hδne, hδlim, hδmin, hf, hconv, ht, hshift⟩ :=
    A.prop52_exists_retained_normalized_full_coordinates hc hgeom
  exact ⟨δ, f, t, hδne, hδlim, hδmin, hf, hconv, ht, hshift,
    A.prop52_full_coordinate_heights_on_actual_orbits u hu hrec f hconv⟩

end MCWDClassification.PreferredDiscLift.AnnularCoordinateData


