module
public import MCWDClassification.Prop52ParabolicStageCoordinates

@[expose] public section
open Set Function Filter Topology Metric AreaDeficit.Surfaces
open scoped Topology Manifold
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace MCWDClassification.PreferredDiscLift.AnnularCoordinateData

/-- The converging ACTUAL parabolic candidates are full normalized strip
or half-plane coordinates, and their SAME actual late nonzero deck periods
tend to0. Finite parabolic stages and hyperbolic coalescing stages are both
handled by the proved finite-stage coordinate identities. -/
theorem prop52_actual_parabolic_full_coordinate_family
    {F : HyperbolicSystem} {z : F.U 0} {P : PreferredDiscLift F z}
    {G : ℕ → unitDisc → unitDisc} {H : ClosedSubgroup DiscAut}
    {c : C(unitDisc, ℂ)} (A : AnnularCoordinateData P G H c)
    (hgeom : EventuallyGeometricallyConverges
      (fun n => (discDeckGroup (P.cover n) : Set DiscAut)) (H : Set DiscAut))
    (σ : H) (hσ : σ ≠ 1) (p : Circle)
    (hfixed : discBoundaryFixedPoints σ.val = {⟨p, by simp⟩})
    (γ : ∀ n, discDeckGroup (P.cover (n + A.cutoff)))
    (hne : ∀ n, γ n ≠ 1) (hγ : Tendsto (fun n => (γ n).val) atTop (𝓝 1)) :
    ∃ (f : ℕ → ℂ → ℂ) (t : ℕ → ℝ),
      (∀ n, AnalyticOnNhd ℂ (f n) (ball 0 1) ∧ InjOn (f n) (ball 0 1) ∧ f n 0 = 0 ∧
        ((f n '' ball (0 : ℂ) 1 = {w : ℂ | -1 < w.im}) ∨
          ∃ height : ℝ, 0 < height ∧ f n '' ball (0 : ℂ) 1 =
            {w : ℂ | -1 < w.im ∧ w.im < height})) ∧
      TendstoLocallyUniformly (fun n (v : unitDisc) => f n v)
        (fun v : unitDisc => boundaryCayley p v - Complex.I) atTop ∧
      Tendsto t atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, t n ≠ 0 ∧ ∀ v : unitDisc,
        f n ((γ n).val.val v) = f n v + (t n : ℂ) := by
  obtain ⟨a, b, hpair, hcentre, ha, hb, hpos, hscale, hconv⟩ :=
    A.prop52_actual_parabolic_coordinate_candidates_converge hgeom σ hσ p hfixed γ hne hγ
  let x (n : ℕ) := (boundaryCayley (a n) (b n : ℂ)).re
  let ε (n : ℕ) := -(x n)⁻¹
  let f (n : ℕ) (v : ℂ) := if ε n = 0 then boundaryCayley (a n) v - Complex.I else
    (boundaryStrip (a n) (x n) v - boundaryStrip (a n) (x n) 0) /
      ((boundaryStrip (a n) (x n) 0).im : ℂ)
  have hstage (n : ℕ) := prop52_parabolic_stage_coordinate_geometry
    (P.cover (n + A.cutoff)) (γ n) (hne n) (a n) (b n) (hpair n) (hcentre n)
  have hf (n : ℕ) : AnalyticOnNhd ℂ (f n) (ball 0 1) ∧ InjOn (f n) (ball 0 1) ∧ f n 0 = 0 ∧
      ((f n '' ball (0 : ℂ) 1 = {w : ℂ | -1 < w.im}) ∨
        ∃ height : ℝ, 0 < height ∧ f n '' ball (0 : ℂ) 1 =
          {w : ℂ | -1 < w.im ∧ w.im < height}) := (hstage n).1
  have hFconv : TendstoLocallyUniformly (fun n (v : unitDisc) => f n v)
      (fun v : unitDisc => boundaryCayley p v - Complex.I) atTop := by
    apply hconv.congr
    intro n v
    exact ((hstage n).2.1 v).symm
  let t (n : ℕ) := (f n ((γ n).val.val discZero)).re
  have hlower (n : ℕ) (v : ℂ) (hv : v ∈ ball 0 1) : -1 ≤ (f n v).im := by
    have hm : f n v ∈ f n '' ball (0 : ℂ) 1 := mem_image_of_mem (f n) hv
    rcases (hf n).2.2.2 with hhalf | ⟨height, hheight, himage⟩
    · rw [hhalf] at hm
      exact hm.le
    · rw [himage] at hm
      exact hm.1.le
  have hγzero : Tendsto (fun n => ((γ n).val.val discZero : ℂ)) atTop (𝓝 (0 : ℂ)) := by
    have h := continuous_subtype_val.continuousAt.tendsto.comp
      ((continuous_discAut_eval discZero).continuousAt.tendsto.comp hγ)
    change Tendsto (fun n => ((γ n).val.val discZero : ℂ)) atTop (𝓝 (0 : ℂ)) at h
    exact h
  have hsmall := prop52_normalized_coordinates_tendsto_at_moving_zero f
    (fun n => (hf n).1.differentiableOn) (fun n => (hf n).2.2.1) hlower
    (fun n => ((γ n).val.val discZero : ℂ)) (fun n => ((γ n).val.val discZero).property) hγzero
  have ht : Tendsto t atTop (𝓝 (0 : ℝ)) := by
    simpa only [t, Function.comp_def, Complex.zero_re] using
      Complex.continuous_re.continuousAt.tendsto.comp hsmall
  have hpne : (p : ℂ) ≠ 0 := norm_ne_zero_iff.mp (by simp)
  have hpSum : (p : ℂ) + (p : ℂ) ≠ 0 := by
    simpa only [two_mul] using mul_ne_zero (by norm_num : (2 : ℂ) ≠ 0) hpne
  have hsum : Tendsto (fun n => (a n : ℂ) + (b n : ℂ)) atTop (𝓝 ((p : ℂ) + (p : ℂ))) :=
    (continuous_subtype_val.continuousAt.tendsto.comp ha).add
      (continuous_subtype_val.continuousAt.tendsto.comp hb)
  have hlate : ∀ᶠ n in atTop, (a n : ℂ) + (b n : ℂ) ≠ 0 :=
    hsum.eventually (isClosed_singleton.isOpen_compl.mem_nhds hpSum)
  refine ⟨f, t, hf, hFconv, ht, ?_⟩
  filter_upwards [hlate] with n hn
  obtain ⟨s, hsne, hs⟩ := (hstage n).2.2 hn
  have hs' : ∀ v : unitDisc, f n ((γ n).val.val v) = f n v + (s : ℂ) := hs
  have hts : t n = s := by
    have h : f n ((γ n).val.val discZero) = f n 0 + (s : ℂ) := hs' discZero
    have hzero : f n 0 = 0 := (hf n).2.2.1
    rw [hzero, zero_add] at h
    change (f n ((γ n).val.val discZero)).re = s
    simpa only [Complex.ofReal_re] using congrArg Complex.re h
  exact ⟨by rw [hts]; exact hsne, fun v => by rw [hts]; exact hs' v⟩

end MCWDClassification.PreferredDiscLift.AnnularCoordinateData
