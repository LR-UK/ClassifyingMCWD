module
public import MCWDClassification.SystemGreenExistence
public import MCWDClassification.VanishingPotentialEnds

@[expose] public section
open Set Metric Filter Topology InnerProductSpace
open scoped Manifold ContDiff
namespace MCWDClassification
open RiemannDynamics
variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
  [T2Space M] [ConnectedSpace M] [IsManifold 𝓘(ℂ) ω M] [NoncompactSpace M]

/-- The logarithmic pole exceeds every real bound on a punctured neighbourhood. -/
theorem eventually_greenEnvelope_gt {p : M} (hG : HasGreenFunction p) (A : ℝ) :
    ∀ᶠ x in 𝓝 p, x ≠ p → A < greenEnvelope p x := by
  obtain ⟨r, hr, _, h, hh, heq⟩ := exists_harmonic_pole_extension hG
  let e := chartAt ℂ p
  let c := e p
  have hp : p ∈ e.source := mem_chart_source ℂ p
  have he : ContinuousAt e p := e.continuousAt hp
  have hhc : ContinuousAt h c := (hh c (mem_ball_self hr)).1.continuousAt
  have hcomp : ContinuousAt (fun x => h (e x)) p := hhc.comp he
  have hlow : ∀ᶠ x in 𝓝 p, h c - 1 < h (e x) :=
    hcomp.eventually (lt_mem_nhds (sub_one_lt (h c)))
  have hball : ∀ᶠ x in 𝓝 p, e x ∈ ball c r :=
    he.eventually (isOpen_ball.mem_nhds (mem_ball_self hr))
  have hnorm : ContinuousAt (fun x => ‖e x - c‖) p :=
    (he.sub continuousAt_const).norm
  have hsmall : ∀ᶠ x in 𝓝 p, ‖e x - c‖ < Real.exp (h c - 1 - A) := by
    exact hnorm.eventually (p := fun t : ℝ => t < Real.exp (h c - 1 - A))
      (gt_mem_nhds (by simpa [c] using Real.exp_pos (h c - 1 - A)))
  filter_upwards [e.open_source.mem_nhds hp, hlow, hball, hsmall] with x hx hl hb hs
  intro hxp
  have hxc : e x ≠ c := fun heq => hxp (e.injOn hx hp heq)
  have hlog : Real.log ‖e x - c‖ < h c - 1 - A :=
    (Real.log_lt_iff_lt_exp (norm_pos_iff.mpr (sub_ne_zero.mpr hxc))).mpr hs
  have hid := heq (e x) ⟨hb, hxc⟩
  change h (e x) = greenEnvelope p (e.symm (e x)) + Real.log ‖e x - c‖ at hid
  rw [e.left_inv hx] at hid
  linarith

/-- A bounded positive version of the Green potential, with the pole filled by one. -/
noncomputable def truncatedGreenPotential (p x : M) : ℝ :=
  open scoped Classical in
  if x = p then 1 else min 1 (greenEnvelope p x)

theorem truncatedGreenPotential_pos {p : M} (hG : HasGreenFunction p) (x : M) :
    0 < truncatedGreenPotential p x := by
  classical
  by_cases hx : x = p
  · simp [truncatedGreenPotential, hx]
  · simpa [truncatedGreenPotential, hx] using
      lt_min (zero_lt_one : (0 : ℝ) < 1) (greenEnvelope_pos hG x hx)

theorem continuous_truncatedGreenPotential {p : M} (hG : HasGreenFunction p) :
    Continuous (truncatedGreenPotential p) := by
  classical
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases hx : x = p
  · subst x
    have heq : truncatedGreenPotential p =ᶠ[𝓝 p] (fun _ => (1 : ℝ)) := by
      filter_upwards [eventually_greenEnvelope_gt hG 1] with y hy
      by_cases hyp : y = p
      · simp [truncatedGreenPotential, hyp]
      · simp [truncatedGreenPotential, hyp, min_eq_left (hy hyp).le]
    exact heq.continuousAt
  · have hc : ContinuousAt (greenEnvelope p) x :=
      ((mharmonicOn_greenEnvelope hG).1 x hx).continuousAt
    have hcmin : ContinuousAt (fun y => min (1 : ℝ) (greenEnvelope p y)) x :=
      continuousAt_const.min hc
    apply ContinuousAt.congr_of_eventuallyEq hcmin
    filter_upwards [isOpen_compl_singleton.mem_nhds hx] with y hy
    have hyp : y ≠ p := hy
    simp [truncatedGreenPotential, hyp]

/-- Scalar vanishing of this continuous Green truncation gives compact escape. -/
theorem escapes_compacts_of_truncatedGreen_tendsto_zero
    {B : Type*} {p : M} (hG : HasGreenFunction p) (γ : B → M) (l : Filter B)
    (hlim : Tendsto (truncatedGreenPotential p ∘ γ) l (𝓝 0)) :
    ∀ K, IsCompact K → ∀ᶠ b in l, γ b ∉ K :=
  escapes_compacts_of_positive_tendsto_zero _ (continuous_truncatedGreenPotential hG)
    (truncatedGreenPotential_pos hG) γ l hlim

end MCWDClassification
