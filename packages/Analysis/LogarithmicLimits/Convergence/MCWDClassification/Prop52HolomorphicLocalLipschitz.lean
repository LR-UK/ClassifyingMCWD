module
public import MCWDClassification.Prop52VaryingDomainComposition
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Complex.LocallyUniformLimit

@[expose] public section
open Set Function Filter Metric
open scoped Topology
noncomputable section
namespace MCWDClassification

/-- A genuine locally uniform holomorphic limit gives one uniform local
Lipschitz bound. This reuses Mathlib derivative convergence and mean value;
it supplies the actual shrinking-anchor bounds without a distortion theorem. -/
theorem prop52_uniform_local_lipschitz_of_holomorphic_limit
    {U : Set ℂ} (hU : IsOpen U) (h0 : (0 : ℂ) ∈ U)
    (f : ℕ → ℂ → ℂ) (g : ℂ → ℂ)
    (hf : ∀ᶠ n in atTop, DifferentiableOn ℂ (f n) U)
    (hg : AnalyticOnNhd ℂ g U)
    (hconv : TendstoLocallyUniformlyOn f g atTop U) :
    ∃ r M : ℝ, 0 < r ∧ 0 < M ∧ closedBall (0 : ℂ) r ⊆ U ∧
      ∀ᶠ n in atTop, ∀ z ∈ closedBall (0 : ℂ) r,
        ‖f n z-f n 0‖ ≤ M*‖z‖ := by
  obtain ⟨R,hR,hRU⟩ := Metric.isOpen_iff.mp hU 0 h0
  let r : ℝ := R/2
  have hr : 0 < r := half_pos hR
  have hKU : closedBall (0 : ℂ) r ⊆ U :=
    fun z hz => hRU ((mem_closedBall.mp hz).trans_lt (half_lt_self hR))
  have hK : IsCompact (closedBall (0 : ℂ) r) := isCompact_closedBall _ _
  have hKne : (closedBall (0 : ℂ) r).Nonempty := ⟨0, mem_closedBall_self hr.le⟩
  obtain ⟨a,ha,hmax⟩ := hK.exists_isMaxOn hKne (hg.deriv.continuousOn.mono hKU).norm
  let M : ℝ := ‖deriv g a‖+1
  have hM : 0 < M := by dsimp [M]; positivity
  have hdconv := hconv.deriv hf hU
  have hdU := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK).mp
    (hdconv.mono hKU)
  refine ⟨r,M,hr,hM,hKU,?_⟩
  filter_upwards [hf,(Metric.tendstoUniformlyOn_iff.mp hdU) 1 zero_lt_one] with n hn hd
  have hbound (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) r) : ‖deriv (f n) z‖ ≤ M := by
    have hdist := hd z hz
    have htri := dist_triangle (deriv (f n) z) (deriv g z) 0
    rw [dist_zero_right,dist_zero_right,dist_comm (deriv (f n) z)] at htri
    have hm : ‖deriv g z‖ ≤ ‖deriv g a‖ := hmax hz
    change dist (deriv g z) (deriv (f n) z) < 1 at hdist
    dsimp only [M]
    linarith
  intro z hz
  have h := (convex_closedBall (0 : ℂ) r).norm_image_sub_le_of_norm_deriv_le
    (fun w hw => (hn w (hKU hw)).differentiableAt (hU.mem_nhds (hKU hw)))
    hbound (mem_closedBall_self hr.le) hz
  simpa only [sub_zero] using h
end MCWDClassification
