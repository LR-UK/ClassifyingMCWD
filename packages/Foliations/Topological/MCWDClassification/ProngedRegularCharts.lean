module
public import MCWDClassification.ProngedLocalRoots
public import MCWDClassification.ProngedModelHeights
public import MCWDClassification.ProngedPowerCharts
/-! # Regular charts away from singular pronged levels

Source: source/MCWD.pdf, singular-foliation preliminaries and the author's
local separation argument for uniqueness. Supporting coordinate and
connected-path facts do not assume harmonicity of competing foliations.
-/
@[expose] public section
open Set Filter
open scoped Topology
noncomputable section
namespace MCWDClassification.ProngedModels

/-- Away from the singular height, the prescribed pronged relation has a
local holomorphic regular coordinate. -/
theorem exists_holomorphic_regular_neighbourhood
    {m : ℕ} (hm : 0 < m) {z : ℂ} (hz : z ∈ prongDomain m)
    (hh : quotientHeight (z ^ m) ≠ 0) :
    ∃ (q : ℂ → ℂ) (V : Set ℂ), IsOpen V ∧ z ∈ V ∧ V ⊆ prongDomain m ∧
      AnalyticOnNhd ℂ q V ∧ deriv q z ≠ 0 ∧
      ∀ y ∈ V, ∀ w ∈ V, w ∈ rawProngLevel m y ↔ (q w).im = (q y).im := by
  obtain ⟨a, haQ, ha⟩ := hz
  change a ^ 2 = z ^ m at ha
  have haim : a.im ≠ 0 := by
    intro h
    apply hh
    rw [← ha, quotientHeight_square, h]
    ring
  have hz0 : z ≠ 0 := by
    intro h
    apply hh
    simp [h, zero_pow (Nat.ne_of_gt hm), quotientHeight]
  obtain ⟨q, hq, hqa, hdq, hroot⟩ :=
    exists_local_square_root_of_power hm hz0 ha
  have hqaQ : q z ∈ modelSquare := hqa ▸ haQ
  have hqim : 0 < (q z).im * a.im := by
    rw [hqa]
    exact mul_self_pos.mpr haim
  have hsign : ∀ᶠ w in 𝓝 z, 0 < (q w).im * a.im :=
    ((Complex.continuous_im.continuousAt.comp hq.continuousAt).mul_const a.im).eventually (Ioi_mem_nhds hqim)
  have hQ : ∀ᶠ w in 𝓝 z, q w ∈ modelSquare :=
    hq.continuousAt.eventually_mem (isOpen_modelSquare.mem_nhds hqaQ)
  have hD : ∀ᶠ w in 𝓝 z, w ∈ prongDomain m :=
    (isOpen_prongDomain m).mem_nhds ⟨a, haQ, ha⟩
  have hN : {w | w ∈ prongDomain m ∧ AnalyticAt ℂ q w ∧
      (q w) ^ 2 = w ^ m ∧ q w ∈ modelSquare ∧ 0 < (q w).im * a.im} ∈ 𝓝 z := by
    filter_upwards [hD, hq.eventually_analyticAt, hroot, hQ, hsign] with w hwD hwA hwr hwQ hws
    exact ⟨hwD, hwA, hwr, hwQ, hws⟩
  obtain ⟨V, hVsub, hVopen, hzV⟩ := mem_nhds_iff.mp hN
  refine ⟨q, V, hVopen, hzV, fun w hw => (hVsub hw).1,
    fun w hw => (hVsub hw).2.1, hdq, ?_⟩
  intro y hy w hw
  have hy' := hVsub hy
  have hw' := hVsub hw
  rw [rawProngLevel_eq_height m hy'.1, mem_inter_iff, mem_ofPred_eq,
    and_iff_right hw'.1, ← hy'.2.2.1, ← hw'.2.2.1,
    quotientHeight_square, quotientHeight_square]
  constructor
  · intro heq
    have hyS := hy'.2.2.2.2
    have hwS := hw'.2.2.2.2
    rcases lt_or_gt_of_ne haim with haN | haP
    · have hyN : (q y).im < 0 := by nlinarith
      have hwN : (q w).im < 0 := by nlinarith
      nlinarith [sq_nonneg ((q w).im - (q y).im)]
    · have hyP : 0 < (q y).im := by nlinarith
      have hwP : 0 < (q w).im := by nlinarith
      nlinarith [sq_nonneg ((q w).im - (q y).im)]
  · intro heq
    rw [heq]


/-- A nonzero-height point of any pronged model has an ordinary
horizontal-square chart for all its local plaques. -/
theorem exists_regular_pronged_chart
    {m : ℕ} (hm : 0 < m) {z : ℂ} (hz : z ∈ prongDomain m)
    (hh : quotientHeight (z ^ m) ≠ 0) :
    ∃ e : OpenPartialHomeomorph ℂ ℂ,
      z ∈ e.source ∧ e z = 0 ∧ e.target = modelSquare ∧
      e.source ⊆ prongDomain m ∧
      ∀ y ∈ e.source,
        e '' pathComponentIn (rawProngLevel m y ∩ e.source) y =
          modelSquare ∩ {w | w.im = (e y).im} := by
  obtain ⟨q, V, hVo, hzV, hVD, hq, hdq, hrel⟩ :=
    exists_holomorphic_regular_neighbourhood hm hz hh
  obtain ⟨e, hze, he0, het, hes, hchart⟩ :=
    MCWDClassification.exists_regular_holomorphic_chart_within q z (hq z hzV) hdq V hVo hzV
  refine ⟨e, hze, he0, het, hes.trans hVD, ?_⟩
  intro y hy
  have hset : rawProngLevel m y ∩ e.source =
      {w | (q w).im = (q y).im} ∩ e.source := by
    ext w
    constructor
    · intro hw
      exact ⟨(hrel y (hes hy) w (hes hw.2)).mp hw.1, hw.2⟩
    · intro hw
      exact ⟨(hrel y (hes hy) w (hes hw.2)).mpr hw.1, hw.2⟩
  rw [hset]
  exact hchart y hy

end MCWDClassification.ProngedModels
