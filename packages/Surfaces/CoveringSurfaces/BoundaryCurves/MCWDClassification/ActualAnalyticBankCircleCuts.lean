module
public import MCWDClassification.AnalyticTransverseCircleBrackets
public import MCWDClassification.AnalyticBankCircleTrimming
@[expose] public section
noncomputable section
open Set Filter Function Metric
open scoped Topology
namespace MCWDClassification

/-- Actual inverse-axis half-branches admit transverse bank cuts at EVERY
sufficiently small positive vertex radius. Initial velocity and the entire
positive radial bracket are DERIVED from the original analytic chart. -/
theorem actual_inverse_axis_banks_small_circle_cuts
    (e : OpenPartialHomeomorph ℂ ℂ) (hei : AnalyticOnNhd ℂ e.symm e.target)
    {d t₀ B : ℝ} (hd : d ≠ 0) (hB : 0 < B)
    (ht₀ : inverseAxisOffsetCoord d 0 t₀ ∈ e.target) :
    ∃ R : ℝ,0 < R ∧ ∀ ρ ∈ Ioo 0 R,
      ∃ (a t b η : ℝ) (τ : ℝ → ℝ),
        t₀ < a ∧ a < t ∧ t < b ∧ b < t₀+B ∧ 0 < η ∧ τ 0 = t ∧
        ContinuousAt τ 0 ∧
        ContinuousAt (fun h => inverseAxisBank e d h (τ h)) 0 ∧
        (∀ u ∈ Icc a b,0 < deriv
          (fun v => ‖inverseAxisBank e d 0 v-inverseAxisBank e d 0 t₀‖^2) u) ∧
        ∀ h : ℝ,|h| ≤ η →
          τ h ∈ Ioo a b ∧
          inverseAxisBank e d h (τ h) ∈ sphere (inverseAxisBank e d 0 t₀) ρ ∧
          inverseAxisBank e d h (τ h) ∈ e.source ∧
          e (inverseAxisBank e d h (τ h)) = inverseAxisOffsetCoord d h (τ h) ∧
          ∀ u ∈ Ioo a b,inverseAxisBank e d h u ∈ sphere (inverseAxisBank e d 0 t₀) ρ →
            u = τ h := by
  have hc : Continuous (inverseAxisOffsetCoord d 0) := by
    unfold inverseAxisOffsetCoord
    fun_prop
  have hev : ∀ᶠ t in 𝓝 t₀,inverseAxisOffsetCoord d 0 t ∈ e.target :=
    hc.continuousAt.preimage_mem_nhds (e.open_target.mem_nhds ht₀)
  obtain ⟨ε,hε,hεt⟩ := Metric.mem_nhds_iff.mp hev
  let B₀ := min B (ε/2)
  have hB₀ : 0 < B₀ := lt_min hB (half_pos hε)
  have htarget (u : ℝ) (hu : u ∈ Icc t₀ (t₀+B₀)) :
      inverseAxisOffsetCoord d 0 u ∈ e.target := by
    apply hεt
    rw [mem_ball,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hu.1)]
    exact (show u-t₀ ≤ B₀ by linarith [hu.2]).trans_lt
      ((min_le_right B (ε/2)).trans_lt (half_lt_self hε))
  obtain ⟨ha,_,hdv⟩ := inverse_axis_offset_bank_regular e hei hd ht₀
  obtain ⟨r,R,hr,hrB,hR,_,_,_,hhit⟩ := analytic_branch_transverse_circle_brackets ha hdv hB₀
  refine ⟨R,hR,?_⟩
  intro ρ hρ
  obtain ⟨a,t,b,h₀a,hat,htb,hbr,hts,hla,hlb,hpos,_⟩ := hhit ρ hρ
  have htargetab : ∀ u ∈ Icc a b,inverseAxisOffsetCoord d 0 u ∈ e.target := by
    intro u hu
    apply htarget
    exact ⟨h₀a.le.trans hu.1,hu.2.trans (hbr.le.trans (by linarith))⟩
  obtain ⟨η,hη,τ,hτc,hpc,hdata⟩ := inverse_axis_banks_continuous_circle_trimming
    e hei hd (hat.trans htb) hρ.1 (inverseAxisBank e d 0 t₀) htargetab hpos hla hlb
  have hzero : |(0 : ℝ)| ≤ η := by simpa using hη.le
  have hτ₀ : τ 0 = t := ((hdata 0 hzero).2.2.2.2 t ⟨hat,htb⟩ hts).symm
  refine ⟨a,t,b,η,τ,h₀a,hat,htb,?_,hη,hτ₀,hτc,hpc,hpos,hdata⟩
  exact hbr.trans_le (by linarith [hrB,min_le_left B (ε/2)])
end MCWDClassification
