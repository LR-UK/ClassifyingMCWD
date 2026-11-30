module
public import MCWDClassification.AnalyticBankCircleTrimming
public import MCWDClassification.MonotoneBracketRootWindowContinuity
@[expose] public section
noncomputable section
open Set Function Metric Filter
open scoped Topology
namespace MCWDClassification

theorem inverse_axis_bank_offset_continuousAt_of_mem
    (e : OpenPartialHomeomorph ℂ ℂ) (d t h₀ : ℝ)
    (ht : inverseAxisOffsetCoord d h₀ t ∈ e.target) :
    ContinuousAt (fun h => inverseAxisBank e d h t) h₀ := by
  have hc : Continuous (fun h : ℝ => inverseAxisOffsetCoord d h t) := by
    unfold inverseAxisOffsetCoord
    fun_prop
  exact (e.symm.continuousOn.continuousAt (e.open_target.mem_nhds ht)).comp
    (f := fun h => inverseAxisOffsetCoord d h t) hc.continuousAt

/-- Unique actual crossing selectors and physical endpoints are continuous
on a whole CLOSED signed-offset window, as well as at its centre. -/
theorem inverse_axis_banks_coherent_circle_trimming
    (e : OpenPartialHomeomorph ℂ ℂ) (hei : AnalyticOnNhd ℂ e.symm e.target)
    {d a b ρ : ℝ} (hd : d ≠ 0) (hab : a < b) (hρ : 0 < ρ) (p : ℂ)
    (htarget : ∀ t ∈ Icc a b,inverseAxisOffsetCoord d 0 t ∈ e.target)
    (hpos : ∀ t ∈ Icc a b,
      0 < deriv (fun u => ‖inverseAxisBank e d 0 u-p‖^2) t)
    (ha : ‖inverseAxisBank e d 0 a-p‖ < ρ)
    (hb : ρ < ‖inverseAxisBank e d 0 b-p‖) :
    ∃ η : ℝ,0 < η ∧ ∃ τ : ℝ → ℝ,
      ContinuousOn τ (Icc (-η) η) ∧
      ContinuousOn (fun h => inverseAxisBank e d h (τ h)) (Icc (-η) η) ∧
      ContinuousAt τ 0 ∧ ContinuousAt (fun h => inverseAxisBank e d h (τ h)) 0 ∧
      ∀ h : ℝ,|h| ≤ η →
        τ h ∈ Ioo a b ∧ inverseAxisBank e d h (τ h) ∈ sphere p ρ ∧
        inverseAxisBank e d h (τ h) ∈ e.source ∧
        e (inverseAxisBank e d h (τ h)) = inverseAxisOffsetCoord d h (τ h) ∧
        ∀ t ∈ Ioo a b,inverseAxisBank e d h t ∈ sphere p ρ → t = τ h := by
  obtain ⟨η₀,hη₀,hroot⟩ := inverse_axis_banks_unique_circle_intersections
    e hei hd hab hρ p htarget hpos ha hb
  have hex (h : ℝ) : ∃ t : ℝ,|h| ≤ η₀ →
      t ∈ Ioo a b ∧ inverseAxisBank e d h t ∈ sphere p ρ := by
    by_cases hh : |h| ≤ η₀
    · obtain ⟨t,ht,_⟩ := (hroot h hh).2.2
      exact ⟨t,fun _ => ht⟩
    · exact ⟨0,fun h => False.elim (hh h)⟩
  choose τ hτ using hex
  have hτc (h₀ : ℝ) (hh₀ : |h₀| < η₀) : ContinuousAt τ h₀ := by
    apply strictMonoOn_bracket_root_continuousAt_in_open
      (fun h t => ‖inverseAxisBank e d h t-p‖^2) τ (c := ρ^2)
      isOpen_Ioo (abs_lt.mp hh₀)
    · intro t ht
      exact ((inverse_axis_bank_offset_continuousAt_of_mem e d t h₀
        ((hroot h₀ hh₀.le).1 t ht)).sub
        (continuousAt_const : ContinuousAt (fun _ : ℝ => p) h₀)).norm.pow 2
    · intro h hh
      exact (hroot h (abs_lt.mpr hh).le).2.1
    · intro h hh
      have hdata := hτ h (abs_lt.mpr hh).le
      refine ⟨Ioo_subset_Icc_self hdata.1,?_⟩
      have hs := hdata.2
      rw [mem_sphere,dist_eq_norm] at hs
      rw [hs]
  have hpc (h₀ : ℝ) (hh₀ : |h₀| < η₀) :
      ContinuousAt (fun h => inverseAxisBank e d h (τ h)) h₀ := by
    have hcoord : ContinuousAt (fun h => inverseAxisOffsetCoord d h (τ h)) h₀ := by
      have ht := hτc h₀ hh₀
      unfold inverseAxisOffsetCoord
      fun_prop
    have htarget₀ := (hroot h₀ hh₀.le).1 (τ h₀) (Ioo_subset_Icc_self (hτ h₀ hh₀.le).1)
    exact (e.symm.continuousOn.continuousAt (e.open_target.mem_nhds htarget₀)).comp
      (f := fun h => inverseAxisOffsetCoord d h (τ h)) hcoord
  have hhalf (h : ℝ) (hh : h ∈ Icc (- (η₀/2)) (η₀/2)) : |h| < η₀ :=
    (abs_le.mpr hh).trans_lt (half_lt_self hη₀)
  have hzero : |(0 : ℝ)| < η₀ := by simpa using hη₀
  refine ⟨η₀/2,half_pos hη₀,τ,
    fun h hh => (hτc h (hhalf h hh)).continuousWithinAt,
    fun h hh => (hpc h (hhalf h hh)).continuousWithinAt,hτc 0 hzero,hpc 0 hzero,?_⟩
  intro h hh
  have hh₀ := hh.trans (half_le_self hη₀.le)
  have htargetτ := (hroot h hh₀).1 (τ h) (Ioo_subset_Icc_self (hτ h hh₀).1)
  refine ⟨(hτ h hh₀).1,(hτ h hh₀).2,e.map_target htargetτ,e.right_inv htargetτ,?_⟩
  intro t ht hs
  exact (hroot h hh₀).2.2.unique ⟨ht,hs⟩ (hτ h hh₀)
end MCWDClassification
