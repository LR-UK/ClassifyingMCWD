module
public import MCWDClassification.AnalyticBankCircleIntersections
public import MCWDClassification.MonotoneBracketRootContinuity
@[expose] public section
noncomputable section
open Set Function Metric Filter
open scoped Topology
namespace MCWDClassification

/-- Actual bank endpoints on one fixed transverse vertex circle, with a common
offset size and convergence to the ORIGINAL zero-bank endpoint. The selector
is used only on the derived small-offset interval; its extension outside that
interval has no geometric significance. -/
theorem inverse_axis_banks_continuous_circle_trimming
    (e : OpenPartialHomeomorph ℂ ℂ) (hei : AnalyticOnNhd ℂ e.symm e.target)
    {d a b ρ : ℝ} (hd : d ≠ 0) (hab : a < b) (hρ : 0 < ρ) (p : ℂ)
    (htarget : ∀ t ∈ Icc a b,inverseAxisOffsetCoord d 0 t ∈ e.target)
    (hpos : ∀ t ∈ Icc a b,
      0 < deriv (fun u => ‖inverseAxisBank e d 0 u-p‖^2) t)
    (ha : ‖inverseAxisBank e d 0 a-p‖ < ρ)
    (hb : ρ < ‖inverseAxisBank e d 0 b-p‖) :
    ∃ η : ℝ,0 < η ∧ ∃ τ : ℝ → ℝ,
      ContinuousAt τ 0 ∧
      ContinuousAt (fun h => inverseAxisBank e d h (τ h)) 0 ∧
      ∀ h : ℝ,|h| ≤ η →
        τ h ∈ Ioo a b ∧
        inverseAxisBank e d h (τ h) ∈ sphere p ρ ∧
        inverseAxisBank e d h (τ h) ∈ e.source ∧
        e (inverseAxisBank e d h (τ h)) = inverseAxisOffsetCoord d h (τ h) ∧
        (∀ t ∈ Ioo a b,inverseAxisBank e d h t ∈ sphere p ρ → t = τ h) := by
  obtain ⟨η,hη,hroot⟩ := inverse_axis_banks_unique_circle_intersections
    e hei hd hab hρ p htarget hpos ha hb
  have hex (h : ℝ) : ∃ t : ℝ,|h| ≤ η →
      t ∈ Ioo a b ∧ inverseAxisBank e d h t ∈ sphere p ρ := by
    by_cases hh : |h| ≤ η
    · obtain ⟨t,ht,_⟩ := (hroot h hh).2.2
      exact ⟨t,fun _ => ht⟩
    · exact ⟨0,fun h => False.elim (hh h)⟩
  choose τ hτ using hex
  have hτcont : ContinuousAt τ 0 := by
    apply strictMonoOn_bracket_root_continuousAt
      (fun h t => ‖inverseAxisBank e d h t-p‖^2) τ (c := ρ^2) hη
    · intro t ht
      exact ((inverse_axis_bank_offset_continuousAt e d t (htarget t ht)).sub
        (continuousAt_const : ContinuousAt (fun _ : ℝ => p) 0)).norm.pow 2
    · intro h hh
      exact (hroot h hh).2.1
    · intro h hh
      refine ⟨Ioo_subset_Icc_self (hτ h hh).1,?_⟩
      have hs := (hτ h hh).2
      rw [mem_sphere,dist_eq_norm] at hs
      rw [hs]
  have hzero : |(0 : ℝ)| ≤ η := by simpa using hη.le
  have htzero := htarget (τ 0) (Ioo_subset_Icc_self (hτ 0 hzero).1)
  have hcoord : ContinuousAt (fun h => inverseAxisOffsetCoord d h (τ h)) 0 := by
    unfold inverseAxisOffsetCoord
    fun_prop
  have hpoint : ContinuousAt (fun h => inverseAxisBank e d h (τ h)) 0 :=
    (e.symm.continuousOn.continuousAt (e.open_target.mem_nhds htzero)).comp
      (f := fun h => inverseAxisOffsetCoord d h (τ h)) hcoord
  refine ⟨η,hη,τ,hτcont,hpoint,?_⟩
  intro h hh
  have htargetτ := (hroot h hh).1 (τ h) (Ioo_subset_Icc_self (hτ h hh).1)
  refine ⟨(hτ h hh).1,(hτ h hh).2,e.map_target htargetτ,e.right_inv htargetτ,?_⟩
  intro t ht hs
  exact (hroot h hh).2.2.unique ⟨ht,hs⟩ (hτ h hh)
end MCWDClassification
