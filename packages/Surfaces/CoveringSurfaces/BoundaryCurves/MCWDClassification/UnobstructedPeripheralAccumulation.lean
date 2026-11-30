module
public import MCWDClassification.RetainedSelectedPeripheralGerms
public import MCWDClassification.UnobstructedPeripheralFrontierCharts
@[expose] public section
noncomputable section
open Set Function Metric Filter
open scoped Topology
namespace MCWDClassification
/-- An ORIGINAL peripheral open edge outside the closed obstacle supplies
other actual inner-frontier/peripheral points in every neighborhood. The
points retain the original inverse-axis parameters; no no-isolated-contact
hypothesis is assumed. -/
theorem retained_unobstructed_peripheral_frontier_accumulation
    {S Ω W K : Set ℂ} (hK : IsClosed K)
    (γ : ℝ → S) (e : OpenPartialHomeomorph ℂ ℂ)
    (hei : AnalyticOnNhd ℂ e.symm e.target)
    (d a b : ℝ) (hd : d ≠ 0)
    (htarget : ∀ t ∈ Icc a b,(((d*t : ℝ) : ℂ)*Complex.I) ∈ e.target)
    (hparam : ∀ t ∈ Icc a b,(γ t : ℂ) = e.symm (((d*t : ℝ) : ℂ)*Complex.I))
    (hselected : ∀ t ∈ Ioo a b,(γ t : ℂ) ∈ frontier W)
    (hper : ∀ t ∈ Ioo a b,(γ t : ℂ) ∈ frontier Ω)
    {t : ℝ} (htt : t ∈ Ioo a b) (hpK : (γ t : ℂ) ∉ K) :
    (γ t : ℂ) ∈ closure ((frontier (W \ K) ∩ frontier Ω) \ {(γ t : ℂ)}) := by
  have ht (u : ℝ) (hu : u ∈ Icc a b) : inverseAxisOffsetCoord d 0 u ∈ e.target := by
    simpa only [inverseAxisOffsetCoord,Complex.ofReal_zero,zero_add] using htarget u hu
  have hp (u : ℝ) (hu : u ∈ Icc a b) : (γ u : ℂ) = inverseAxisBank e d 0 u := by
    simpa only [inverseAxisBank,inverseAxisOffsetCoord,Complex.ofReal_zero,zero_add] using hparam u hu
  have hct : ContinuousAt (inverseAxisBank e d 0) t :=
    (inverse_axis_offset_bank_regular e hei hd (ht t (Ioo_subset_Icc_self htt))).1.continuousAt
  apply _root_.mem_closure_iff.mpr
  intro O hO hpO
  have hN : {u : ℝ | inverseAxisBank e d 0 u ∈ O ∧ inverseAxisBank e d 0 u ∉ K ∧ u ∈ Ioo a b} ∈ 𝓝 t := by
    filter_upwards [hct.eventually (hO.mem_nhds ((hp t (Ioo_subset_Icc_self htt)) ▸ hpO)),
      hct.eventually (hK.isOpen_compl.mem_nhds ((hp t (Ioo_subset_Icc_self htt)) ▸ hpK)),isOpen_Ioo.mem_nhds htt]
      with u huO huK hu
    exact ⟨huO,huK,hu⟩
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp hN
  let u := t+ε/2
  have hut : t < u := by dsimp [u];linarith
  have huN := hball (show u ∈ ball t ε by
    rw [mem_ball,Real.dist_eq,abs_of_pos (sub_pos.mpr hut)]
    dsimp [u]
    linarith)
  have hpu := hp u (Ioo_subset_Icc_self huN.2.2)
  have hpt := hp t (Ioo_subset_Icc_self htt)
  have hzW : inverseAxisBank e d 0 u ∈ frontier W := hpu ▸ hselected u huN.2.2
  have hzA : inverseAxisBank e d 0 u ∈ frontier (W \ K) :=
    (frontier_sdiff_closed_eventually_eq_frontier hK _ huN.2.1).self_of_nhds.mpr hzW
  refine ⟨inverseAxisBank e d 0 u,huN.1,⟨hzA,hpu ▸ hper u huN.2.2⟩,?_⟩
  intro heq
  have hbank : inverseAxisBank e d 0 u = inverseAxisBank e d 0 t := (show inverseAxisBank e d 0 u = (γ t : ℂ) from heq).trans hpt
  have hcoord := congrArg e hbank
  change e (e.symm (inverseAxisOffsetCoord d 0 u)) = e (e.symm (inverseAxisOffsetCoord d 0 t)) at hcoord
  rw [e.right_inv (ht u (Ioo_subset_Icc_self huN.2.2)),e.right_inv (ht t (Ioo_subset_Icc_self htt))] at hcoord
  have him := congrArg Complex.im hcoord
  simp only [inverseAxisOffsetCoord_im] at him
  exact hut.ne' (mul_left_cancel₀ hd him)
end MCWDClassification
