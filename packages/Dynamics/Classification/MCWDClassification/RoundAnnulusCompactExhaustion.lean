module
public import MCWDClassification.AnnulusBoundaryCollars
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section
open Set Function Filter Metric
open scoped Topology
noncomputable section
namespace MCWDClassification

/-- Every round annulus, including r=0, has an explicit nested exhaustion
by positive-radius relatively compact open round subannuli. -/
theorem exists_round_annulus_compact_subannulus_exhaustion
    (r : ℝ) (hr : 0 ≤ r) (hr1 : r < 1) :
    ∃ a b : ℕ → ℝ,
      (∀ n, 0 < a n ∧ r < a n ∧ a n < b n ∧ b n < 1) ∧
      Monotone (fun n => {w : ℂ | a n < ‖w‖ ∧ ‖w‖ < b n}) ∧
      (⋃ n, {w : ℂ | a n < ‖w‖ ∧ ‖w‖ < b n}) =
        {w : ℂ | r < ‖w‖ ∧ ‖w‖ < 1} := by
  let c : ℝ := (1-r)/4
  have hc : 0 < c := by dsimp only [c];linarith
  let d : ℕ → ℝ := fun n => c*(1/((n : ℝ)+1))
  have hdpos (n : ℕ) : 0 < d n := mul_pos hc (one_div_pos.mpr (by positivity))
  have hdanti : Antitone d := by
    intro m n hmn
    apply mul_le_mul_of_nonneg_left _ hc.le
    apply one_div_le_one_div_of_le (by positivity)
    exact_mod_cast Nat.add_le_add_right hmn 1
  have hdle (n : ℕ) : d n ≤ c := by
    have hh := hdanti (Nat.zero_le n)
    simpa only [d,Nat.cast_zero,zero_add,div_one,mul_one] using hh
  have hdlim : Tendsto d atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul c
  let a : ℕ → ℝ := fun n => r+d n
  let b : ℕ → ℝ := fun n => 1-d n
  have hbounds (n : ℕ) : 0 < a n ∧ r < a n ∧ a n < b n ∧ b n < 1 := by
    dsimp only [a,b]
    have hdn := hdpos n
    have hdc := hdle n
    dsimp only [c] at hdc
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  refine ⟨a,b,hbounds,?_,?_⟩
  · intro m n hmn w hw
    have hδ := hdanti hmn
    change r+d n < ‖w‖ ∧ ‖w‖ < 1-d n
    have hw' : r+d m < ‖w‖ ∧ ‖w‖ < 1-d m := hw
    exact ⟨by linarith [hw'.1],by linarith [hw'.2]⟩
  · ext w
    constructor
    · intro hw
      obtain ⟨n,hn⟩ := mem_iUnion.mp hw
      exact ⟨(hbounds n).2.1.trans hn.1,hn.2.trans (hbounds n).2.2.2⟩
    · intro hw
      have heps : 0 < min (‖w‖-r) (1-‖w‖) := lt_min (by linarith [hw.1]) (by linarith [hw.2])
      obtain ⟨n,hn⟩ := (hdlim.eventually (gt_mem_nhds heps)).exists
      apply mem_iUnion.mpr
      refine ⟨n,?_,?_⟩
      · have hh := hn.trans_le (min_le_left _ _)
        change r+d n < ‖w‖
        linarith
      · have hh := hn.trans_le (min_le_right _ _)
        change ‖w‖ < 1-d n
        linarith
end MCWDClassification
