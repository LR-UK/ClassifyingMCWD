module
public import MCWDClassification.ThreeBranchEndpointBoundaryContact
public import MCWDClassification.LiteralSegmentStarRadialData
public import Mathlib.Tactic.FinCases
@[expose] public section
noncomputable section
open Set Metric Filter Function
open scoped Topology
namespace MCWDClassification

/-- The ordinary literal THREE-SEGMENT endpoint germs construct their own
common-radius original branches, then DERIVE actual boundary contact of
any approaching cut-domain component. No star/radial/bank certificate is
an input; these are constructed from the given ordinary segment geometry. -/
theorem three_segment_endpoint_component_boundary_contact
    {Ω P C : Set ℂ} (hΩ : IsOpen Ω) (hP : IsClosed P)
    (p a b c : ℂ) (hpa : p ≠ a) (hpb : p ≠ b) (hpc : p ≠ c)
    (hab : segment ℝ p a ∩ segment ℝ p b = {p})
    (hac : segment ℝ p a ∩ segment ℝ p c = {p})
    (hbc : segment ℝ p b ∩ segment ℝ p c = {p})
    (hsa : segment ℝ p a ⊆ C) (hsb : segment ℝ p b ⊆ C)
    (hsc : segment ℝ p c ⊆ P) (hCF : C ⊆ frontier Ω)
    (hCg : ∀ᶠ z in 𝓝 p,z ∈ C ↔ z ∈ segment ℝ p a ∪ segment ℝ p b)
    (hPg : ∀ᶠ z in 𝓝 p,z ∈ P ↔ z ∈ segment ℝ p c)
    (hFg : ∀ᶠ z in 𝓝 p,z ∈ frontier Ω ↔ z ∈ C)
    (x : ℂ) (hpx : p ∈ closure (connectedComponentIn (Ω \ P) x)) :
    ((C \ {p}) ∩ frontier (connectedComponentIn (Ω \ P) x)).Nonempty := by
  have hga := hCg.and (hPg.and hFg)
  obtain ⟨ε,hε,hεsub⟩ := Metric.mem_nhds_iff.mp hga
  let d := min ‖a-p‖ (min ‖b-p‖ ‖c-p‖)
  have hd : 0 < d := lt_min (norm_pos_iff.mpr (sub_ne_zero.mpr hpa.symm))
    (lt_min (norm_pos_iff.mpr (sub_ne_zero.mpr hpb.symm))
      (norm_pos_iff.mpr (sub_ne_zero.mpr hpc.symm)))
  let r := min ε d
  have hr : 0 < r := lt_min hε hd
  let q : Fin 3 → ℂ := fun i => if i = 0 then a else if i = 1 then b else c
  have hq : ∀ i,p ≠ q i := by
    intro i
    fin_cases i
    · simpa [q] using hpa
    · simpa [q] using hpb
    · simpa [q] using hpc
  have hrA : r ≤ ‖a-p‖ := (min_le_right ε d).trans
    (show d ≤ ‖a-p‖ from min_le_left _ _)
  have hrB : r ≤ ‖b-p‖ := (min_le_right ε d).trans
    ((show d ≤ min ‖b-p‖ ‖c-p‖ from min_le_right _ _).trans (min_le_left _ _))
  have hrC : r ≤ ‖c-p‖ := (min_le_right ε d).trans
    ((show d ≤ min ‖b-p‖ ‖c-p‖ from min_le_right _ _).trans (min_le_right _ _))
  have hrq : ∀ i,r ≤ ‖q i-p‖ := by
    intro i
    fin_cases i
    · simpa [q] using hrA
    · simpa [q] using hrB
    · simpa [q] using hrC
  let γ := fun i (t : ℝ) => p+t • (q i-p)
  let s := fun i => r/‖q i-p‖
  obtain ⟨hs,hc,hzero,hmono,hend,himage⟩ := literal_segment_star_radial_data p q hq hr hrq
  have hfull (i : Fin 3) : γ i '' Icc 0 (s i) ⊆ segment ℝ p (q i) := by
    rw [himage i]
    exact inter_subset_left
  have hpairSeg : ∀ i j : Fin 3,i ≠ j → segment ℝ p (q i) ∩ segment ℝ p (q j) ⊆ {p} := by
    intro i j hne
    fin_cases i <;> fin_cases j <;> simp_all [q,inter_comm]
  have hpair : ∀ i j,i ≠ j → (γ i '' Icc 0 (s i)) ∩ (γ j '' Icc 0 (s j)) ⊆ {p} := by
    intro i j hne z hz
    exact hpairSeg i j hne ⟨hfull i hz.1,hfull j hz.2⟩
  have hboundary : ∀ i : Fin 3,i ≠ 2 → γ i '' Icc 0 (s i) ⊆ C := by
    intro i hi
    fin_cases i
    · exact (hfull 0).trans hsa
    · exact (hfull 1).trans hsb
    · exact (hi rfl).elim
  have hcut : γ 2 '' Icc 0 (s 2) ⊆ P := (hfull 2).trans hsc
  have hlocal (z : ℂ) (hz : z ∈ ball p r) :
      (z ∈ C ↔ z ∈ segment ℝ p a ∪ segment ℝ p b) ∧
      (z ∈ P ↔ z ∈ segment ℝ p c) ∧ (z ∈ frontier Ω ↔ z ∈ C) :=
    hεsub ((ball_subset_ball (min_le_left ε d)) hz)
  have hfront : frontier Ω ∩ ball p r ⊆ ⋃ i,γ i '' Icc 0 (s i) := by
    intro z hz
    have hloc := hlocal z hz.2
    have hzb : z ∈ closedBall p r := mem_closedBall.mpr (mem_ball.mp hz.2).le
    rcases hloc.1.mp (hloc.2.2.mp hz.1) with hza | hzb'
    · apply mem_iUnion.mpr ⟨0,?_⟩
      rw [himage 0]
      exact ⟨hza,hzb⟩
    · apply mem_iUnion.mpr ⟨1,?_⟩
      rw [himage 1]
      exact ⟨hzb',hzb⟩
  have hPstar : P ∩ ball p r ⊆ ⋃ i,γ i '' Icc 0 (s i) := by
    intro z hz
    apply mem_iUnion.mpr ⟨2,?_⟩
    rw [himage 2]
    exact ⟨(hlocal z hz.2).2.1.mp hz.1,mem_closedBall.mpr (mem_ball.mp hz.2).le⟩
  exact three_branch_endpoint_component_boundary_contact hΩ hP γ p s hr hs hc hzero hmono
    hend hpair hboundary hcut hCF hfront hPstar x hpx

end MCWDClassification
