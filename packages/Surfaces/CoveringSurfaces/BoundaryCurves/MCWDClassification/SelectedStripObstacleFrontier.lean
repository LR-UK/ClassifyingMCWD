module
public import MCWDClassification.ActualAxisStripFrontier
public import MCWDClassification.SelectedAxisStripInnerRegions
public import MCWDClassification.FiniteClosedObstacleFrontier
@[expose] public section
noncomputable section
open Set Function Metric
namespace MCWDClassification
/-- The ACTUAL obstacle frontier contains precisely exposed ORIGINAL banks
and vertex circles. End caps are proved to lie inside the selected vertex
disks from actual endpoint membership and uniform position control. -/
theorem selected_strip_obstacle_frontier_eq_exposed_banks_circles
    {ι : Type*} [Fintype ι] (V : Finset ℂ)
    (e : ι → OpenPartialHomeomorph ℂ ℂ) (d a b : ι → ℝ)
    (hd : ∀ i,d i ≠ 0) (hab : ∀ i,a i < b i) {ε h : ℝ} (_hε : 0 < ε) (hh : 0 ≤ h)
    (htarget : ∀ i,∀ k : ℝ,|k| ≤ h → ∀ t ∈ Icc (a i) (b i),inverseAxisOffsetCoord (d i) k t ∈ (e i).target)
    (hends : ∀ i,inverseAxisBank (e i) (d i) 0 (a i) ∈ V ∧ inverseAxisBank (e i) (d i) 0 (b i) ∈ V)
    (hposition : ∀ i,∀ k : ℝ,|k| ≤ h → ∀ t ∈ Icc (a i) (b i),
      dist (inverseAxisBank (e i) (d i) k t) (inverseAxisBank (e i) (d i) 0 t) < ε) :
    let K := selectedAxisObstacle V e d a b ε h
    frontier K =
      ((⋃ p ∈ V,sphere p ε) ∪ ⋃ i,
        ((inverseAxisBank (e i) (d i) (-h) '' Icc (a i) (b i)) ∪
          (inverseAxisBank (e i) (d i) h '' Icc (a i) (b i)))) ∩ closure Kᶜ := by
  classical
  let K := selectedAxisObstacle V e d a b ε h
  let F : Sum V ι → Set ℂ := Sum.elim (fun p => closedBall (p : ℂ) ε)
    (fun i => axisClosedStrip (e i) (d i) (a i) (b i) h)
  have hFK : (⋃ j,F j) = K := by
    ext z
    constructor
    · intro hz
      obtain ⟨j,hj⟩ := mem_iUnion.mp hz
      rcases j with p | i
      · exact Or.inl (mem_iUnion₂.mpr ⟨p,p.property,hj⟩)
      · exact Or.inr (mem_iUnion.mpr ⟨i,hj⟩)
    · rintro (hz | hz)
      · obtain ⟨p,hp,hzp⟩ := mem_iUnion₂.mp hz
        exact mem_iUnion.mpr ⟨Sum.inl ⟨p,hp⟩,hzp⟩
      · obtain ⟨i,hzi⟩ := mem_iUnion.mp hz
        exact mem_iUnion.mpr ⟨Sum.inr i,hzi⟩
  have hFc : ∀ j,IsClosed (F j) := by
    intro j
    rcases j with p | i
    · exact isClosed_closedBall
    · exact (axis_closed_strip_isCompact (e i) (htarget i)).isClosed
  have hfr : frontier K = (⋃ j,frontier (F j)) ∩ closure Kᶜ := by
    rw [← hFK]
    exact finite_closed_obstacle_frontier_eq F hFc
  have hball (p : ℂ) (hp : p ∈ V) : ball p ε ⊆ interior K := by
    apply interior_maximal ?_ isOpen_ball
    intro z hz
    exact Or.inl (mem_iUnion₂.mpr ⟨p,hp,ball_subset_closedBall hz⟩)
  have hcap (i : ι) (k : ℝ) (hk : |k| ≤ h) :
      inverseAxisBank (e i) (d i) k (a i) ∈ interior K ∧
      inverseAxisBank (e i) (d i) k (b i) ∈ interior K := by
    constructor
    · exact hball _ (hends i).1 (mem_ball.mpr (hposition i k hk (a i) (left_mem_Icc.mpr (hab i).le)))
    · exact hball _ (hends i).2 (mem_ball.mpr (hposition i k hk (b i) (right_mem_Icc.mpr (hab i).le)))
  ext z
  constructor
  · intro hz
    obtain ⟨hzF,hzcl⟩ := hfr ▸ hz
    refine ⟨?_,hzcl⟩
    obtain ⟨j,hzj⟩ := mem_iUnion.mp hzF
    rcases j with p | i
    · left
      refine mem_iUnion₂.mpr ⟨p,p.property,?_⟩
      simpa only [F,Sum.elim_inl,frontier_closedBall'] using hzj
    · change z ∈ frontier (axisClosedStrip (e i) (d i) (a i) (b i) h) at hzj
      rw [axis_closed_strip_frontier_eq_four_sides (e i) (hd i) (hab i).le hh (htarget i)] at hzj
      rcases hzj with hzbank | hzcap
      · exact Or.inr (mem_iUnion.mpr ⟨i,hzbank⟩)
      · rw [closure_compl] at hzcl
        rcases hzcap with ⟨k,hk,rfl⟩ | ⟨k,hk,rfl⟩
        · exact False.elim (hzcl (hcap i k (abs_le.mpr hk)).1)
        · exact False.elim (hzcl (hcap i k (abs_le.mpr hk)).2)
  · rintro ⟨hz,hzcl⟩
    apply hfr.symm ▸ (show z ∈ (⋃ j,frontier (F j)) ∩ closure Kᶜ from ?_)
    refine ⟨?_,hzcl⟩
    rcases hz with hz | hz
    · obtain ⟨p,hp,hzp⟩ := mem_iUnion₂.mp hz
      refine mem_iUnion.mpr ⟨Sum.inl ⟨p,hp⟩,?_⟩
      simpa only [F,Sum.elim_inl,frontier_closedBall'] using hzp
    · obtain ⟨i,hzi⟩ := mem_iUnion.mp hz
      refine mem_iUnion.mpr ⟨Sum.inr i,?_⟩
      change z ∈ frontier (axisClosedStrip (e i) (d i) (a i) (b i) h)
      rw [axis_closed_strip_frontier_eq_four_sides (e i) (hd i) (hab i).le hh (htarget i)]
      exact Or.inl hzi
end MCWDClassification
