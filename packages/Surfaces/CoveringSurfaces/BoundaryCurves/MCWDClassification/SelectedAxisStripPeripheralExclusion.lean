module
public import MCWDClassification.SelectedAxisStripInnerRegions
@[expose] public section
noncomputable section
open Set Function Metric
namespace MCWDClassification

/-- Full ORIGINAL closed strips stay in any prescribed open neighborhood
of their compact zero edge. This is derived from the already checked
uniform thickening control, not an extra tube assumption. -/
theorem exists_actual_axis_closed_strip_subset_open
    (e : OpenPartialHomeomorph ℂ ℂ) (hei : AnalyticOnNhd ℂ e.symm e.target)
    {d a b : ℝ} (hd : d ≠ 0)
    (htarget : ∀ t ∈ Icc a b,inverseAxisOffsetCoord d 0 t ∈ e.target)
    {O : Set ℂ} (hO : IsOpen O) (hzero : inverseAxisBank e d 0 '' Icc a b ⊆ O) :
    ∃ η : ℝ,0 < η ∧ ∀ h ∈ Ioc 0 η,axisClosedStrip e d a b h ⊆ O := by
  have ha : AnalyticOnNhd ℝ (inverseAxisBank e d 0) (Icc a b) :=
    fun t ht => (inverse_axis_offset_bank_regular e hei hd (htarget t ht)).1
  have hCompact : IsCompact (inverseAxisBank e d 0 '' Icc a b) :=
    isCompact_Icc.image_of_continuousOn ha.continuousOn
  obtain ⟨ε,hε,hεO⟩ := hCompact.exists_cthickening_subset_open hO hzero
  obtain ⟨η,hη,hstrips⟩ := exists_actual_axis_closed_strips e hei hd htarget hε
  exact ⟨η,hη,fun h hh => (hstrips h hh).2.2.trans hεO⟩

/-- Every selected relative strip stays inside the ORIGINAL target or
its selected vertex disks. Hence ALL original peripheral points outside
those disks avoid the WHOLE removed obstacle. No graph nonincidence,
residual-obstacle or local-germ exclusion is supplied as a premise. -/
theorem selected_axis_obstacle_peripheral_exclusion
    {ι : Type*} [Fintype ι] {Ω : Set ℂ} (hΩ : IsOpen Ω) (Z : Finset ℂ)
    (e : ι → OpenPartialHomeomorph ℂ ℂ)
    (hei : ∀ i,AnalyticOnNhd ℂ (e i).symm (e i).target)
    (d a b : ι → ℝ) (hd : ∀ i,d i ≠ 0)
    (htarget : ∀ i,∀ t ∈ Icc (a i) (b i),inverseAxisOffsetCoord (d i) 0 t ∈ (e i).target)
    (hinterior : ∀ i,inverseAxisBank (e i) (d i) 0 '' Ioo (a i) (b i) ⊆ Ω)
    (hends : ∀ i,inverseAxisBank (e i) (d i) 0 (a i) ∈ Z ∧
      inverseAxisBank (e i) (d i) 0 (b i) ∈ Z) {ρ : ℝ} (hρ : 0 < ρ) :
    let D := ⋃ z ∈ Z,closedBall z ρ
    ∃ η : ℝ,0 < η ∧ ∀ h ∈ Ioc 0 η,
      selectedAxisObstacle Z e d a b ρ h ⊆ Ω ∪ D ∧
      ∀ p ∈ frontier Ω,p ∉ D → p ∉ selectedAxisObstacle Z e d a b ρ h := by
  classical
  dsimp only
  let O := Ω ∪ ⋃ z ∈ Z,ball z ρ
  have hO : IsOpen O := hΩ.union (isOpen_iUnion (fun _ => isOpen_iUnion (fun _ => isOpen_ball)))
  have hzero (i : ι) : inverseAxisBank (e i) (d i) 0 '' Icc (a i) (b i) ⊆ O := by
    rintro z ⟨t,ht,rfl⟩
    by_cases ha : t = a i
    · subst t
      exact Or.inr (mem_iUnion₂.mpr ⟨_,(hends i).1,mem_ball_self hρ⟩)
    by_cases hb : t = b i
    · subst t
      exact Or.inr (mem_iUnion₂.mpr ⟨_,(hends i).2,mem_ball_self hρ⟩)
    · exact Or.inl (hinterior i ⟨t,⟨lt_of_le_of_ne ht.1 (Ne.symm ha),lt_of_le_of_ne ht.2 hb⟩,rfl⟩)
  choose η hη hstrip using fun i => exists_actual_axis_closed_strip_subset_open (e i) (hei i)
    (hd i) (htarget i) hO (hzero i)
  obtain ⟨η₀,hη₀,hηle⟩ := finite_positive_family_common_lower_bound η hη
  refine ⟨η₀,hη₀,?_⟩
  intro h hh
  have hsub : selectedAxisObstacle Z e d a b ρ h ⊆ Ω ∪ ⋃ z ∈ Z,closedBall z ρ := by
    intro p hp
    rcases hp with hpD | hpS
    · exact Or.inr hpD
    · obtain ⟨i,hpi⟩ := mem_iUnion.mp hpS
      rcases hstrip i h ⟨hh.1,hh.2.trans (hηle i)⟩ hpi with hpΩ | hpO
      · exact Or.inl hpΩ
      · obtain ⟨z,hz,hpz⟩ := mem_iUnion₂.mp hpO
        exact Or.inr (mem_iUnion₂.mpr ⟨z,hz,ball_subset_closedBall hpz⟩)
  refine ⟨hsub,?_⟩
  intro p hp hpD hpK
  rcases hsub hpK with hpΩ | hpD'
  · exact (hΩ.frontier_eq ▸ hp).2 hpΩ
  · exact hpD hpD'
end MCWDClassification
