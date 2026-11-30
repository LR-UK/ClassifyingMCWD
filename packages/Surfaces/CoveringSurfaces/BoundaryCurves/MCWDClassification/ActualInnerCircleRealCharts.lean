module
public import MCWDClassification.ActualInnerStripDiskCorners
public import MCWDClassification.SelectedAxisStripInnerRegions
public import MCWDClassification.FiniteCompactBankSeparation
@[expose] public section
noncomputable section
open Set Function Metric
namespace MCWDClassification

/-- Removing a disk at an actually occupied point of its circle gives a
regular analytic OWN frontier when the other closed obstacles miss that
point. This reuses the existing sphere and open-intersection arc charts. -/
theorem actual_inner_circle_regular_frontier
    {W K : Set ℂ} (hW : IsOpen W) (hK : IsClosed K) (p : ℂ)
    {ρ : ℝ} (hρ : 0 < ρ) {x : ℂ} (hxs : x ∈ sphere p ρ)
    (hxW : x ∈ W) (hxK : x ∉ K) :
    let A := W \ (closedBall p ρ ∪ K)
    x ∈ frontier A ∧ FunctionTheory.HasRegularAnalyticArcAt (frontier A) x := by
  let O := W ∩ Kᶜ
  have hO : IsOpen O := hW.inter hK.isOpen_compl
  have hxO : x ∈ O := ⟨hxW,hxK⟩
  have hset : W \ (closedBall p ρ ∪ K) = (closedBall p ρ)ᶜ ∩ O := by
    ext z
    simp only [mem_sdiff,mem_union,mem_inter_iff,mem_compl_iff,O,not_or]
    tauto
  have harc : FunctionTheory.HasRegularAnalyticArcAt (frontier (closedBall p ρ)ᶜ) x := by
    rw [frontier_compl,frontier_closedBall']
    exact FunctionTheory.hasRegularAnalyticArcAt_sphere hρ hxs
  have hxfr : x ∈ frontier (closedBall p ρ)ᶜ := by
    rwa [frontier_compl,frontier_closedBall']
  have hfr := Set.ext_iff.mp (frontier_inter_open_inter (s := (closedBall p ρ)ᶜ) hO) x
  rw [hset]
  refine ⟨?_,hasRegularAnalyticArcAt_frontier_inter_open hO hxO harc⟩
  exact (hfr.mpr ⟨hxfr,hxO⟩).1

/-- Every exposed occupied point of every small SELECTED vertex circle
has a derived regular analytic frontier chart for the SAME actual inner
region. Other disks are excluded by derived finite separation; all strip
obstacles are the actual original rectangles. The empty-strip/isolated-hub
case is included. No circle-chart or local-frontier conclusion is assumed. -/
theorem actual_selected_inner_exposed_circle_real_charts
    {ι : Type*} [Fintype ι] (V : Finset ℂ)
    (e : ι → OpenPartialHomeomorph ℂ ℂ)
    (hei : ∀ i,AnalyticOnNhd ℂ (e i).symm (e i).target)
    (d a b : ι → ℝ) (hd : ∀ i,d i ≠ 0)
    (htarget : ∀ i,∀ t ∈ Icc (a i) (b i),inverseAxisOffsetCoord (d i) 0 t ∈ (e i).target) :
    ∃ R η : ℝ,0 < R ∧ 0 < η ∧ ∀ ρ ∈ Ioo 0 R,∀ h ∈ Ioc 0 η,
      ∀ p ∈ V,∀ x ∈ sphere p ρ,
        x ∉ (⋃ i,axisClosedStrip (e i) (d i) (a i) (b i) h) →
        ∀ W : Set ℂ,IsOpen W → x ∈ W →
        let A := W \ selectedAxisObstacle V e d a b ρ h
        x ∈ frontier A ∧ FunctionTheory.HasRegularAnalyticArcAt (frontier A) x ∧
          ∃ c : OpenPartialHomeomorph (frontier A) ℝ,∀ hx : x ∈ frontier A,(⟨x,hx⟩ : frontier A) ∈ c.source := by
  classical
  obtain ⟨R,hR,hdis⟩ := finite_distinct_centres_disjoint_closed_balls (fun p : V => (p : ℂ)) Subtype.val_injective
  have hc (i : ι) := exists_actual_axis_closed_strips (e i) (hei i) (hd i) (htarget i) zero_lt_one
  choose ηi hηi hcompact using hc
  obtain ⟨η,hη,hηle⟩ := finite_positive_family_common_lower_bound ηi hηi
  refine ⟨R,η,hR,hη,?_⟩
  intro ρ hρ h hh p hp x hxs hxS W hW hxW
  let U := ⋃ i,axisClosedStrip (e i) (d i) (a i) (b i) h
  let K := (⋃ q ∈ V.erase p,closedBall q ρ) ∪ U
  have hU : IsClosed U := isClosed_iUnion_of_finite (fun i =>
    ((hcompact i h ⟨hh.1,hh.2.trans (hηle i)⟩).1).isClosed)
  have hK : IsClosed K := (isClosed_biUnion_finset (fun _ _ => isClosed_closedBall)).union hU
  have hxK : x ∉ K := by
    rintro (hxD | hxU)
    · obtain ⟨q,hq,hxq⟩ := mem_iUnion₂.mp hxD
      have hne : (⟨p,hp⟩ : V) ≠ ⟨q,Finset.mem_of_mem_erase hq⟩ := by
        intro heq
        exact (Finset.ne_of_mem_erase hq) (congrArg Subtype.val heq).symm
      exact disjoint_left.mp (hdis hne)
        (closedBall_subset_closedBall hρ.2.le (sphere_subset_closedBall hxs))
        (closedBall_subset_closedBall hρ.2.le hxq)
    · exact hxS hxU
  have hobs : closedBall p ρ ∪ K = selectedAxisObstacle V e d a b ρ h := by
    ext z
    constructor
    · rintro (hzp | (hzD | hzU))
      · exact Or.inl (mem_iUnion₂.mpr ⟨p,hp,hzp⟩)
      · obtain ⟨q,hq,hzq⟩ := mem_iUnion₂.mp hzD
        exact Or.inl (mem_iUnion₂.mpr ⟨q,Finset.mem_of_mem_erase hq,hzq⟩)
      · exact Or.inr hzU
    · rintro (hzD | hzU)
      · obtain ⟨q,hq,hzq⟩ := mem_iUnion₂.mp hzD
        by_cases hqp : q = p
        · exact Or.inl (hqp ▸ hzq)
        · exact Or.inr (Or.inl (mem_iUnion₂.mpr ⟨q,Finset.mem_erase.mpr ⟨hqp,hq⟩,hzq⟩))
      · exact Or.inr (Or.inr hzU)
  have hhx := actual_inner_circle_regular_frontier hW hK p hρ.1 hxs hxW hxK
  rw [hobs] at hhx
  obtain ⟨c,hxc⟩ := real_chart_on_subtype_of_regular_analytic_arc ⟨x,hhx.1⟩ hhx.2
  exact ⟨hhx.1,hhx.2,c,fun _ => hxc⟩
end MCWDClassification
