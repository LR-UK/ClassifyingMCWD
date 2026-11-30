module
public import MCWDClassification.ActualAxisStripsVertexSeparation
public import MCWDClassification.FiniteVertexDisjointDisks
@[expose] public section
noncomputable section
open Set Function Metric
namespace MCWDClassification
/-- Distinct ORIGINAL closed strips meet each sufficiently small vertex
circle in disjoint sets. Separation at HALF the circle radius proves the
claim on the circle itself; no circle-disjointness input is supplied. -/
theorem finite_actual_strips_disjoint_on_vertex_circles
    {ι : Type*} [Fintype ι] (V : Finset ℂ)
    (e : ι → OpenPartialHomeomorph ℂ ℂ)
    (hei : ∀ i,AnalyticOnNhd ℂ (e i).symm (e i).target)
    (d a b : ι → ℝ) (hd : ∀ i,d i ≠ 0)
    (htarget : ∀ i,∀ t ∈ Icc (a i) (b i),inverseAxisOffsetCoord (d i) 0 t ∈ (e i).target)
    (hpair : ∀ i j : ι,i ≠ j →
      (inverseAxisBank (e i) (d i) 0 '' Icc (a i) (b i)) ∩
        (inverseAxisBank (e j) (d j) 0 '' Icc (a j) (b j)) ⊆ (V : Set ℂ)) :
    ∃ R : ℝ,0 < R ∧ ∀ ρ ∈ Ioo 0 R,
      ∃ η : ℝ,0 < η ∧ ∀ h : ι → ℝ,(∀ i,h i ∈ Icc 0 η) →
        ∀ p ∈ V,Pairwise (Disjoint on fun i =>
          axisClosedStrip (e i) (d i) (a i) (b i) (h i) ∩ sphere p ρ) := by
  classical
  obtain ⟨R,hR,hdis⟩ := finite_distinct_centres_disjoint_closed_balls
    (fun p : V => (p : ℂ)) Subtype.val_injective
  refine ⟨R,hR,?_⟩
  intro ρ hρ
  obtain ⟨η,hη,hsep⟩ := finite_actual_axis_strips_disjoint_outside_vertex_disks
    V e hei d a b hd htarget hpair (half_pos hρ.1)
  refine ⟨η,hη,?_⟩
  intro h hh p hp
  have hcircle : sphere p ρ ⊆ (⋃ q ∈ V,closedBall q (ρ/2))ᶜ := by
    intro z hz hzD
    obtain ⟨q,hq,hzq⟩ := mem_iUnion₂.mp hzD
    by_cases hpq : p = q
    · subst q
      have hdist := mem_sphere.mp hz
      have hle := mem_closedBall.mp hzq
      linarith [hρ.1]
    · have hne : (⟨p,hp⟩ : V) ≠ ⟨q,hq⟩ := fun he => hpq (congrArg Subtype.val he)
      apply disjoint_left.mp (hdis hne)
      · exact closedBall_subset_closedBall hρ.2.le (sphere_subset_closedBall hz)
      · exact closedBall_subset_closedBall (show ρ/2 ≤ R by linarith [hρ.1,hρ.2]) hzq
  intro i j hij
  apply ((hsep h hh).2 hij).mono
  · exact fun _ hz => ⟨hz.1,hcircle hz.2⟩
  · exact fun _ hz => ⟨hz.1,hcircle hz.2⟩
end MCWDClassification
