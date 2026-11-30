module
public import MCWDClassification.FiniteCompactBankSeparation
@[expose] public section
noncomputable section
open Set Function Metric
namespace MCWDClassification

/-- Actual finitely many distinct centres admit ONE positive closed-disk
radius giving pairwise disjoint disks. No disk separation is assumed. -/
theorem finite_distinct_centres_disjoint_closed_balls
    {X ι : Type*} [MetricSpace X] [Fintype ι] (p : ι → X) (hp : Injective p) :
    ∃ R : ℝ,0 < R ∧ Pairwise (fun i j => Disjoint (closedBall (p i) R) (closedBall (p j) R)) := by
  classical
  have hlocal (i j : ι) : ∃ R : ℝ,0 < R ∧ (i ≠ j → 3*R ≤ dist (p i) (p j)) := by
    by_cases hij : i = j
    · exact ⟨1,zero_lt_one,fun h => False.elim (h hij)⟩
    · have hd : 0 < dist (p i) (p j) := dist_pos.mpr (hp.ne hij)
      exact ⟨dist (p i) (p j)/3,by positivity,fun _ => by linarith⟩
  choose R hR hbound using hlocal
  obtain ⟨ε,hε,hεle⟩ := finite_positive_family_common_lower_bound
    (fun ij : ι × ι => R ij.1 ij.2) (fun ij => hR ij.1 ij.2)
  refine ⟨ε,hε,?_⟩
  intro i j hij
  apply disjoint_left.mpr
  intro z hzi hzj
  have hi : dist z (p i) ≤ ε := mem_closedBall.mp hzi
  have hj : dist z (p j) ≤ ε := mem_closedBall.mp hzj
  have ht := dist_triangle (p i) z (p j)
  rw [dist_comm (p i) z] at ht
  have hb := hbound i j hij
  have he := hεle (i,j)
  linarith
end MCWDClassification
