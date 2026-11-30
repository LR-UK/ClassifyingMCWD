module
public import MCWDClassification.RealChartClosedArcParameterisation
public import MCWDClassification.ClosedArcVertexIntersections
public import Mathlib.Topology.Order.IntermediateValue

@[expose] public section
open Set Function Topology
noncomputable section
namespace MCWDClassification

/-- Every nondegenerate closed subinterval of the literal unit parameter
of an actual inverse-chart arc is again the actual inverse-chart closed
interval. Its relative interior and frontier are derived, not assumed. -/
theorem real_chart_unit_subarc_geometry
    {K : Type*} [TopologicalSpace K] [T2Space K]
    (e : OpenPartialHomeomorph K ℝ) (a b : ℝ) (hab : a < b)
    (hI : Icc a b ⊆ e.target) (p q : ℝ)
    (hp : 0 ≤ p) (hpq : p < q) (hq : q ≤ 1) :
    let γ : ℝ → K := fun t => e.symm (a+(b-a)*t)
    IsCompact (γ '' Icc p q) ∧ IsClosed (γ '' Icc p q) ∧
      interior (γ '' Icc p q) = γ '' Ioo p q ∧
      frontier (γ '' Icc p q) = {γ p,γ q} ∧ γ p ≠ γ q ∧
      IsPreconnected (interior (γ '' Icc p q)) ∧
      closure (interior (γ '' Icc p q)) = γ '' Icc p q := by
  let L : ℝ → ℝ := fun t => a+(b-a)*t
  have hLc : Continuous L := continuous_const.add (continuous_const.mul continuous_id)
  have hLm : StrictMono L := by
    intro x y h
    simpa only [L,add_comm] using add_lt_add_left (mul_lt_mul_of_pos_left h (sub_pos.mpr hab)) a
  have hpqI : Icc p q ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc hp hq
  have hLI : L '' Icc (0 : ℝ) 1 = Icc a b := by
    have hL0 : L 0 = a := by simp only [L,mul_zero,add_zero]
    have hL1 : L 1 = b := by dsimp [L]; ring
    simpa only [hL0,hL1] using hLc.image_Icc_of_strictMono hLm (a:=0) (b:=1)
  have hsub : Icc (L p) (L q) ⊆ e.target := by
    rw [←hLc.image_Icc_of_strictMono hLm]
    exact fun y hy => hI (hLI ▸ image_mono hpqI hy)
  have hcc : (fun t => e.symm (L t)) '' Icc p q = e.symm '' Icc (L p) (L q) := by
    rw [show (fun t => e.symm (L t)) = e.symm ∘ L from rfl,image_comp,hLc.image_Icc_of_strictMono hLm]
  have hoo : (fun t => e.symm (L t)) '' Ioo p q = e.symm '' Ioo (L p) (L q) := by
    rw [show (fun t => e.symm (L t)) = e.symm ∘ L from rfl,image_comp,hLc.image_Ioo_of_strictMono hLm]
  obtain ⟨hcmp,hcl,_,hi,hfr,hne⟩ := real_chart_closed_interval_arc_geometry e (L p) (L q) (hLm hpq) hsub
  change IsCompact ((fun t => e.symm (L t)) '' Icc p q) ∧ _
  rw [hcc]
  refine ⟨hcmp,hcl,hi.trans hoo.symm,hfr,hne,?_,?_⟩
  · rw [hi]
    exact isPreconnected_Ioo.image e.symm (e.symm.continuousOn.mono (fun _ ht => hsub (Ioo_subset_Icc_self ht)))
  · exact real_chart_closed_arc_closure_interior e (L p) (L q) (hLm hpq) hsub
end MCWDClassification