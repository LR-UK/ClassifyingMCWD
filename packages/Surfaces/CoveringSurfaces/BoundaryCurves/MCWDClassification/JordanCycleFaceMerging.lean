module
public import MCWDClassification.JordanSeparationBridge
public import Mathlib.Analysis.Convex.Topology

@[expose] public section
noncomputable section
open Set Metric Function Schoenflies
namespace MCWDClassification

/-- Restoring an actual part of a Jordan cycle separates TWO actual full
complement components which belonged to the SAME deleted-part component.
A small actual ball avoids the remaining closed drawing; both Jordan sides
approach its centre. No face separation/count/Euler conclusion is input. -/
theorem jordan_cycle_restoration_merges_two_components
    {B P J : Set Plane} (hB : IsClosed B) (hJ : Schoenflies.IsJordanCurve J)
    (hPJ : P ⊆ J) (hJA : J ⊆ B ∪ P) {p : Plane} (hpJ : p ∈ J) (hpB : p ∉ B) :
    ∃ x y,x ∈ (B ∪ P)ᶜ ∧ y ∈ (B ∪ P)ᶜ ∧
      connectedComponentIn Bᶜ x = connectedComponentIn Bᶜ y ∧
      connectedComponentIn (B ∪ P)ᶜ x ≠ connectedComponentIn (B ∪ P)ᶜ y := by
  have hs := Schoenflies.jordan_curve_theorem hJ
  obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp hB.isOpen_compl p hpB
  have hpIn : p ∈ closure (inside J) := frontier_subset_closure (hs.frontier_inside.symm ▸ hpJ)
  have hpOut : p ∈ closure (outside J) := frontier_subset_closure (hs.frontier_outside.symm ▸ hpJ)
  obtain ⟨x,hxball,hxIn⟩ := mem_closure_iff.mp hpIn (ball p ε) isOpen_ball (mem_ball_self hε)
  obtain ⟨y,hyball,hyOut⟩ := mem_closure_iff.mp hpOut (ball p ε) isOpen_ball (mem_ball_self hε)
  have hxA : x ∈ (B ∪ P)ᶜ := by
    rintro (hxB | hxP)
    · exact hball hxball hxB
    · exact hxIn.1 (hPJ hxP)
  have hyA : y ∈ (B ∪ P)ᶜ := by
    rintro (hyB | hyP)
    · exact hball hyball hyB
    · exact hyOut.1 (hPJ hyP)
  have hxy : y ∈ connectedComponentIn Bᶜ x :=
    ((convex_ball p ε).isPreconnected.subset_connectedComponentIn hxball hball) hyball
  refine ⟨x,y,hxA,hyA,connectedComponentIn_eq hxy,?_⟩
  intro heq
  have hyX : y ∈ connectedComponentIn (B ∪ P)ᶜ x := heq.symm ▸ mem_connectedComponentIn hyA
  have hAJ : (B ∪ P)ᶜ ⊆ Jᶜ := fun _ hz hj => hz (hJA hj)
  have hSub : connectedComponentIn (B ∪ P)ᶜ x ⊆ inside J :=
    (connectedComponentIn_mono x hAJ).trans
      (connectedComponentIn_subset_inside hxIn)
  exact disjoint_left.mp disjoint_inside_outside (hSub hyX) hyOut

/-- Every old open component contains a point off the restored Jordan
part. This supplies actual surjectivity for the later face quotient count;
no empty-interior or density assumption on a drawn edge is supplied. -/
theorem old_component_meets_jordan_restored_complement
    {B P J : Set Plane} (hB : IsClosed B) (hJ : Schoenflies.IsJordanCurve J)
    (hPJ : P ⊆ J) {p : Plane} (hpB : p ∉ B) :
    ∃ x,x ∈ (B ∪ P)ᶜ ∧ connectedComponentIn Bᶜ x = connectedComponentIn Bᶜ p := by
  have hOld : IsOpen (connectedComponentIn Bᶜ p) := hB.isOpen_compl.connectedComponentIn
  have hpOld : p ∈ connectedComponentIn Bᶜ p := mem_connectedComponentIn hpB
  by_cases hpJ : p ∈ J
  · have hs := Schoenflies.jordan_curve_theorem hJ
    have hpIn : p ∈ closure (inside J) := frontier_subset_closure (hs.frontier_inside.symm ▸ hpJ)
    obtain ⟨x,hxOld,hxIn⟩ := mem_closure_iff.mp hpIn _ hOld hpOld
    refine ⟨x,?_,(connectedComponentIn_eq hxOld).symm⟩
    rintro (hxB | hxP)
    · exact (connectedComponentIn_subset _ _ hxOld) hxB
    · exact hxIn.1 (hPJ hxP)
  · exact ⟨p,fun hh => hh.elim hpB (fun hxP => hpJ (hPJ hxP)),rfl⟩

end MCWDClassification

