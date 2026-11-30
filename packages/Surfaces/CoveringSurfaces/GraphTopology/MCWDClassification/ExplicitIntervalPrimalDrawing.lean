module
public import MCWDClassification.ExplicitOpenArcPrimalDrawing

@[expose] public section
noncomputable section
open Set Function Schoenflies unitInterval
open scoped Graph
namespace MCWDClassification

/-- Normalize actual interval subarcs to literal unit parameters and construct
the SAME named primal drawing. Closed carriers and explicit open edges are
retained exactly; no degree or finite-drawing premise is introduced. -/
theorem exists_named_primal_drawing_of_explicit_interval_subdivision
    {K : Type*} [TopologicalSpace K] (e : K → Plane) (he : Continuous e) (hei : Injective e)
    (V : Finset K) (F : Finset (Set K)) (hcover : (⋃ A ∈ F,A) = univ)
    (hcert : ∀ A ∈ F,∃ (γ : ℝ → K) (a b : ℝ),a < b ∧
      ContinuousOn γ (Icc a b) ∧ InjOn γ (Icc a b) ∧
      A = γ '' Icc a b ∧ A \ (V : Set K) = γ '' Ioo a b ∧
      γ a ≠ γ b ∧ γ a ∈ V ∧ γ b ∈ V)
    (hinter : ∀ A ∈ F,∀ B ∈ F,A ≠ B → A ∩ B ⊆ (V : Set K)) :
    ∃ (G : Graph Plane (Set K)) (d : Set K → ℝ → Plane),
      G.Finite ∧ G.IsDrawing d ∧ Graph.pointSet G d = range e ∧
      V(G) = e '' (V : Set K) ∧ E(G) = (F : Set (Set K)) ∧
      (∀ A x,G.Inc A x ↔ A ∈ F ∧ (x = d A 0 ∨ x = d A 1)) ∧
      (∀ A ∈ F,d A '' I = e '' A ∧ d A '' Ioo 0 1 = e '' (A \ (V : Set K))) ∧
      ∀ A ∈ F,∃ δ : ℝ → K,ContinuousOn δ (Icc 0 1) ∧ InjOn δ (Icc 0 1) ∧
        A = δ '' Icc 0 1 ∧ A \ (V : Set K) = δ '' Ioo 0 1 ∧
        (∀ t,d A t = e (δ t)) ∧ δ 0 ≠ δ 1 ∧ δ 0 ∈ V ∧ δ 1 ∈ V := by
  have hunit : ∀ A ∈ F,∃ δ : ℝ → K,ContinuousOn δ (Icc 0 1) ∧ InjOn δ (Icc 0 1) ∧
      A = δ '' Icc 0 1 ∧ A \ (V : Set K) = δ '' Ioo 0 1 ∧
      δ 0 ≠ δ 1 ∧ δ 0 ∈ V ∧ δ 1 ∈ V := by
    intro A hA
    obtain ⟨γ,a,b,hab,hc,hi,hclosed,hopen,hne,hv0,hv1⟩ := hcert A hA
    let δ := fun t : ℝ => γ (a+(b-a)*t)
    have hp := embedded_interval_unit_parameterisation γ a b hab hc hi
    have hδ0 : δ 0 = γ a := hp.2.2.1
    have hδ1 : δ 1 = γ b := hp.2.2.2.1
    refine ⟨δ,hp.1,hp.2.1,hclosed.trans hp.2.2.2.2.1.symm,
      hopen.trans hp.2.2.2.2.2.symm,?_,?_,?_⟩
    · rw [hδ0,hδ1]; exact hne
    · rw [hδ0]; exact hv0
    · rw [hδ1]; exact hv1
  exact exists_named_primal_drawing_of_explicit_unit_arc_subdivision e he hei V F hcover hunit hinter

end MCWDClassification

