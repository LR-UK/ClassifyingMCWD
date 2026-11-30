module
public import MCWDClassification.CompactRealHalfLineFiniteSubdivision
public import MCWDClassification.RealHalfLineSubdivisionVertexValence
@[expose] public section
noncomputable section
open Set Function
namespace MCWDClassification

/-- Construct the SAME actual finite arc subdivision and DERIVE its vertex
incidence from the original real/half-line atlas. Real vertices have two
incident carriers; genuine half-line endpoints have one. No valence or
graph conclusion is a premise. All original explicit edge data remain. -/
theorem compact_real_halfline_finite_arc_subdivision_with_valence
    (K : Type*) [TopologicalSpace K] [T2Space K] [CompactSpace K]
    (hcharts : ∀ x : K,(∃ e : OpenPartialHomeomorph K ℝ,x ∈ e.source) ∨
      (∃ e : OpenPartialHomeomorph K NNReal,x ∈ e.source ∧ e x = 0))
    (W : Finset K) :
    ∃ (V : Finset K) (F : Finset (Set K)),W ⊆ V ∧ (⋃ A ∈ F,A) = univ ∧
      (∀ A ∈ F,IsCompact A ∧ IsClosed A ∧ IsOpen (A \ (V : Set K)) ∧
        IsPreconnected (A \ (V : Set K)) ∧ closure (A \ (V : Set K)) = A ∧
        Disjoint (A \ (V : Set K)) (V : Set K) ∧ frontier (A \ (V : Set K)) ⊆ (V : Set K) ∧
        ∃ (γ : ℝ → K) (a b : ℝ),a < b ∧ ContinuousOn γ (Icc a b) ∧ InjOn γ (Icc a b) ∧
          A = γ '' Icc a b ∧ A \ (V : Set K) = γ '' Ioo a b ∧
          frontier (A \ (V : Set K)) = {γ a,γ b} ∧
          γ a ≠ γ b ∧ γ a ∈ V ∧ γ b ∈ V) ∧
      (∀ A ∈ F,∀ B ∈ F,A ≠ B → Disjoint (A \ (V : Set K)) (B \ (V : Set K)) ∧
        A ∩ B ⊆ (V : Set K)) ∧
      (∀ v ∈ V,∀ e : OpenPartialHomeomorph K ℝ,v ∈ e.source →
        ∃ A ∈ F,∃ B ∈ F,A ≠ B ∧ ∀ C ∈ F,v ∈ C ↔ C = A ∨ C = B) ∧
      (∀ v ∈ V,∀ e : OpenPartialHomeomorph K NNReal,v ∈ e.source → e v = 0 →
        ∃ A ∈ F,∀ C ∈ F,v ∈ C ↔ C = A) := by
  obtain ⟨V,F,hWV,hcover,hcert,hpair⟩ := compact_real_halfline_finite_arc_subdivision K hcharts W
  have hgeom : ∀ A ∈ F,IsOpen (A \ (V : Set K)) ∧ closure (A \ (V : Set K)) = A ∧
      frontier (A \ (V : Set K)) ⊆ (V : Set K) := by
    intro A hA
    obtain ⟨_,_,ho,_,hd,_,hf,_⟩ := hcert A hA
    exact ⟨ho,hd,hf⟩
  have hparam : ∀ A ∈ F,∃ (γ : ℝ → K) (a b : ℝ),a < b ∧
      ContinuousOn γ (Icc a b) ∧ InjOn γ (Icc a b) ∧
      A = γ '' Icc a b ∧ A \ (V : Set K) = γ '' Ioo a b := by
    intro A hA
    obtain ⟨_,_,_,_,_,_,_,γ,a,b,hab,hc,hi,hclosed,hopen,_⟩ := hcert A hA
    exact ⟨γ,a,b,hab,hc,hi,hclosed,hopen⟩
  refine ⟨V,F,hWV,hcover,hcert,hpair,?_,?_⟩
  · intro v hv e he
    exact explicit_arc_subdivision_real_vertex_two_incident F (V : Set K) V.finite_toSet v hv
      hcover hgeom (fun A hA B hB hne => (hpair A hA B hB hne).1) hparam e he
  · intro v hv e he he0
    exact explicit_arc_subdivision_halfline_vertex_one_incident F (V : Set K) V.finite_toSet v hv
      hcover hgeom (fun A hA B hB hne => (hpair A hA B hB hne).1) e he he0

end MCWDClassification
