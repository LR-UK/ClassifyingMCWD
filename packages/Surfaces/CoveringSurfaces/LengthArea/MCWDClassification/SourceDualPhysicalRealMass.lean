module
public import MCWDClassification.SourceDualPhysicalPieceWeights
@[expose] public section
noncomputable section
open Set Function
open scoped Graph BigOperators
namespace MCWDClassification
/-- Transport actual REAL normalized piece areas to the ORIGINAL native
dual labels using the EXISTING canonical piece equivalence. Values outside
the original vertex set are exactly0; their finite sum is DERIVED. -/
theorem source_dual_physical_piece_real_mass_sum {X β : Type*} [TopologicalSpace X]
    (C K : Set X) (Q : Graph (Set C) β) [Q.Finite]
    (hV : V(Q) = connectedComponentIn ((Subtype.val : C → X) ⁻¹' K)ᶜ ''
      ((Subtype.val : C → X) ⁻¹' K)ᶜ)
    (hP : (connectedComponentIn (C \ K) '' (C \ K)).Finite) :
    let P := connectedComponentIn (C \ K) '' (C \ K)
    letI := hP.fintype
    ∀ ℓ : P → ℝ,∃ (e : V(Q) ≃ P) (w : Set C → ℝ),
      (∀ R : V(Q),(e R).val = (Subtype.val : C → X) '' R.val) ∧
      (∀ R : V(Q),w R.val = ℓ (e R)) ∧
      (∀ R : Set C,R ∉ V(Q) → w R = 0) ∧
      (∑ R ∈ Q.vertexFinset,w R) = ∑ D : P,ℓ D := by
  classical
  let P := connectedComponentIn (C \ K) '' (C \ K)
  let := hP.fintype
  dsimp only
  intro ℓ
  let : Fintype V(Q) := Fintype.ofFinite _
  obtain ⟨e,he⟩ := source_dual_vertex_physical_piece_equiv C K Q hV
  let w : Set C → ℝ := fun R => if h : R ∈ V(Q) then ℓ (e ⟨R,h⟩) else 0
  have hw (R : V(Q)) : w R.val = ℓ (e R) := by simp only [w,dite_eq_left R.property]
  refine ⟨e,w,he,hw,?_,?_⟩
  · intro R hR
    exact dite_eq_right hR
  · have hs : (∑ R ∈ Q.vertexFinset,w R) = ∑ R : V(Q),ℓ (e R) := by
      refine Finset.sum_bij (fun R hR => (⟨R,Graph.mem_vertexFinset.mp hR⟩ : V(Q)))
        (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
      · intro R _ S _ hh
        exact congrArg Subtype.val hh
      · intro R _
        exact ⟨R.val,Graph.mem_vertexFinset.mpr R.property,rfl⟩
      · intro R hR
        exact hw ⟨R,Graph.mem_vertexFinset.mp hR⟩
    exact hs.trans (e.sum_comp ℓ)
end MCWDClassification
