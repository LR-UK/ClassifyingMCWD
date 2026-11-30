module
public import MCWDClassification.ComponentRangeCountTransport
public import MCWDClassification.AhlforsActualLeafPruning
public import Mathlib.Logic.Equiv.Set
@[expose] public section
noncomputable section
open Set Function
open scoped Graph ENNReal BigOperators
namespace MCWDClassification
/-- Actual native dual vertices and ORIGINAL physical source pieces are
canonically equivalent by the SAME subtype image. No piece-label bijection
is supplied as an assumption. -/
theorem source_dual_vertex_physical_piece_equiv {X β : Type*} [TopologicalSpace X]
    (C K : Set X) (Q : Graph (Set C) β)
    (hV : V(Q) = connectedComponentIn ((Subtype.val : C → X) ⁻¹' K)ᶜ ''
      ((Subtype.val : C → X) ⁻¹' K)ᶜ) :
    ∃ e : V(Q) ≃ (connectedComponentIn (C \ K) '' (C \ K)),
      ∀ R : V(Q),(e R).val = (Subtype.val : C → X) '' R.val := by
  let F : Set C → Set X := fun R => (Subtype.val : C → X) '' R
  have hFi : Injective F := Subtype.val_injective.image_injective
  have hpre : (Subtype.val : C → X) ⁻¹' (C \ K) = ((Subtype.val : C → X) ⁻¹' K)ᶜ := by
    ext x
    exact and_iff_right x.property
  have himage : F '' V(Q) = connectedComponentIn (C \ K) '' (C \ K) := by
    rw [hV]
    have hh := image_subtype_component_range (show C \ K ⊆ C from sdiff_subset)
    rwa [hpre] at hh
  let e := (Equiv.Set.image F V(Q) hFi).trans (Set.equivOfEq himage)
  refine ⟨e,?_⟩
  intro R
  rfl

/-- Transfer ANY actual physical piece lengths to the ORIGINAL native
dual vertex labels and DERIVE their exact total. This is the missing label
transport, not an assumed generic metric charge identity. -/
theorem source_dual_physical_piece_weight_sum {X β : Type*} [TopologicalSpace X]
    (C K : Set X) (Q : Graph (Set C) β) [Q.Finite]
    (hV : V(Q) = connectedComponentIn ((Subtype.val : C → X) ⁻¹' K)ᶜ ''
      ((Subtype.val : C → X) ⁻¹' K)ᶜ)
    (hP : (connectedComponentIn (C \ K) '' (C \ K)).Finite) :
    let P := connectedComponentIn (C \ K) '' (C \ K)
    letI := hP.fintype
    ∀ ℓ : P → ℝ≥0∞,∃ (e : V(Q) ≃ P) (w : Set C → ℝ≥0∞),
      (∀ R : V(Q),(e R).val = (Subtype.val : C → X) '' R.val) ∧
      (∀ R : V(Q),w R.val = ℓ (e R)) ∧
      (∑ R ∈ Q.vertexFinset,w R) = ∑ D : P,ℓ D := by
  classical
  let P := connectedComponentIn (C \ K) '' (C \ K)
  let := hP.fintype
  dsimp only
  intro ℓ
  let : Fintype V(Q) := Fintype.ofFinite _
  obtain ⟨e,he⟩ := source_dual_vertex_physical_piece_equiv C K Q hV
  let w : Set C → ℝ≥0∞ := fun R => if h : R ∈ V(Q) then ℓ (e ⟨R,h⟩) else 0
  have hw (R : V(Q)) : w R.val = ℓ (e R) := by simp only [w,dite_eq_left R.property]
  refine ⟨e,w,he,hw,?_⟩
  have hs : (∑ R ∈ Q.vertexFinset,w R) = ∑ R : V(Q),ℓ (e R) := by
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
