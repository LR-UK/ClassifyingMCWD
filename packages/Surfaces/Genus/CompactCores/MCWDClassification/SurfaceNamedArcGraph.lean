module
public import MCWDClassification.NamedEdgeDegreeTwoCycles
public import Mathlib.Topology.UnitInterval

@[expose] public section
set_option autoImplicit false
noncomputable section
open Set
open scoped Graph
namespace MCWDClassification

/- Generalisation of NamedArcGraphConstruction to an arbitrary carrier.
The graph construction and incidence proofs are unchanged; no planar
embedding or circle-recognition conclusion is assumed. -/
/-- Named curved edges retain their actual parametrizations; parallel edges are allowed. -/
def surfaceNamedArcGraph {α β : Type*} (V : Set α) (F : Set β)
    (d : β → ℝ → α) (hv : ∀ e ∈ F, d e 0 ∈ V ∧ d e 1 ∈ V) : Graph α β where
  vertexSet := V
  edgeSet := F
  IsLink e x y := e ∈ F ∧ ((x = d e 0 ∧ y = d e 1) ∨ (x = d e 1 ∧ y = d e 0))
  isLink_symm := by intro e he; constructor; intro x y h; exact ⟨he,h.2.elim (fun h => Or.inr ⟨h.2,h.1⟩) (fun h => Or.inl ⟨h.2,h.1⟩)⟩
  eq_or_eq_of_isLink_of_isLink := by intro e x y u v h h'; rcases h.2 with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> rcases h'.2 with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp
  edge_mem_iff_exists_isLink := by intro e; exact ⟨fun he => ⟨d e 0,d e 1,he,Or.inl ⟨rfl,rfl⟩⟩,fun ⟨_,_,he,_⟩ => he⟩
  left_mem_of_isLink := by intro e x y h; rcases h.2 with ⟨rfl,_⟩ | ⟨rfl,_⟩; exact (hv e h.1).1; exact (hv e h.1).2

theorem surfaceNamedArcGraph_inc_iff {α β : Type*} (V : Set α) (F : Set β)
    (d : β → ℝ → α) (hv : ∀ e ∈ F, d e 0 ∈ V ∧ d e 1 ∈ V) (e : β) (x : α) :
    (surfaceNamedArcGraph V F d hv).Inc e x ↔ e ∈ F ∧ (x = d e 0 ∨ x = d e 1) := by
  constructor
  · rintro ⟨y,he,h⟩; exact ⟨he,h.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)⟩
  · rintro ⟨he,h|h⟩; exact ⟨d e 1,he,Or.inl ⟨h,rfl⟩⟩; exact ⟨d e 0,he,Or.inr ⟨h,rfl⟩⟩

/-- The degree is exactly the number of named incident arcs: no two-edge
parallel cycle is collapsed by this conversion. -/
theorem surfaceNamedArcGraph_degree {α β : Type*} [DecidableEq α] (V : Finset α) (F : Finset β)
    (d : β → ℝ → α) (hv : ∀ e ∈ F, d e 0 ∈ V ∧ d e 1 ∈ V)
    (hne : ∀ e ∈ F, d e 0 ≠ d e 1) (x : α) :
    (surfaceNamedArcGraph V F d hv).degree x = (F.filter (fun e => x = d e 0 ∨ x = d e 1)).card := by
  classical
  let G := surfaceNamedArcGraph V F d hv
  have hi : G.incidenceSet x = ↑(F.filter (fun e => x = d e 0 ∨ x = d e 1)) := by
    ext e; simp only [Graph.mem_incidenceSet,Finset.mem_coe,Finset.mem_filter]
    exact surfaceNamedArcGraph_inc_iff V F d hv e x
  rw [Graph.degree_eq_ncard_incidenceSet,hi,Set.ncard_coe_finset]
  intro e h
  have h' : e ∈ F ∧ ((x = d e 0 ∧ x = d e 1) ∨ (x = d e 1 ∧ x = d e 0)) := h
  rcases h'.2 with ⟨h0,h1⟩ | ⟨h1,h0⟩ <;> exact hne e h'.1 (h0.symm.trans h1)

#print axioms surfaceNamedArcGraph
#print axioms surfaceNamedArcGraph_inc_iff
#print axioms surfaceNamedArcGraph_degree
end MCWDClassification
