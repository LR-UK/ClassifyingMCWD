module
public import MCWDClassification.NamedEdgeCurvedJordanCycle
@[expose] public section
noncomputable section
open Set Schoenflies unitInterval
open scoped Graph
namespace MCWDClassification
/-- Named curved edges retain their actual parametrizations; parallel edges are allowed. -/
def namedArcGraph {β : Type*} (V : Set Plane) (F : Set β)
    (d : β → ℝ → Plane) (hv : ∀ e ∈ F, d e 0 ∈ V ∧ d e 1 ∈ V) : Graph Plane β where
  vertexSet := V
  edgeSet := F
  IsLink e x y := e ∈ F ∧ ((x = d e 0 ∧ y = d e 1) ∨ (x = d e 1 ∧ y = d e 0))
  isLink_symm := by intro e he; constructor; intro x y h; exact ⟨he,h.2.elim (fun h => Or.inr ⟨h.2,h.1⟩) (fun h => Or.inl ⟨h.2,h.1⟩)⟩
  eq_or_eq_of_isLink_of_isLink := by intro e x y u v h h'; rcases h.2 with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> rcases h'.2 with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp
  edge_mem_iff_exists_isLink := by intro e; exact ⟨fun he => ⟨d e 0,d e 1,he,Or.inl ⟨rfl,rfl⟩⟩,fun ⟨_,_,he,_⟩ => he⟩
  left_mem_of_isLink := by intro e x y h; rcases h.2 with ⟨rfl,_⟩ | ⟨rfl,_⟩; exact (hv e h.1).1; exact (hv e h.1).2

theorem namedArcGraph_inc_iff {β : Type*} (V : Set Plane) (F : Set β)
    (d : β → ℝ → Plane) (hv : ∀ e ∈ F, d e 0 ∈ V ∧ d e 1 ∈ V) (e : β) (x : Plane) :
    (namedArcGraph V F d hv).Inc e x ↔ e ∈ F ∧ (x = d e 0 ∨ x = d e 1) := by
  constructor
  · rintro ⟨y,he,h⟩; exact ⟨he,h.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)⟩
  · rintro ⟨he,h|h⟩; exact ⟨d e 1,he,Or.inl ⟨h,rfl⟩⟩; exact ⟨d e 0,he,Or.inr ⟨h,rfl⟩⟩

/-- The finite graph and its drawing are constructed from actual named arcs,
without replacing the arcs by polygonal edges. -/
theorem namedArcGraph_isDrawing {β : Type*} (V : Set Plane) (F : Set β)
    (d : β → ℝ → Plane) (hv : ∀ e ∈ F, d e 0 ∈ V ∧ d e 1 ∈ V)
    (hp : ∀ e ∈ F, ContinuousOn (d e) I ∧ InjOn (d e) I)
    (hvertex : ∀ e ∈ F, ∀ x ∈ V, x ∈ d e '' I → x = d e 0 ∨ x = d e 1)
    (hinter : ∀ e ∈ F, ∀ f ∈ F, e ≠ f → d e '' I ∩ d f '' I ⊆ V) :
    (namedArcGraph V F d hv).IsDrawing d := by
  refine ⟨?_,?_,?_⟩
  · intro e he; exact ⟨(hp e he).1,(hp e he).2,he,Or.inl ⟨rfl,rfl⟩⟩
  · intro e x y v hl hv' hve
    have hh := hvertex e hl.1 v hv' hve
    rcases hl.2 with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩; exact hh; exact hh.symm
  · intro e f he hf hne p hpe hpf
    have hvp := hinter e he f hf hne ⟨hpe,hpf⟩
    exact ⟨hvp,(namedArcGraph_inc_iff ..).mpr ⟨he,hvertex e he p hvp hpe⟩,
      (namedArcGraph_inc_iff ..).mpr ⟨hf,hvertex f hf p hvp hpf⟩⟩

/-- The degree is exactly the number of named incident arcs: no two-edge
parallel cycle is collapsed by this conversion. -/
theorem namedArcGraph_degree {β : Type*} (V : Finset Plane) (F : Finset β)
    (d : β → ℝ → Plane) (hv : ∀ e ∈ F, d e 0 ∈ V ∧ d e 1 ∈ V)
    (hne : ∀ e ∈ F, d e 0 ≠ d e 1) (x : Plane) :
    (namedArcGraph V F d hv).degree x = (F.filter (fun e => x = d e 0 ∨ x = d e 1)).card := by
  classical
  let G := namedArcGraph V F d hv
  have hi : G.incidenceSet x = ↑(F.filter (fun e => x = d e 0 ∨ x = d e 1)) := by
    ext e; simp only [Graph.mem_incidenceSet,Finset.mem_coe,Finset.mem_filter]
    exact namedArcGraph_inc_iff V F d hv e x
  rw [Graph.degree_eq_ncard_incidenceSet,hi,Set.ncard_coe_finset]
  intro e h
  have h' : e ∈ F ∧ ((x = d e 0 ∧ x = d e 1) ∨ (x = d e 1 ∧ x = d e 0)) := h
  rcases h'.2 with ⟨h0,h1⟩ | ⟨h1,h0⟩ <;> exact hne e h'.1 (h0.symm.trans h1)
end MCWDClassification

