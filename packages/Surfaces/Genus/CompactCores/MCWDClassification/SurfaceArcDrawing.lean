module
public import MCWDClassification.SurfaceNamedArcGraph
public import Mathlib.Topology.ContinuousOn

@[expose] public section
set_option autoImplicit false
noncomputable section
open Set unitInterval
open scoped Graph
namespace MCWDClassification

/-- Parametrized edges with exactly the vertex/edge intersection conditions
used by the existing plane drawing. The carrier may be any topological space. -/
structure SurfaceArcDrawing {α β : Type*} [TopologicalSpace α]
    (G : Graph α β) (d : β → ℝ → α) : Prop where
  edge_param : ∀ ⦃e⦄, e ∈ E(G) →
    ContinuousOn (d e) I ∧ InjOn (d e) I ∧ G.IsLink e (d e 0) (d e 1)
  vertex_mem_edgeArc : ∀ ⦃e x y v⦄, G.IsLink e x y → v ∈ V(G) →
    v ∈ d e '' I → v = x ∨ v = y
  edge_inter : ∀ ⦃e f : β⦄, e ∈ E(G) → f ∈ E(G) → e ≠ f →
    ∀ ⦃p⦄, p ∈ d e '' I → p ∈ d f '' I → p ∈ V(G) ∧ G.Inc e p ∧ G.Inc f p

/-- The actual carrier of a drawing, without any planar embedding assumption. -/
def surfaceDrawingCarrier {α β : Type*} [TopologicalSpace α]
    (G : Graph α β) (d : β → ℝ → α) : Set α :=
  V(G) ∪ ⋃ e ∈ E(G), d e '' I

/-- The finite graph and its drawing are constructed from actual named arcs,
without replacing the arcs by polygonal edges. -/
theorem surfaceNamedArcGraph_isDrawing {α β : Type*} [TopologicalSpace α] (V : Set α) (F : Set β)
    (d : β → ℝ → α) (hv : ∀ e ∈ F, d e 0 ∈ V ∧ d e 1 ∈ V)
    (hp : ∀ e ∈ F, ContinuousOn (d e) I ∧ InjOn (d e) I)
    (hvertex : ∀ e ∈ F, ∀ x ∈ V, x ∈ d e '' I → x = d e 0 ∨ x = d e 1)
    (hinter : ∀ e ∈ F, ∀ f ∈ F, e ≠ f → d e '' I ∩ d f '' I ⊆ V) :
    SurfaceArcDrawing (surfaceNamedArcGraph V F d hv) d := by
  refine ⟨?_,?_,?_⟩
  · intro e he; exact ⟨(hp e he).1,(hp e he).2,he,Or.inl ⟨rfl,rfl⟩⟩
  · intro e x y v hl hv' hve
    have hh := hvertex e hl.1 v hv' hve
    rcases hl.2 with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩; exact hh; exact hh.symm
  · intro e f he hf hne p hpe hpf
    have hvp := hinter e he f hf hne ⟨hpe,hpf⟩
    exact ⟨hvp,(surfaceNamedArcGraph_inc_iff ..).mpr ⟨he,hvertex e he p hvp hpe⟩,
      (surfaceNamedArcGraph_inc_iff ..).mpr ⟨hf,hvertex f hf p hvp hpf⟩⟩


namespace SurfaceArcDrawing
variable {α β : Type*} [TopologicalSpace α]
    {G : Graph α β} {d : β → ℝ → α}

/-- Injective parametrizations force the two ends of every drawn edge
to be distinct, in any ambient space. -/
theorem link_endpoints_ne (hd : SurfaceArcDrawing G d)
    {e : β} {x y : α} (hl : G.IsLink e x y) : x ≠ y := by
  obtain ⟨_, hi, he⟩ := hd.edge_param hl.edge_mem
  rcases hl.eq_and_eq_or_eq_and_eq he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · intro h
    have := hi (show (0 : ℝ) ∈ I from ⟨le_rfl, zero_le_one⟩)
      (show (1 : ℝ) ∈ I from ⟨zero_le_one, le_rfl⟩) h
    norm_num at this
  · intro h
    have := hi (show (0 : ℝ) ∈ I from ⟨le_rfl, zero_le_one⟩)
      (show (1 : ℝ) ∈ I from ⟨zero_le_one, le_rfl⟩) h.symm
    norm_num at this

/-- Outside the actual vertices a point belongs to at most one edge. -/
theorem unique_edge_at (hd : SurfaceArcDrawing G d)
    {e f : β} (he : e ∈ E(G)) (hf : f ∈ E(G))
    {x : α} (hx : x ∉ V(G)) (hxe : x ∈ d e '' I) (hxf : x ∈ d f '' I) :
    e = f := by
  by_contra hne
  exact hx (hd.edge_inter he hf hne hxe hxf).1
end SurfaceArcDrawing

#print axioms surfaceNamedArcGraph_isDrawing
#print axioms SurfaceArcDrawing.link_endpoints_ne
#print axioms SurfaceArcDrawing.unique_edge_at
end MCWDClassification
