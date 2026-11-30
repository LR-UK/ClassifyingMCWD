module
/-
Copyright (c) 2026 Álvaro Begué. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Álvaro Begué
Generic-carrier adaptation of Schoenflies/Graph/CycleJordan.lean.
The final two-arc gluing reuses Tau Ceti; no planar separation is used.
-/
public import MCWDClassification.SurfaceArcDrawing
public import MCWDClassification.SurfaceArcConcatenation
public import TauCeti.Topology.JordanCurve.Path

@[expose] public section
set_option autoImplicit false
noncomputable section
open Set unitInterval Graph
open MCWDClassification.SurfaceArcs
open scoped Graph
namespace MCWDClassification
variable {X β : Type*} [TopologicalSpace X]
    {G : Graph X β} {drawing : β → ℝ → X}
variable {e f : β} {u v w z : X} {W D : List β}

/-- The actual interval image of one named edge in its original carrier. -/
def surfaceEdgeArc (drawing : β → ℝ → X) (e : β) : Set X := drawing e '' I

theorem surfaceEdgeArc_subset_surfaceDrawingCarrier (he : e ∈ E(G)) :
    surfaceEdgeArc drawing e ⊆ surfaceDrawingCarrier G drawing :=
  subset_union_of_subset_right (subset_biUnion_of_mem he) _

/-- Each actual drawn edge is an arc between its named endpoints. -/
theorem SurfaceArcDrawing.edge_isArcBetween (h : SurfaceArcDrawing G drawing)
    (hl : G.IsLink e u v) : IsArcBetween (surfaceEdgeArc drawing e) u v := by
  obtain ⟨hc,hi,hlink⟩ := h.edge_param hl.edge_mem
  have base : IsArcBetween (surfaceEdgeArc drawing e) (drawing e 0) (drawing e 1) :=
    ⟨drawing e,hc,hi,rfl,rfl,rfl⟩
  rcases hl.eq_and_eq_or_eq_and_eq hlink with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact base
  · exact base.reverse

def surfaceEdgesCover (drawing : β → ℝ → X) (W : List β) : Set X :=
  ⋃ e ∈ W, surfaceEdgeArc drawing e

omit [TopologicalSpace X] in
theorem mem_surfaceEdgesCover_iff :
    z ∈ surfaceEdgesCover drawing W ↔ ∃ e ∈ W, z ∈ surfaceEdgeArc drawing e := by
  simp [surfaceEdgesCover]

omit [TopologicalSpace X] in
theorem mem_surfaceEdgesCover (he : e ∈ W) (hz : z ∈ surfaceEdgeArc drawing e) : z ∈ surfaceEdgesCover drawing W :=
  mem_surfaceEdgesCover_iff.2 ⟨e, he, hz⟩

omit [TopologicalSpace X] in
@[simp]
theorem surfaceEdgesCover_nil : surfaceEdgesCover drawing ([] : List β) = ∅ := by
  simp [surfaceEdgesCover]

omit [TopologicalSpace X] in
@[simp]
theorem surfaceEdgesCover_cons :
    surfaceEdgesCover drawing (e :: W) = surfaceEdgeArc drawing e ∪ surfaceEdgesCover drawing W := by
  ext z
  simp [surfaceEdgesCover]

omit [TopologicalSpace X] in
theorem surfaceEdgesCover_mono (h : W ⊆ D) : surfaceEdgesCover drawing W ⊆ surfaceEdgesCover drawing D :=
  fun _ hz ↦ let ⟨_, he, hze⟩ := mem_surfaceEdgesCover_iff.1 hz; mem_surfaceEdgesCover (h he) hze

/-- A list of edges of the graph occupies part of what the graph occupies. -/
theorem surfaceEdgesCover_subset_surfaceDrawingCarrier (hW : ∀ e ∈ W, e ∈ E(G)) :
    surfaceEdgesCover drawing W ⊆ surfaceDrawingCarrier G drawing := by
  intro z hz
  obtain ⟨e, he, hze⟩ := mem_surfaceEdgesCover_iff.1 hz
  exact surfaceEdgeArc_subset_surfaceDrawingCarrier (hW e he) hze

/-! ### A drawn graph has no loops

This is not a hypothesis anywhere in this file; it is a consequence of the drawing condition,
and it is what makes the degenerate cycle — a loop, with the empty path back — impossible. -/

/-- **An edge of a drawn graph has two distinct ends.** An edge with equal ends would be drawn
by an arc whose parametrisation returns to its start, which its injectivity forbids. -/
theorem SurfaceArcDrawing.ne_of_isLink (h : SurfaceArcDrawing G drawing) (hl : G.IsLink e u v) : u ≠ v := by
  rintro rfl
  obtain ⟨g, -, hinj, -, hg0, hg1⟩ := h.edge_isArcBetween hl
  have : (0 : ℝ) = 1 := hinj Schoenflies.zero_mem_I Schoenflies.one_mem_I (hg0.trans hg1.symm)
  norm_num at this

theorem SurfaceArcDrawing.not_isLoopAt (h : SurfaceArcDrawing G drawing) (e : β) (u : X) :
    ¬ G.IsLoopAt e u :=
  fun hloop ↦ h.ne_of_isLink hloop rfl

/-! ### The realisation of a path

The induction carries the *existence* of an arc, not a parametrisation. Its one geometric
step is `SurfaceArcDrawing.first_edge_meets_rest`. -/

/-- **The first edge's arc meets the rest of the path only at the waypoint.** Two cases, and
neither is geometric beyond the workhorse `SurfaceArcDrawing.arcs_meet_at_vertex`: if the rest
takes the same edge again, the source is one of its ends; if it takes a different one, a
common point is a vertex incident with both, so it is the source or the waypoint. Either way a
point that was the source would put the source among the vertices the rest visits, which is
what the path's freshness clause forbids. -/
theorem SurfaceArcDrawing.first_edge_meets_rest (h : SurfaceArcDrawing G drawing) (hl : G.IsLink e u w)
    (hW : ∀ f ∈ W, f ∈ E(G)) (hfresh : u ∉ G.walkVertices w W)
    (hze : z ∈ surfaceEdgeArc drawing e) (hzW : z ∈ surfaceEdgesCover drawing W) : z = w := by
  obtain ⟨f, hf, hzf⟩ := mem_surfaceEdgesCover_iff.1 hzW
  -- Taking the same edge again would put the source among the vertices the rest visits.
  have hef : e ≠ f := by
    rintro rfl
    exact hfresh (mem_walkVertices_of_mem_covered ⟨e, hf, hl.inc_left⟩)
  obtain ⟨-, hinc, hincf⟩ := h.edge_inter hl.edge_mem (hW f hf) hef hze hzf
  rcases hinc.eq_or_eq_of_isLink hl with rfl | rfl
  · exact absurd (mem_walkVertices_of_mem_covered ⟨f, hf, hincf⟩) hfresh
  · rfl

/-- **The realisation of a path is an arc between its two ends.** The path must go somewhere:
the empty path draws the empty set, which is not an arc.

The induction is on the path, at the source end, and what it carries is the existence of the
arc. At each step the first edge's arc and the rest's arc meet only at the waypoint
(`SurfaceArcDrawing.first_edge_meets_rest`), so `SurfaceArcs.IsArcBetween.concatenate` glues
them. -/
theorem SurfaceArcDrawing.path_isArcBetween (h : SurfaceArcDrawing G drawing) (hP : G.IsPath u W v)
    (hne : W ≠ []) : IsArcBetween (surfaceEdgesCover drawing W) u v := by
  induction hP with
  | nil => exact absurd rfl hne
  | @cons u w v e W hl hP hfresh ih =>
    rcases eq_or_ne W [] with rfl | hW
    · -- A single edge: the rest contributes nothing, and the path arrives where the edge does.
      obtain rfl : w = v := hP.isWalk.eq_of_nil
      simpa using h.edge_isArcBetween hl
    · refine surfaceEdgesCover_cons ▸ (h.edge_isArcBetween hl).concatenate (ih hW) ?_
      exact fun z hze hzW ↦
        h.first_edge_meets_rest hl (fun f hf ↦ hP.edge_mem hf) hfresh hze hzW

/-! ### The realisation of a cycle -/

/-- The detour of a cycle is a path with at least one edge — an empty detour would return to
where it set out, and the edge it is a detour for has two distinct ends — so it is drawn by an
arc between those ends. -/
theorem SurfaceArcDrawing.detour_isArcBetween (h : SurfaceArcDrawing G drawing) (hc : G.IsCycleThrough e u v D) :
    IsArcBetween (surfaceEdgesCover drawing D) u v := by
  refine h.path_isArcBetween hc.isPath fun hD ↦ ?_
  exact h.ne_of_isLink hc.isLink (hD ▸ hc.isPath.isWalk).eq_of_nil

/-- **The detour of a cycle meets the edge only at the edge's two ends.** A common point lies
on the edge and on some edge of the detour, which the detour does not contain, so it is a
vertex incident with the edge — and an edge has only its two ends. -/
theorem SurfaceArcDrawing.detour_meets_edge (h : SurfaceArcDrawing G drawing) (hc : G.IsCycleThrough e u v D)
    (hzD : z ∈ surfaceEdgesCover drawing D) (hze : z ∈ surfaceEdgeArc drawing e) : z = u ∨ z = v := by
  obtain ⟨f, hf, hzf⟩ := mem_surfaceEdgesCover_iff.1 hzD
  have hef : e ≠ f := fun hEq ↦ hc.notMem (hEq ▸ hf)
  obtain ⟨-, hinc, -⟩ :=
    h.edge_inter hc.isLink.edge_mem (hc.isPath.edge_mem hf) hef hze hzf
  exact hinc.eq_or_eq_of_isLink hc.isLink

/-- **The detour and the edge meet in exactly the edge's two ends.** The inclusion
`SurfaceArcDrawing.detour_meets_edge` is what `TauCeti.isJordanCurve_range_union_range_of_inter_eq_pair` consumes;
the reverse one is free, since both ends are endpoints of both arcs. -/
theorem SurfaceArcDrawing.cycle_inter (h : SurfaceArcDrawing G drawing) (hc : G.IsCycleThrough e u v D) :
    surfaceEdgesCover drawing D ∩ surfaceEdgeArc drawing e = {u, v} := by
  have hD := h.detour_isArcBetween hc
  have hE := h.edge_isArcBetween hc.isLink
  refine Set.eq_of_subset_of_subset (fun z hz ↦ h.detour_meets_edge hc hz.1 hz.2) ?_
  rintro z (rfl | rfl)
  exacts [⟨hD.left_mem, hE.left_mem⟩, ⟨hD.right_mem, hE.right_mem⟩]


/-- A drawn named-edge cycle in an arbitrary Hausdorff carrier is a
Jordan curve. The final two-arc gluing is the existing Tau Ceti theorem. -/
theorem SurfaceArcDrawing.cycle_isJordanCurve [T2Space X]
    (h : SurfaceArcDrawing G drawing) (hc : G.IsCycleThrough e u v D) :
    TauCeti.IsJordanCurve (surfaceEdgesCover drawing (e :: D)) := by
  obtain ⟨γ,hγ,hγrange⟩ := (h.detour_isArcBetween hc).exists_injective_path
  obtain ⟨δ,hδ,hδrange⟩ := (h.edge_isArcBetween hc.isLink).exists_injective_path
  have hmeet : range γ ∩ range δ = {u,v} := by
    rw [hγrange,hδrange]
    exact h.cycle_inter hc
  have hJ := TauCeti.isJordanCurve_range_union_range_of_inter_eq_pair hγ hδ hmeet
  have heq : range γ ∪ range δ = surfaceEdgesCover drawing (e :: D) := by
    rw [hγrange,hδrange,surfaceEdgesCover_cons,union_comm]
  exact heq ▸ hJ


#print axioms surfaceEdgeArc_subset_surfaceDrawingCarrier
#print axioms SurfaceArcDrawing.edge_isArcBetween
#print axioms surfaceEdgesCover_subset_surfaceDrawingCarrier
#print axioms SurfaceArcDrawing.first_edge_meets_rest
#print axioms SurfaceArcDrawing.path_isArcBetween
#print axioms SurfaceArcDrawing.cycle_inter
#print axioms SurfaceArcDrawing.cycle_isJordanCurve
end MCWDClassification
