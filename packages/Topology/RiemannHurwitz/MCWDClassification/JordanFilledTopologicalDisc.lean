module
public import MCWDClassification.BoundedJordanDomainCell
public import MCWDClassification.JordanPlaneNormalization
public import MCWDClassification.ClosedTopologicalDiscs
public import Mathlib.Analysis.Convex.GaugeRescale

@[expose] public section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Metric Schoenflies
namespace MCWDClassification

/-- The filled Jordan region in the chosen complex coordinates is an
actual closed topological disc. Reuse Schoenflies normalization and
Mathlib's existing convex-set radial homeomorphism to the unit ball. -/
theorem isClosedTopologicalDisc_image_filled_jordan
    (e : Plane ≃ₜ ℂ) {C : Set Plane} (hC : TauCeti.IsJordanCurve C) :
    IsClosedTopologicalDisc (e '' (C ∪ inside C)) := by
  obtain ⟨f, hfC, hfI⟩ := exists_jordan_plane_normalization hC
  have hf : f '' (C ∪ inside C) = Plane.closedSquare 0 1 := by
    rw [image_union, hfC, hfI, ← inside_modelCurve, modelCurve_union_inside]
  have hne : (interior (Plane.closedSquare 0 1)).Nonempty := by
    rw [interior_closedSquare_zero_one]
    exact ⟨0, Plane.mem_openSquare_self zero_lt_one⟩
  obtain ⟨g, _, hgraw, _⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall
    (Plane.convex_closedSquare 0 1) hne (Plane.isBounded_closedSquare 0 1)
  have hg : g '' Plane.closedSquare 0 1 = closedBall (0 : Plane) 1 := by
    simpa only [(Plane.isClosed_closedSquare 0 1).closure_eq] using hgraw
  let c := Complex.orthonormalBasisOneI.repr
  let H : Plane ≃ₜ ℂ := f.trans (g.trans c.symm.toHomeomorph)
  have hH : H '' (C ∪ inside C) = closedBall (0 : ℂ) 1 := by
    change (c.symm ∘ g ∘ f) '' (C ∪ inside C) = _
    rw [image_comp, image_comp, hf, hg]
    simpa only [map_zero] using c.symm.image_closedBall (0 : Plane) 1
  let a : ↥(C ∪ inside C) ≃ₜ ↥(closedBall (0 : ℂ) 1) :=
    (H.isEmbedding.homeomorphImage (C ∪ inside C)).trans (Homeomorph.setCongr hH)
  let b : ↥(C ∪ inside C) ≃ₜ ↥(e '' (C ∪ inside C)) :=
    e.isEmbedding.homeomorphImage (C ∪ inside C)
  exact ⟨1, zero_lt_one, ⟨a.symm.trans b⟩⟩

end MCWDClassification
