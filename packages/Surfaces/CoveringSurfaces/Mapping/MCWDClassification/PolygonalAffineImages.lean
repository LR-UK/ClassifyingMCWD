module
public import MCWDClassification.PolygonalJordanNeighborhood
public import Mathlib.LinearAlgebra.AffineSpace.AffineEquiv

@[expose] public section
open Set Schoenflies
namespace MCWDClassification

/-- An affine coordinate map sends the actual finite polygonal carrier
to the carrier of the same finite vertex list with its vertices mapped. -/
theorem affineMap_image_polygonal_carrier (f : Plane →ᵃ[ℝ] Plane) :
    ∀ vs : List Plane, f '' poly vs = poly (vs.map f) := by
  intro vs
  induction vs with
  | nil => simp
  | cons u vs ih =>
    cases vs with
    | nil => simp
    | cons v rest =>
      change f '' (segment ℝ u v ∪ poly (v :: rest)) =
        segment ℝ (f u) (f v) ∪ poly ((v :: rest).map f)
      rw [image_union, image_segment ℝ f, ih]

/-- Polygonality is preserved by actual affine maps, without an arbitrary
topological change of coordinates. -/
theorem isPolygonal_image_affineMap {C : Set Plane} (hC : IsPolygonal C)
    (f : Plane →ᵃ[ℝ] Plane) : IsPolygonal (f '' C) := by
  obtain ⟨vs, rfl⟩ := hC
  exact ⟨vs.map f, affineMap_image_polygonal_carrier f vs⟩

/-- In particular a translation used for countable boundary avoidance
preserves the actual finite polygonal boundary. -/
theorem isPolygonal_image_addRight {C : Set Plane} (hC : IsPolygonal C) (a : Plane) :
    IsPolygonal ((Homeomorph.addRight a) '' C) := by
  let f := (AffineEquiv.constVAdd ℝ Plane a).toAffineMap
  have heq : (f : Plane → Plane) = Homeomorph.addRight a := by
    funext z
    change a + z = z + a
    exact add_comm _ _
  rw [← heq]
  exact isPolygonal_image_affineMap hC f

end MCWDClassification
