/-
Pinned planar-Euler reuse: qinz1yang/differential-geometry at bafefb7ce5ce7e40417641d67e6e95727b7bba1f.
Original path: DifferentialGeometry/Topology/Simplex/VertexHomeomorphism.lean. Original authorship and Apache-2.0 licence retained.
Local adaptation: module/public exposure, local import prefix and Lean compatibility.
No mathematical theorem statement is intentionally changed. See audit/references/PlanarEulerPortProvenance_2026-11-07.json.
-/
module
public import MCWDClassification.External.DifferentialGeometry.Topology.Simplex.Coordinates
public import MCWDClassification.External.DifferentialGeometry.Topology.Simplex.VertexMap
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Topology.Homeomorph.Lemmas

@[expose] public section
set_option backward.isDefEq.respectTransparency false

set_option autoImplicit false
noncomputable section
open Convexity.StdSimplex

namespace DifferentialGeometry.Simplex
variable {ι E : Type*} [Fintype ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E]


def vertexMapToHull (v : ι → E) : C(coordinateSet ℝ ι, convexHull ℝ (Set.range v)) where
  toFun x := ⟨vertexMap v x, vertexMap_mem_convexHull v x⟩
  continuous_toFun := (vertexMap v).continuous.subtype_mk _


theorem vertexMapToHull_surjective (v : ι → E) : Function.Surjective (vertexMapToHull v) := by
  intro x
  have hx : x.val ∈ Set.range (vertexMap v) := (range_vertexMap v).symm ▸ x.prop
  obtain ⟨y, hy⟩ := hx
  exact ⟨y, Subtype.ext hy⟩

def vertexHomeomorphism {v : ι → E} (hv : AffineIndependent ℝ v) :
    coordinateSet ℝ ι ≃ₜ convexHull ℝ (Set.range v) :=
  Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective (vertexMapToHull v)
    ⟨fun _ _ h => vertexMap_injective hv (congrArg Subtype.val h), vertexMapToHull_surjective v⟩)
    (vertexMapToHull v).continuous


@[simp]
theorem vertexHomeomorphism_apply {v : ι → E} (hv : AffineIndependent ℝ v)
    (x : coordinateSet ℝ ι) : (vertexHomeomorphism hv x : E) = ∑ i, x.val i • v i := rfl

end DifferentialGeometry.Simplex
