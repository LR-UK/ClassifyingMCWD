/-
Pinned planar-Euler reuse: qinz1yang/differential-geometry at bafefb7ce5ce7e40417641d67e6e95727b7bba1f.
Original path: DifferentialGeometry/Topology/SimplicialComplex/GeometricInclusion.lean. Original authorship and Apache-2.0 licence retained.
Local adaptation: module/public exposure, local import prefix and Lean compatibility.
No mathematical theorem statement is intentionally changed. See audit/references/PlanarEulerPortProvenance_2026-11-07.json.
-/
module
public import MCWDClassification.External.DifferentialGeometry.Topology.SimplicialComplex.GeometricRealizationMap
public import MCWDClassification.External.DifferentialGeometry.Topology.SimplicialComplex.OrderedMaps

@[expose] public section
set_option backward.isDefEq.respectTransparency false

set_option autoImplicit false
noncomputable section
open CategoryTheory Simplicial
namespace DifferentialGeometry.Topology.SimplicialComplex
universe u
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [LinearOrder E]
  {K L : Geometry.SimplicialComplex ℝ E}

omit [LinearOrder E] in
theorem geometricSpace_mono (h : K ≤ L) : K.space ⊆ L.space := by
  intro x hx
  obtain ⟨s, hs, hx⟩ := Geometry.SimplicialComplex.mem_space_iff.mp hx
  exact Geometry.SimplicialComplex.mem_space_iff.mpr ⟨s, h hs, hx⟩


def geometricInclusion (h : K ≤ L) : TopCat.of K.space ⟶ TopCat.of L.space :=
  TopCat.ofHom ⟨Set.inclusion (geometricSpace_mono h), continuous_subtype_val.subtype_mk _⟩

omit [LinearOrder E] in
@[simp]
theorem geometricInclusion_val (h : K ≤ L) (x : K.space) :
    (geometricInclusion h x : E) = x := rfl


@[reassoc]
theorem geometricSingularMap_inclusion (h : K ≤ L) :
    orderedInclusion h ≫ geometricSingularMap L =
      geometricSingularMap K ≫ TopCat.toSSet.map (geometricInclusion h) := by
  ext n s
  apply (TopCat.toSSetObjEquiv (TopCat.of L.space) n).injective
  apply ContinuousMap.ext
  intro x
  apply Subtype.ext
  rfl

@[reassoc]
theorem geometricRealizationMap_inclusion (h : K ≤ L) :
    SSet.toTop.map (orderedInclusion h) ≫ geometricRealizationMap L =
      geometricRealizationMap K ≫ geometricInclusion h := by
  apply (sSetTopAdj.homEquiv _ _).injective
  rw [sSetTopAdj.homEquiv_naturality_left, sSetTopAdj.homEquiv_naturality_right]
  simp only [geometricRealizationMap, Equiv.apply_symm_apply]
  exact geometricSingularMap_inclusion h

end DifferentialGeometry.Topology.SimplicialComplex
