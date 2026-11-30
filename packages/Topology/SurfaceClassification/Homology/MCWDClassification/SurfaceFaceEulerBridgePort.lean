module
/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license; original attribution retained.
Selected original source: qinz1yang/differential-geometry at bafefb7ce5ce7e40417641d67e6e95727b7bba1f.
Original file: DifferentialGeometry/Topology/PiecewiseLinear/EulerPolyhedra.lean.
Only module/public exposure and local import paths are changed.
-/
public import MCWDClassification.External.DifferentialGeometry.Topology.PiecewiseLinear.PLBallSphere
public import MCWDClassification.External.DifferentialGeometry.Topology.SimplicialComplex.GeometricEulerCharacteristic

@[expose] public section

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

open DifferentialGeometry.Topology.SimplicialComplex
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

noncomputable def eulerChar (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces] : ℤ :=
  faceEulerChar K.toPreAbstractSimplicialComplex

theorem eulerChar_eq_singular (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (k : Type) [Field k] :
    eulerChar K = Homology.eulerChar k (TopCat.of K.space) :=
  (eulerChar_geometricSpace_eq_faceEulerChar K k).symm

end DifferentialGeometry.Topology.PiecewiseLinear

#print axioms DifferentialGeometry.Topology.PiecewiseLinear.eulerChar
#print axioms DifferentialGeometry.Topology.PiecewiseLinear.eulerChar_eq_singular
