module
/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
public import MCWDClassification.External.DifferentialGeometry.Topology.PiecewiseLinear.ComponentComplex
public import MCWDClassification.External.DifferentialGeometry.Topology.PiecewiseLinear.CircleManifoldClassification
public import MCWDClassification.External.DifferentialGeometry.Topology.PiecewiseLinear.CircleComponentConnectivity

@[expose] public section
set_option backward.isDefEq.respectTransparency false


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem IsCombinatorialManifold.exists_iUnion_isPLSphere_one
    {K : Geometry.SimplicialComplex ℝ E} [Finite K.faces]
    (hK : IsCombinatorialManifold 1 K) :
    ∃ (n : ℕ) (C : Fin n → Set E), (∀ i, IsPLSphere 1 (C i)) ∧
      (Pairwise fun i j => Disjoint (C i) (C j)) ∧ K.space = ⋃ i, C i := by
  classical
  let _ : Finite (ConnectedComponents K.space) := finite_connectedComponents_space K
  let _ := Fintype.ofFinite (ConnectedComponents K.space)
  let e := (Fintype.equivFin (ConnectedComponents K.space)).symm
  refine ⟨_, fun i => (PiecewiseLinear.connectedComponentComplex K (e i)).space, ?_, ?_, ?_⟩
  · intro i
    let _ : Finite (PiecewiseLinear.connectedComponentComplex K (e i)).faces :=
      (connectedComponentComplex_faces_finite K (e i)).to_subtype
    exact isPLSphere_one_of_edgeGraph_connected _ (hK.connectedComponentComplex (e i))
      (edgeGraph_connected_of_isConnected_space _
        (isConnected_connectedComponentComplex_space K (e i)))
  · intro i j hij
    exact pairwise_disjoint_connectedComponentComplex_space K
      (fun heq => hij (e.injective heq))
  · change K.space = ⋃ i, (PiecewiseLinear.connectedComponentComplex K (e i)).space
    exact (iUnion_connectedComponentComplex_space K).symm.trans
      (e.surjective.iUnion_comp
        (fun c => (PiecewiseLinear.connectedComponentComplex K c).space)).symm

end DifferentialGeometry.Topology.PiecewiseLinear
