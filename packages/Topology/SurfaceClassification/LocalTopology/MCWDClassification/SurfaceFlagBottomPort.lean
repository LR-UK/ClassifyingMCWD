module
/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
/- Selected original DualCells declarations; Apache-2.0.
Pinned qinz1yang/differential-geometry bafefb7ce5ce7e40417641d67e6e95727b7bba1f.
Selected statements and proof bodies unchanged. -/
public import MCWDClassification.SurfaceDualCellsPort
@[expose] public section
open Set Topology
namespace DifferentialGeometry.Topology.PiecewiseLinear
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

open Classical in
theorem IsFlag.exists_bot {K : Geometry.SimplicialComplex ℝ E} {d : Finset (Finset E)}
    (hd : IsFlag K d) (hne : d.Nonempty) : ∃ e ∈ d, ∀ s ∈ d, e ⊆ s := by
  classical
  obtain ⟨e, he, hmin⟩ := d.exists_min_image Finset.card hne
  refine ⟨e, he, fun s hs => ?_⟩
  rcases hd.subset_or_subset he hs with h | h
  · exact h
  · exact (Finset.eq_of_subset_of_card_le h (hmin s hs)).symm.subset

end DifferentialGeometry.Topology.PiecewiseLinear
#print axioms DifferentialGeometry.Topology.PiecewiseLinear.IsFlag.exists_bot
