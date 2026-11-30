module
/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
/- Selected original ConvexCone; Apache-2.0.
Pinned qinz1yang/differential-geometry bafefb7ce5ce7e40417641d67e6e95727b7bba1f.
Original selected statements and proof bodies retained. -/
public import MCWDClassification.SurfaceConvexConePort
public import MCWDClassification.SurfaceCompactFrontierRayPort

@[expose] public section
open Set Topology
namespace DifferentialGeometry.Topology.PiecewiseLinear
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem coneComplex_space_eq_of_convex [DecidableEq E] {C : Set E}
    (hC : Convex ℝ C) (hCc : IsCompact C) {p : E} (hp : p ∈ C)
    {L : Geometry.SimplicialComplex ℝ E} (hpL : IsConeBase p L)
    (hL : L.space = frontier C) : (coneComplex hpL).space = C := by
  ext x
  rw [mem_coneComplex_space_iff]
  constructor
  · rintro (rfl | ⟨z, hz, s, hs, hs', rfl⟩)
    · exact hp
    · rw [add_smul_sub_eq_combo]
      exact hC hp (hCc.isClosed.frontier_subset (hL ▸ hz)) (by linarith) hs.le (by ring)
  · intro hx
    by_cases hxp : x = p
    · exact Or.inl hxp
    obtain ⟨r, hr, hz⟩ := DifferentialGeometry.Analysis.IsCompact.exists_mem_frontier_add_smul hCc
        hx hxp
    have hr0 : 0 < r := lt_of_lt_of_le zero_lt_one hr
    refine Or.inr ⟨p + r • (x - p), hL.symm ▸ hz, r⁻¹, inv_pos.mpr hr0,
      (inv_le_one₀ hr0).mpr hr, ?_⟩
    rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hr0.ne', one_smul, add_sub_cancel]

end DifferentialGeometry.Topology.PiecewiseLinear

#print axioms DifferentialGeometry.Topology.PiecewiseLinear.coneComplex_space_eq_of_convex
