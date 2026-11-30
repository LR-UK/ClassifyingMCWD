module
public import MCWDClassification.PolygonalAffineImages
public import MCWDClassification.JordanSeparationBridge
public import MCWDClassification.External.ClassificationOfSurfaces.Moise.PolygonalSchoenflies

@[expose] public section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Metric
open LeanEval.Topology.ClassificationOfSurfaces.Moise
namespace MCWDClassification

/-- The existing solid-convex-frontier Jordan theorem, in the same
Euclidean plane coordinates as the finite polygonal constructions. -/
theorem isJordanCurve_frontier_triangle
    {C : Set Schoenflies.Plane} (hC : IsTriangle C) : TauCeti.IsJordanCurve (frontier C) := by
  let c := Complex.orthonormalBasisOneI.repr.symm
  have hconv : Convex ℝ (c '' C) := hC.convex.linear_image c.toLinearMap
  have hne : (interior (c '' C)).Nonempty := by
    change (interior (c.toHomeomorph '' C)).Nonempty
    rw [← c.toHomeomorph.image_interior]
    exact hC.infinite_interior.nonempty.image c
  have hj := TauCeti.isJordanCurve_frontier_of_convex hconv hne
    ((hC.isCompact.image c.continuous).isBounded)
  change TauCeti.IsJordanCurve (frontier (c.toHomeomorph '' C)) at hj
  rw [← c.toHomeomorph.image_frontier] at hj
  exact (TauCeti.isJordanCurve_image_homeomorph_iff c.toHomeomorph).mp hj

/-- A physical polygonal circle is a Jordan curve in the SAME predicate
used by the paper interfaces. Reuses the checked relative polygonal
Schoenflies theorem and the solid-convex frontier theorem. -/
theorem isJordanCurve_polygonalCircle (J : PolygonalCircle) :
    TauCeti.IsJordanCurve J.carrier := by
  obtain ⟨h, _, ⟨C, hC, hboundary, _⟩, _⟩ :=
    J.polygonal_schoenflies_rel univ isOpen_univ (subset_univ _)
  apply (TauCeti.isJordanCurve_image_homeomorph_iff h).mp
  rw [hboundary]
  exact isJordanCurve_frontier_triangle hC

/-- The actual cyclic segment carrier is polygonal in the existing
finite-vertex-list predicate; no topological image is substituted. -/
theorem isPolygonal_polygonalCircle (J : PolygonalCircle) :
    Schoenflies.IsPolygonal J.carrier := by
  classical
  have he (k : ℕ) : Schoenflies.IsPolygonal (J.edgeSegment (k : ZMod J.n)) :=
    Schoenflies.isPolygonal_segment _ _
  have hprefix : ∀ m : ℕ, Schoenflies.IsPolygonal
      (⋃ k ∈ Finset.range (m + 1), J.edgeSegment (k : ZMod J.n)) := by
    intro m
    induction m with
    | zero => simpa using he 0
    | succ m ih =>
      have hsplit : (⋃ k ∈ Finset.range (m + 1 + 1), J.edgeSegment (k : ZMod J.n)) =
          (⋃ k ∈ Finset.range (m + 1), J.edgeSegment (k : ZMod J.n)) ∪
            J.edgeSegment ((m + 1 : ℕ) : ZMod J.n) := by
        rw [Finset.range_add_one, Finset.set_biUnion_insert]
        exact union_comm _ _
      rw [show m.succ + 1 = m + 1 + 1 from rfl, hsplit]
      apply ih.union (he (m + 1))
      refine ⟨J.vertex ((m + 1 : ℕ) : ZMod J.n), ?_, ?_⟩
      · apply mem_iUnion₂.mpr
        refine ⟨m, Finset.mem_range.mpr (Nat.lt_succ_self m), ?_⟩
        simpa [PolygonalCircle.edgeSegment, Nat.cast_add] using
          right_mem_segment ℝ (J.vertex (m : ZMod J.n)) (J.vertex ((m : ZMod J.n) + 1))
      · exact left_mem_segment ℝ _ _
  have hall : (⋃ k ∈ Finset.range J.n, J.edgeSegment (k : ZMod J.n)) = J.carrier := by
    ext x
    constructor
    · intro hx
      obtain ⟨k, _, hk⟩ := mem_iUnion₂.mp hx
      exact mem_iUnion.mpr ⟨(k : ZMod J.n), hk⟩
    · intro hx
      obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      refine mem_iUnion₂.mpr ⟨i.val, Finset.mem_range.mpr (ZMod.val_lt i), ?_⟩
      simpa only [ZMod.natCast_zmod_val] using hi
  have hn : J.n - 1 + 1 = J.n := by have := J.three_le; omega
  simpa only [hn, hall] using hprefix (J.n - 1)

end MCWDClassification
