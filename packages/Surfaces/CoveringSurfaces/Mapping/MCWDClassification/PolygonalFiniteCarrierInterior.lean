module
public import MCWDClassification.OriginalPolygonalQCutTwoCells
@[expose] public section
noncomputable section
open Set Schoenflies
namespace MCWDClassification

/-- The elementary empty-interior proof for a polygon edge in the checked
Moise port, specialized to arbitrary endpoints. The perpendicular vector
excludes a full affine span; degenerate segments are singletons. -/
theorem plane_segment_interior_empty (p q : Plane) : interior (segment ℝ p q) = ∅ := by
  by_cases hpq : p = q
  · subst q
    simp
  rw [←Set.not_nonempty_iff_eq_empty]
  intro hinterior
  have hspan : affineSpan ℝ (segment ℝ p q) = ⊤ :=
    (convex_segment p q).interior_nonempty_iff_affineSpan_eq_top.mp hinterior
  have hpair : affineSpan ℝ ({p,q} : Set Plane) = ⊤ := by
    rw [←affineSpan_convexHull,convexHull_pair]
    exact hspan
  set dx : ℝ := q 0 - p 0 with hdx
  set dy : ℝ := q 1 - p 1 with hdy
  let v : Plane := WithLp.toLp 2 ![p 0 - dy,p 1 + dx]
  have hvline : v ∈ affineSpan ℝ ({p,q} : Set Plane) := by rw [hpair]; trivial
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq] at hvline
  obtain ⟨t,ht⟩ := hvline
  have ht0 := congrArg (fun z : Plane => z 0) ht
  have ht1 := congrArg (fun z : Plane => z 1) ht
  simp only [AffineMap.lineMap_apply,vsub_eq_sub,vadd_eq_add,PiLp.add_apply,
    PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul] at ht0 ht1
  change t * (q 0 - p 0) + p 0 = p 0 - dy at ht0
  change t * (q 1 - p 1) + p 1 = p 1 + dx at ht1
  have ht0' := congrArg (fun x : ℝ => x * dy) ht0
  have ht1' := congrArg (fun x : ℝ => x * dx) ht1
  rw [hdy] at ht0 ht0'
  rw [hdx] at ht1 ht1'
  have hdx0 : dx = 0 := by
    rw [hdx]
    nlinarith [sq_nonneg (q 0 - p 0),sq_nonneg (q 1 - p 1)]
  have hdy0 : dy = 0 := by
    rw [hdy]
    nlinarith [sq_nonneg (q 0 - p 0),sq_nonneg (q 1 - p 1)]
  apply hpq
  ext j
  fin_cases j
  · change p 0 = q 0
    rw [hdx] at hdx0
    linarith
  · change p 1 = q 1
    rw [hdy] at hdy0
    linarith

/-- Every actual finite polygonal carrier has empty planar interior,
including degenerate/empty raw lists. -/
theorem polygonal_carrier_interior_empty {P : Set Plane} (hP : IsPolygonal P) :
    interior P = ∅ := by
  obtain ⟨ws,rfl⟩ := hP
  induction ws with
  | nil => simp
  | cons a ws ih =>
      cases ws with
      | nil => simp
      | cons b ws =>
          rw [poly_cons_cons,interior_union_isClosed_of_interior_empty
            (isCompact_segment a b).isClosed ih,plane_segment_interior_empty]

/-- The literal union of the ORIGINAL target frontier and every selected
physical polygonal cut is closed with EMPTY interior. This discharges
the geometric Baire premise for joint countable avoidance. -/
theorem finite_polygonal_boundary_cut_carrier_closed_empty_interior
    {Ω : Set Plane} (hΩ : IsOpen Ω) (T : Finset (Set Plane))
    (hT : ∀ P ∈ T,IsPolygonal P) :
    IsClosed (frontier Ω ∪ ⋃ P ∈ T,P) ∧ interior (frontier Ω ∪ ⋃ P ∈ T,P) = ∅ := by
  have hclosed : IsClosed (⋃ P ∈ T,P) :=
    isClosed_biUnion_finset (fun P hP => (hT P hP).isCompact.isClosed)
  have hfinite : ∀ t : Finset (Set Plane),(∀ P ∈ t,IsPolygonal P) → interior (⋃ P ∈ t,P) = ∅ := by
    intro t
    induction t using Finset.induction_on with
    | empty => simp
    | @insert P t hPt ih =>
        intro ht
        have hP := ht P (Finset.mem_insert_self P t)
        have hi := ih (fun Q hQ => ht Q (Finset.mem_insert_of_mem hQ))
        rw [Finset.set_biUnion_insert,
          interior_union_isClosed_of_interior_empty hP.isCompact.isClosed hi,
          polygonal_carrier_interior_empty hP]
  refine ⟨isClosed_frontier.union hclosed,?_⟩
  rw [interior_union_isClosed_of_interior_empty isClosed_frontier (hfinite T hT)]
  simpa only [frontier_compl] using interior_frontier hΩ.isClosed_compl

end MCWDClassification
