module
public import MCWDClassification.PolygonalAnalyticArcCharts

@[expose] public section
noncomputable section
open Set Metric Filter
open scoped Topology
open LeanEval.Topology.ClassificationOfSurfaces.Moise
open LeanEval.Topology.ClassificationOfSurfaces.Moise.PolygonalCircle
namespace MCWDClassification

/-- Inside the endpoint-length scale, the actual segment agrees with its
outward unit ray. Direction and short-ray reconstruction are existing Moise APIs. -/
theorem segment_iff_unit_ray_of_dist_lt {p q x : Schoenflies.Plane} {r : ℝ}
    (hpq : p ≠ q) (hr : r ≤ ‖q-p‖) (hx : dist x p < r) :
    x ∈ segment ℝ p q ↔ ∃ t : ℝ, 0 ≤ t ∧
      planeComplexEquiv (x-p) = t • (complexDirection (planeComplexEquiv (q-p))
        (by simpa using planeComplexEquiv.injective.ne (sub_ne_zero.mpr hpq.symm)) : ℂ) := by
  let u : Circle := complexDirection (planeComplexEquiv (q-p))
    (by simpa using planeComplexEquiv.injective.ne (sub_ne_zero.mpr hpq.symm))
  change x ∈ segment ℝ p q ↔ ∃ t : ℝ, 0 ≤ t ∧ planeComplexEquiv (x-p) = t • (u : ℂ)
  constructor
  · intro hs
    by_cases hxp : x = p
    · subst x
      exact ⟨0,le_rfl,by simp⟩
    · have hz : planeComplexEquiv (x-p) ≠ 0 := by
        simpa using planeComplexEquiv.injective.ne (sub_ne_zero.mpr hxp)
      have hd := complexDirection_sub_eq_of_mem_segment hpq hs hxp
      refine ⟨‖planeComplexEquiv (x-p)‖,norm_nonneg _,?_⟩
      have he := norm_mul_complexDirection (planeComplexEquiv (x-p)) hz
      rw [hd] at he
      simpa only [Complex.real_smul] using he.symm
  · rintro ⟨t,ht,he⟩
    by_cases ht0 : t = 0
    · have hxp : x = p := by
        apply sub_eq_zero.mp
        apply planeComplexEquiv.injective
        simpa [ht0] using he
      subst x
      exact left_mem_segment ℝ p q
    · have htpos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
      have htnorm : ‖planeComplexEquiv (x-p)‖ = t := by
        rw [he,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht,Circle.norm_coe,mul_one]
      have htr : t < r := by
        rw [← htnorm,norm_planeComplexEquiv]
        simpa only [dist_eq_norm] using hx
      have hray : planeComplexEquiv (x-p) ∈ openRadialRay u r :=
        ⟨t,⟨htpos,htr⟩,by simpa only [Complex.real_smul] using he.symm⟩
      have hs := vertex_add_symm_mem_segment_of_mem_openRadialRay
        (p := p) (sub_ne_zero.mpr hpq.symm) hr hray
      simpa only [planeComplexEquiv.symm_apply_apply,add_sub_cancel,add_sub_cancel_left] using hs

/-- The actual polygon supplies its own uniform neighbourhood scale. In
that scale each vertex carrier is exactly its two distinct outward unit rays. -/
theorem polygonalCircle_exists_uniform_vertex_ray_germ (J : PolygonalCircle) :
    ∃ r : ℝ, 0 < r ∧ ∀ i : ZMod J.n, ∀ x ∈ ball (J.vertex i) r,
      x ∈ J.carrier ↔
        (∃ t : ℝ, 0 ≤ t ∧ planeComplexEquiv (x-J.vertex i) = t • (J.outgoingDirection i : ℂ)) ∨
        (∃ t : ℝ, 0 ≤ t ∧ planeComplexEquiv (x-J.vertex i) = t • (J.incomingRayDirection i : ℂ)) := by
  obtain ⟨r,hr,hlen,_,hsep⟩ := J.exists_featureRadius
  have hlen' : ∀ i : ZMod J.n, r < dist (J.vertex i) (J.vertex (i+1)) := by
    intro i; have := hlen i; linarith
  have hsep' : ∀ i j : ZMod J.n, i ≠ j → i ≠ j+1 →
      ∀ y ∈ J.edgeSegment j, r < dist (J.vertex i) y := by
    intro i j hij hij1 y hy
    have := hsep i j hij hij1 y hy
    linarith
  refine ⟨r,hr,?_⟩
  intro i x hx
  have hout : x ∈ J.edgeSegment i ↔
      ∃ t : ℝ, 0 ≤ t ∧ planeComplexEquiv (x-J.vertex i) = t • (J.outgoingDirection i : ℂ) := by
    apply segment_iff_unit_ray_of_dist_lt (J.adjacent_ne i) _ hx
    simpa [dist_eq_norm,norm_sub_rev] using (hlen' i).le
  have hin : x ∈ J.edgeSegment (i-1) ↔
      ∃ t : ℝ, 0 ≤ t ∧ planeComplexEquiv (x-J.vertex i) = t • (J.incomingRayDirection i : ℂ) := by
    rw [PolygonalCircle.edgeSegment,sub_add_cancel,segment_symm]
    apply segment_iff_unit_ray_of_dist_lt _ _ hx
    · simpa only [sub_add_cancel] using (J.adjacent_ne (i-1)).symm
    · simpa only [sub_add_cancel,dist_eq_norm] using (hlen' (i-1)).le
  constructor
  · intro hxc
    have hi := J.mem_incident_edge_of_mem_carrier_of_dist_lt hsep' hxc
      (by simpa only [mem_ball,dist_comm] using hx)
    exact hi.elim (fun h => Or.inl (hout.mp h)) (fun h => Or.inr (hin.mp h))
  · rintro (h | h)
    · exact mem_iUnion.mpr ⟨i,hout.mpr h⟩
    · exact mem_iUnion.mpr ⟨i-1,hin.mpr h⟩

/-- Nondegeneracy is already proved from the polygon incidence axioms:
these are actual unit directions and cannot be the same positive ray. -/
theorem polygonalCircle_vertex_unit_directions (J : PolygonalCircle) (i : ZMod J.n) :
    ‖(J.outgoingDirection i : ℂ)‖ = 1 ∧
    ‖(J.incomingRayDirection i : ℂ)‖ = 1 ∧
    (J.outgoingDirection i : ℂ) ≠ (J.incomingRayDirection i : ℂ) := by
  refine ⟨Circle.norm_coe _,Circle.norm_coe _,?_⟩
  intro he
  exact J.outgoingDirection_ne_incomingRayDirection i (Circle.ext he)

/-- Fixed project complex coordinates agree with the source's actual linear isometry. -/
theorem polygon_planeComplexEquiv_complexPlaneHomeomorph (z : ℂ) :
    planeComplexEquiv (EremenkosConjecture.complexPlaneHomeomorph z) = z := by
  rw [complexPlaneHomeomorph_eq_orthonormalBasis]
  exact Complex.orthonormalBasisOneI.repr.symm_apply_apply z

/-- The same actual two-ray germ, in the complex-plane coordinates used by
the meromorphic target. No corner certificate or ray atlas is an extra input. -/
theorem polygonalCircle_exists_complex_vertex_ray_germ (J : PolygonalCircle) :
    ∃ r : ℝ, 0 < r ∧ ∀ i : ZMod J.n,
      ∀ z ∈ ball (planeComplexEquiv (J.vertex i)) r,
      EremenkosConjecture.complexPlaneHomeomorph z ∈ J.carrier ↔
        (∃ t : ℝ, 0 ≤ t ∧ z-planeComplexEquiv (J.vertex i) = t • (J.outgoingDirection i : ℂ)) ∨
        (∃ t : ℝ, 0 ≤ t ∧ z-planeComplexEquiv (J.vertex i) = t • (J.incomingRayDirection i : ℂ)) := by
  obtain ⟨r,hr,hg⟩ := polygonalCircle_exists_uniform_vertex_ray_germ J
  refine ⟨r,hr,?_⟩
  intro i z hz
  have hx : EremenkosConjecture.complexPlaneHomeomorph z ∈ ball (J.vertex i) r := by
    rw [mem_ball,← planeComplexEquiv.dist_map,polygon_planeComplexEquiv_complexPlaneHomeomorph]
    exact hz
  simpa only [map_sub,polygon_planeComplexEquiv_complexPlaneHomeomorph] using
    hg i (EremenkosConjecture.complexPlaneHomeomorph z) hx

/-- The complementary two-sector description also has a derived positive
radius; this retains the existing source's exact angular regions. -/
theorem polygonalCircle_exists_uniform_vertex_sector_germ (J : PolygonalCircle) :
    ∃ r : ℝ, 0 < r ∧ ∀ i : ZMod J.n,
      ball (J.vertex i) r \ J.carrier = J.vertexForwardSector i r ∪ J.vertexBackwardSector i r := by
  obtain ⟨r,hr,hlen,_,hsep⟩ := J.exists_featureRadius
  refine ⟨r,hr,?_⟩
  intro i
  apply J.ball_diff_carrier_eq_vertexSectors
  · intro i j hij hij1 y hy
    have := hsep i j hij hij1 y hy
    linarith
  · intro i
    have := hlen i
    linarith

end MCWDClassification
