module
public import MCWDClassification.PolygonalCirclePredicates

@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
open LeanEval.Topology.ClassificationOfSurfaces.Moise
namespace MCWDClassification

/-- Away from its finite vertex set, the ACTUAL polygonal circle agrees
locally with one genuine edge, with the point in the open edge. Segment
incidence comes from the existing polygonal-circle witness, not an assumed
analytic atlas. -/
theorem polygonalCircle_nonvertex_locally_one_edge
    (J : PolygonalCircle) {p : Schoenflies.Plane} (hp : p ∈ J.carrier)
    (hpv : p ∉ range J.vertex) :
    ∃ i : ZMod J.n,
      p ∈ openSegment ℝ (J.vertex i) (J.vertex (i + 1)) ∧
      ∀ᶠ q in 𝓝 p, q ∈ J.carrier ↔ q ∈ J.edgeSegment i := by
  classical
  obtain ⟨i, hpi⟩ := mem_iUnion.mp hp
  have hcon (k : ZMod J.n) : J.edgeSegment k ∩ J.edgeSegment (k + 1) =
      {J.vertex (k + 1)} := by
    simpa only [PolygonalCircle.edgeSegment, add_assoc, one_add_one_eq_two]
      using J.consecutive_inter k
  have hother (j : ZMod J.n) (hji : j ≠ i) : p ∉ J.edgeSegment j := by
    intro hpj
    by_cases hij1 : i = j + 1
    · have hmem : p ∈ J.edgeSegment j ∩ J.edgeSegment (j + 1) :=
        ⟨hpj, hij1 ▸ hpi⟩
      rw [hcon j] at hmem
      exact hpv ⟨j + 1, (mem_singleton_iff.mp hmem).symm⟩
    by_cases hji1 : j = i + 1
    · have hmem : p ∈ J.edgeSegment i ∩ J.edgeSegment (i + 1) :=
        ⟨hpi, hji1 ▸ hpj⟩
      rw [hcon i] at hmem
      exact hpv ⟨i + 1, (mem_singleton_iff.mp hmem).symm⟩
    exact disjoint_left.mp
      (J.disjoint_edgeSegment_of_nonAdjacent ⟨hji.symm, hij1, hji1⟩) hpi hpj
  have hlocal (j : ZMod J.n) :
      ∀ᶠ q in 𝓝 p, q ∈ J.edgeSegment j → j = i := by
    by_cases hji : j = i
    · exact Eventually.of_forall (fun _ _ => hji)
    · filter_upwards [(J.isClosed_edgeSegment j).isOpen_compl.mem_nhds (hother j hji)]
        with q hq hqj
      exact (hq hqj).elim
  have hlocalall : ∀ᶠ q in 𝓝 p, ∀ j, q ∈ J.edgeSegment j → j = i :=
    eventually_all.mpr hlocal
  refine ⟨i, mem_openSegment_of_ne_left_right
    (fun h => hpv ⟨i, h⟩) (fun h => hpv ⟨i + 1, h⟩) hpi, ?_⟩
  filter_upwards [hlocalall] with q hq
  constructor
  · intro hqc
    obtain ⟨j, hqj⟩ := mem_iUnion.mp hqc
    exact hq j hqj ▸ hqj
  · intro hqi
    exact mem_iUnion.mpr ⟨i, hqi⟩

end MCWDClassification
