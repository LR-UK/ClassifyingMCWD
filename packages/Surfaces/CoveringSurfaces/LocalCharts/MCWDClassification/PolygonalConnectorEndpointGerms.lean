module
public import MCWDClassification.PolygonalVertexRayGerm
public import MCWDClassification.PolygonalArcLocalEdgeGeometry
public import MCWDClassification.External.ClassificationOfSurfaces.Moise.PolygonalCrosscut
@[expose] public section
noncomputable section
open Set Metric Filter Function Schoenflies
open scoped Topology
open LeanEval.Topology.ClassificationOfSurfaces.Moise
open LeanEval.Topology.ClassificationOfSurfaces.Moise.PolygonalCircle
namespace MCWDClassification

/-- The original polygon has its two ACTUAL incident segment branches
near every vertex; finite nonincident edges are excluded by its own radius. -/
theorem polygonalCircle_vertex_two_segment_germ (J : PolygonalCircle) (i : ZMod J.n) :
    ∀ᶠ x in 𝓝 (J.vertex i),x ∈ J.carrier ↔
      x ∈ segment ℝ (J.vertex i) (J.vertex (i+1)) ∪
        segment ℝ (J.vertex i) (J.vertex (i-1)) := by
  obtain ⟨r,hr,_,_,hsep⟩ := J.exists_featureRadius
  have hsep' : ∀ a b : ZMod J.n,a ≠ b → a ≠ b+1 →
      ∀ y ∈ J.edgeSegment b,r < dist (J.vertex a) y := by
    intro a b hab hab1 y hy
    have := hsep a b hab hab1 y hy
    linarith
  filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hr : J.vertex i ∈ ball (J.vertex i) r)] with x hx
  constructor
  · intro hxc
    have hi := J.mem_incident_edge_of_mem_carrier_of_dist_lt hsep' hxc
      (by simpa only [mem_ball,dist_comm] using hx)
    rcases hi with hi | hi
    · exact Or.inl hi
    · right
      simpa only [PolygonalCircle.edgeSegment,sub_add_cancel,segment_symm] using hi
  · rintro (h | h)
    · exact mem_iUnion.mpr ⟨i,h⟩
    · exact mem_iUnion.mpr ⟨i-1,by
        simpa only [PolygonalCircle.edgeSegment,sub_add_cancel,segment_symm] using h⟩

/-- ANY original boundary point has two genuine segment branches. Existing
polygon refinement preserves the exact carrier and all old vertices; it is
not an assumed local star or a replacement boundary. -/
theorem polygonalCircle_point_two_segment_germ (J : PolygonalCircle)
    {p : Schoenflies.Plane} (hp : p ∈ J.carrier) :
    ∃ a b : Schoenflies.Plane,p ≠ a ∧ p ≠ b ∧
      segment ℝ p a ∩ segment ℝ p b = {p} ∧
      segment ℝ p a ⊆ J.carrier ∧ segment ℝ p b ⊆ J.carrier ∧
      ∀ᶠ x in 𝓝 p,x ∈ J.carrier ↔ x ∈ segment ℝ p a ∪ segment ℝ p b := by
  obtain ⟨D,hcar,h0,_⟩ := J.exists_refinement_vertex_zero hp
  let a := D.vertex 1
  let b := D.vertex (-1)
  have hpa : p ≠ a := by simpa only [h0,zero_add] using D.adjacent_ne 0
  have hpb : p ≠ b := by simpa only [neg_add_cancel,h0] using (D.adjacent_ne (-1)).symm
  have hinter : segment ℝ p a ∩ segment ℝ p b = {p} := by
    have hh := D.consecutive_inter (-1)
    have h12 : (-1 : ZMod D.n)+2 = 1 := by ring
    simpa only [neg_add_cancel,h12,h0,a,b,segment_symm,inter_comm] using hh
  have hsa : segment ℝ p a ⊆ J.carrier := by
    intro x hx
    rw [←hcar]
    exact mem_iUnion.mpr ⟨0,by simpa only [PolygonalCircle.edgeSegment,zero_add,h0] using hx⟩
  have hsb : segment ℝ p b ⊆ J.carrier := by
    intro x hx
    rw [←hcar]
    exact mem_iUnion.mpr ⟨-1,by simpa only [PolygonalCircle.edgeSegment,neg_add_cancel,h0,segment_symm] using hx⟩
  refine ⟨a,b,hpa,hpb,hinter,hsa,hsb,?_⟩
  simpa only [hcar,h0,zero_add,zero_sub,a,b] using polygonalCircle_vertex_two_segment_germ D 0

/-- The SAME actual polygonal connector endpoint gives THREE genuine
segment branches: two original boundary branches and the original first
connector edge. Pairwise intersection is ONLY the hub, with all germs
derived from original polygon/PreArc data. No endpoint star is a premise. -/
theorem polygonal_connector_endpoint_three_segment_germs
    (J : PolygonalCircle) {m : ℕ} (B : PreArc m)
    (hp : B.vertex 0 ∈ J.carrier)
    (hmeet : J.carrier ∩ B.carrier = {B.vertex 0}) :
    let p := B.vertex 0
    ∃ a b c : Schoenflies.Plane,p ≠ a ∧ p ≠ b ∧ p ≠ c ∧
      segment ℝ p a ∩ segment ℝ p b = {p} ∧
      segment ℝ p a ∩ segment ℝ p c = {p} ∧
      segment ℝ p b ∩ segment ℝ p c = {p} ∧
      segment ℝ p a ⊆ J.carrier ∧ segment ℝ p b ⊆ J.carrier ∧
      segment ℝ p c ⊆ B.carrier ∧
      (∀ᶠ x in 𝓝 p,x ∈ J.carrier ↔ x ∈ segment ℝ p a ∪ segment ℝ p b) ∧
      ∀ᶠ x in 𝓝 p,x ∈ B.carrier ↔ x ∈ segment ℝ p c := by
  let p := B.vertex 0
  obtain ⟨a,b,hpa,hpb,hab,hsa,hsb,hboundary⟩ := polygonalCircle_point_two_segment_germ J hp
  let c := B.vertex 1
  have hpc : p ≠ c := B.vertex_inj.ne (by omega : (0 : ℕ) ≠ 1)
  have hsc : segment ℝ p c ⊆ B.carrier := B.edge_subset_carrier (i := 0) (Nat.zero_le m)
  have hbranch (v : Schoenflies.Plane) (hsv : segment ℝ p v ⊆ J.carrier) :
      segment ℝ p v ∩ segment ℝ p c = {p} := by
    ext x
    constructor
    · intro hx
      exact hmeet ▸ ⟨hsv hx.1,hsc hx.2⟩
    · rintro rfl
      exact ⟨left_mem_segment ℝ _ _,left_mem_segment ℝ _ _⟩
  obtain ⟨hgerm,_⟩ := preArc_endpoint_segment_germs B
  exact ⟨a,b,c,hpa,hpb,hpc,hab,hbranch a hsa,hbranch b hsb,hsa,hsb,hsc,hboundary,hgerm⟩

end MCWDClassification
