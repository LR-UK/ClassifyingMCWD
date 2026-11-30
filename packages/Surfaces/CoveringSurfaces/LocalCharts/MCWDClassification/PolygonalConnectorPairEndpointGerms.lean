module
public import MCWDClassification.PolygonalConnectorComplexGerms
public import Mathlib.LinearAlgebra.AffineSpace.Midpoint
@[expose] public section
noncomputable section
open Set Function Filter Schoenflies
open scoped Topology
open LeanEval.Topology.ClassificationOfSurfaces.Moise
namespace MCWDClassification
/-- Two original segments sharing p cannot have a second intersection
confined to one other point: their midpoint would be a third intersection.
This derives the exact ray intersection for proper cut endpoints even when
BOTH endpoints lie on the same original boundary component. -/
theorem plane_segments_inter_eq_singleton_of_pair_subset
    (p a b q : Schoenflies.Plane) (hpq : p ≠ q)
    (hsub : segment ℝ p a ∩ segment ℝ p b ⊆ {p,q}) :
    segment ℝ p a ∩ segment ℝ p b = {p} := by
  have hp : p ∈ segment ℝ p a ∩ segment ℝ p b := ⟨left_mem_segment ℝ _ _,left_mem_segment ℝ _ _⟩
  ext z
  constructor
  · intro hz
    rcases mem_insert_iff.mp (hsub hz) with hzp | hzq
    · exact hzp
    · have hq : q ∈ segment ℝ p a ∩ segment ℝ p b := mem_singleton_iff.mp hzq ▸ hz
      have hm := ((convex_segment p a).inter (convex_segment p b)).midpoint_mem hp hq
      rcases mem_insert_iff.mp (hsub hm) with hmp | hmq
      · exact False.elim (hpq ((midpoint_eq_left_iff (R := ℝ)).mp hmp))
      · exact False.elim (hpq ((midpoint_eq_right_iff (R := ℝ)).mp (mem_singleton_iff.mp hmq)))
  · rintro rfl
    exact hp
/-- The existing original polygon/PreArc endpoint construction, requiring
only the TRUE two-endpoint contact of a proper cut, not a globally unique
endpoint on that original boundary. The three actual rays are DERIVED. -/
theorem polygonal_connector_pair_endpoint_three_segment_germs
    (J : PolygonalCircle) {m : ℕ} (B : PreArc m)
    (hp : B.vertex 0 ∈ J.carrier)
    (hmeet : J.carrier ∩ B.carrier ⊆ {B.vertex 0,B.vertex (m+1)}) :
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
    apply plane_segments_inter_eq_singleton_of_pair_subset p v c (B.vertex (m+1))
      (B.vertex_inj.ne (by omega : (0 : ℕ) ≠ m+1))
    intro x hx
    exact hmeet ⟨hsv hx.1,hsc hx.2⟩
  obtain ⟨hgerm,_⟩ := preArc_endpoint_segment_germs B
  exact ⟨a,b,c,hpa,hpb,hpc,hab,hbranch a hsa,hbranch b hsb,hsa,hsb,hsc,hboundary,hgerm⟩


/-- Same original three-branch data in the fixed complex coordinates. -/
theorem polygonal_connector_pair_endpoint_complex_three_segment_germs
    (J : PolygonalCircle) {m : ℕ} (B : PreArc m)
    (hp : B.vertex 0 ∈ J.carrier)
    (hmeet : J.carrier ∩ B.carrier ⊆ {B.vertex 0,B.vertex (m+1)}) :
    let H := EremenkosConjecture.complexPlaneHomeomorph
    let C := H ⁻¹' J.carrier
    let P := H ⁻¹' B.carrier
    let p := H.symm (B.vertex 0)
    ∃ a b c : ℂ,p ≠ a ∧ p ≠ b ∧ p ≠ c ∧
      segment ℝ p a ∩ segment ℝ p b = {p} ∧
      segment ℝ p a ∩ segment ℝ p c = {p} ∧
      segment ℝ p b ∩ segment ℝ p c = {p} ∧
      segment ℝ p a ⊆ C ∧ segment ℝ p b ⊆ C ∧ segment ℝ p c ⊆ P ∧
      (∀ᶠ z in 𝓝 p,z ∈ C ↔ z ∈ segment ℝ p a ∪ segment ℝ p b) ∧
      ∀ᶠ z in 𝓝 p,z ∈ P ↔ z ∈ segment ℝ p c := by
  let H := EremenkosConjecture.complexPlaneHomeomorph
  let p0 := B.vertex 0
  let p := H.symm p0
  obtain ⟨a,b,c,hpa,hpb,hpc,hab,hac,hbc,hsa,hsb,hsc,hCg,hPg⟩ :=
    polygonal_connector_pair_endpoint_three_segment_germs J B hp hmeet
  have hseg (v : Schoenflies.Plane) :
      H ⁻¹' segment ℝ p0 v = segment ℝ p (H.symm v) :=
    complexPlaneHomeomorph_preimage_segment p0 v
  have htrans (v w : Schoenflies.Plane)
      (hint : segment ℝ p0 v ∩ segment ℝ p0 w = {p0}) :
      segment ℝ p (H.symm v) ∩ segment ℝ p (H.symm w) = {p} := by
    rw [←hseg v,←hseg w,←preimage_inter,hint]
    ext z
    change H z = p0 ↔ z = p
    have hHp : H p = p0 := H.apply_symm_apply p0
    rw [←hHp]
    exact H.injective.eq_iff
  have hsub (v : Schoenflies.Plane) (S : Set Schoenflies.Plane)
      (hv : segment ℝ p0 v ⊆ S) : segment ℝ p (H.symm v) ⊆ H ⁻¹' S := by
    intro z hz
    have hm : z ∈ H ⁻¹' segment ℝ p0 v := (hseg v).symm ▸ hz
    exact hv hm
  have hHp : H p = p0 := H.apply_symm_apply p0
  have hct : Tendsto H (𝓝 p) (𝓝 p0) := by
    have hh : ContinuousAt H p := H.continuous.continuousAt
    change Tendsto H (𝓝 p) (𝓝 (H p)) at hh
    rwa [hHp] at hh
  refine ⟨H.symm a,H.symm b,H.symm c,
    fun heq => hpa (H.symm.injective heq),fun heq => hpb (H.symm.injective heq),
    fun heq => hpc (H.symm.injective heq),htrans a b hab,htrans a c hac,htrans b c hbc,
    hsub a J.carrier hsa,hsub b J.carrier hsb,hsub c B.carrier hsc,?_,?_⟩
  · filter_upwards [hct.eventually hCg] with z hz
    have hh : z ∈ H ⁻¹' J.carrier ↔ z ∈ H ⁻¹' (segment ℝ p0 a ∪ segment ℝ p0 b) := hz
    rwa [preimage_union,hseg a,hseg b] at hh
  · filter_upwards [hct.eventually hPg] with z hz
    have hh : z ∈ H ⁻¹' B.carrier ↔ z ∈ H ⁻¹' segment ℝ p0 c := hz
    rwa [hseg c] at hh

end MCWDClassification
