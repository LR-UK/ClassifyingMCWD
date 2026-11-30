module
public import MCWDClassification.PolygonalConnectorEndpointGerms
public import MCWDClassification.PolygonalArcComplexVertexData
@[expose] public section
noncomputable section
open Set Filter Function Schoenflies
open scoped Topology
open LeanEval.Topology.ClassificationOfSurfaces.Moise
namespace MCWDClassification

/-- The SAME original connector endpoint branches in ORIGINAL complex
coordinates, ready for the existing complex-sector API. No selected
replacement carrier, star or branch data is assumed. -/
theorem polygonal_connector_complex_three_segment_germs
    (J : PolygonalCircle) {m : ℕ} (B : PreArc m)
    (hp : B.vertex 0 ∈ J.carrier)
    (hmeet : J.carrier ∩ B.carrier = {B.vertex 0}) :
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
    polygonal_connector_endpoint_three_segment_germs J B hp hmeet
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
