module
public import MCWDClassification.PolygonalConnectorPairEndpointGerms
public import MCWDClassification.JordanCurveAxisCharts
@[expose] public section
noncomputable section
open Set Function Filter Schoenflies
open scoped Topology
open LeanEval.Topology.ClassificationOfSurfaces.Moise (PolygonalCircle)
namespace MCWDClassification
/-- Every TRUE endpoint of the ORIGINAL finite proper polygonal cuts has
THREE actual segment branches for the WHOLE target barrier. Both endpoints
may belong to the same original boundary: finite two-endpoint contact
still DERIVES distinct rays. No star, ray, corner or local chart conclusion
is supplied. The exact original target/cut carriers are retained. -/
theorem finite_polygonal_target_cut_endpoint_three_segment_germs
    {ι : Type*} [Fintype ι] {Ω : Set ℂ} (hΩ : IsOpen Ω)
    (s : Finset (Set ℂ)) (hJ : ∀ C ∈ s,TauCeti.IsJordanCurve C)
    (hdis : ∀ C ∈ s,∀ D ∈ s,C ≠ D → Disjoint C D)
    (hfront : frontier Ω = ⋃ C ∈ s,C)
    (hPoly : ∀ C ∈ s,∃ J : PolygonalCircle,J.carrier = EremenkosConjecture.complexPlaneHomeomorph '' C)
    (A : ι → Set ℂ) (p q : ι → ℂ)
    (hpoly : ∀ i,IsPolygonal (EremenkosConjecture.complexPlaneHomeomorph '' A i))
    (harc : ∀ i,IsArcBetween (EremenkosConjecture.complexPlaneHomeomorph '' A i)
      (EremenkosConjecture.complexPlaneHomeomorph (p i)) (EremenkosConjecture.complexPlaneHomeomorph (q i)))
    (hinterior : ∀ i,A i \ {p i,q i} ⊆ Ω)
    (hends : ∀ i,p i ∈ frontier Ω ∧ q i ∈ frontier Ω)
    (hpair : Pairwise (Disjoint on A)) :
    ∀ z ∈ ⋃ i,({p i,q i} : Set ℂ),∃ a b c : ℂ,z ≠ a ∧ z ≠ b ∧ z ≠ c ∧
      segment ℝ z a ∩ segment ℝ z b = {z} ∧
      segment ℝ z a ∩ segment ℝ z c = {z} ∧
      segment ℝ z b ∩ segment ℝ z c = {z} ∧
      segment ℝ z a ⊆ frontier Ω ∧ segment ℝ z b ⊆ frontier Ω ∧
      segment ℝ z c ⊆ ⋃ i,A i ∧
      (∀ᶠ w in 𝓝 z,w ∈ frontier Ω ↔ w ∈ segment ℝ z a ∪ segment ℝ z b) ∧
      ∀ᶠ w in 𝓝 z,w ∈ ⋃ i,A i ↔ w ∈ segment ℝ z c := by
  classical
  let H := EremenkosConjecture.complexPlaneHomeomorph
  have hAc (i : ι) : IsClosed (A i) := by
    have hh : H.symm '' (H '' A i) = A i := by simp only [image_image,H.symm_apply_apply,image_id']
    rw [←hh]
    exact ((harc i).isArc.isCompact.image H.symm.continuous).isClosed
  intro z hz
  obtain ⟨i,hzi⟩ := mem_iUnion.mp hz
  have horient : ∃ w,IsArcBetween (H '' A i) (H z) (H w) ∧
      (A i \ {z,w} ⊆ Ω) ∧ z ∈ frontier Ω := by
    rcases mem_insert_iff.mp hzi with h | h
    · subst z
      exact ⟨q i,harc i,hinterior i,(hends i).1⟩
    · have he : z = q i := mem_singleton_iff.mp h
      subst z
      exact ⟨p i,(harc i).reverse,(by simpa only [pair_comm] using hinterior i),(hends i).2⟩
  obtain ⟨w,hAi,hint,hzfront⟩ := horient
  obtain ⟨m,B,hB,h0,h1⟩ := exists_preArc_of_isArcBetween hAi (hpoly i)
  obtain ⟨C,hCs,hzC⟩ := mem_iUnion₂.mp (hfront ▸ hzfront)
  obtain ⟨J,hJC⟩ := hPoly C hCs
  have hCF : C ⊆ frontier Ω := fun v hv => hfront.symm ▸ mem_iUnion₂.mpr ⟨C,hCs,hv⟩
  have hpJ : B.vertex 0 ∈ J.carrier := by rw [h0,hJC];exact mem_image_of_mem H hzC
  have hcontact : J.carrier ∩ B.carrier ⊆ {B.vertex 0,B.vertex (m+1)} := by
    intro y hy
    obtain ⟨v,hvC,hvy⟩ := hJC ▸ hy.1
    obtain ⟨t,htA,hty⟩ := hB ▸ hy.2
    have htv : t = v := H.injective (hty.trans hvy.symm)
    have hvA : v ∈ A i := htv ▸ htA
    have hvends : v ∈ ({z,w} : Set ℂ) := by
      by_contra hn
      exact (hCF hvC).2 (hΩ.interior_eq.symm ▸ hint ⟨hvA,hn⟩)
    have him : H '' ({z,w} : Set ℂ) = {B.vertex 0,B.vertex (m+1)} := by rw [image_pair,←h0,←h1]
    have hyMem : H v ∈ ({B.vertex 0,B.vertex (m+1)} : Set Schoenflies.Plane) := him ▸ mem_image_of_mem H hvends
    rwa [hvy] at hyMem
  have hpoint : H.symm (B.vertex 0) = z := by rw [h0,H.symm_apply_apply]
  have hCpre : H ⁻¹' J.carrier = C := by rw [hJC,preimage_image_eq _ H.injective]
  have hBpre : H ⁻¹' B.carrier = A i := by rw [hB,preimage_image_eq _ H.injective]
  obtain ⟨a,b,c,hza,hzb,hzc,hab,hac,hbc,hsa,hsb,hsc,hCg,hPg⟩ :=
    polygonal_connector_pair_endpoint_complex_three_segment_germs J B hpJ hcontact
  change H.symm (B.vertex 0) ≠ a at hza
  change H.symm (B.vertex 0) ≠ b at hzb
  change H.symm (B.vertex 0) ≠ c at hzc
  change segment ℝ (H.symm (B.vertex 0)) a ∩ segment ℝ (H.symm (B.vertex 0)) b = {H.symm (B.vertex 0)} at hab
  change segment ℝ (H.symm (B.vertex 0)) a ∩ segment ℝ (H.symm (B.vertex 0)) c = {H.symm (B.vertex 0)} at hac
  change segment ℝ (H.symm (B.vertex 0)) b ∩ segment ℝ (H.symm (B.vertex 0)) c = {H.symm (B.vertex 0)} at hbc
  change segment ℝ (H.symm (B.vertex 0)) a ⊆ H ⁻¹' J.carrier at hsa
  change segment ℝ (H.symm (B.vertex 0)) b ⊆ H ⁻¹' J.carrier at hsb
  change segment ℝ (H.symm (B.vertex 0)) c ⊆ H ⁻¹' B.carrier at hsc
  rw [hpoint] at hza hzb hzc hab hac hbc hsa hsb hsc
  rw [hCpre] at hsa hsb
  rw [hBpre] at hsc
  change ∀ᶠ v in 𝓝 (H.symm (B.vertex 0)),v ∈ H ⁻¹' J.carrier ↔ v ∈ segment ℝ (H.symm (B.vertex 0)) a ∪ segment ℝ (H.symm (B.vertex 0)) b at hCg
  change ∀ᶠ v in 𝓝 (H.symm (B.vertex 0)),v ∈ H ⁻¹' B.carrier ↔ v ∈ segment ℝ (H.symm (B.vertex 0)) c at hPg
  rw [hpoint,hCpre] at hCg
  rw [hpoint,hBpre] at hPg
  have hgF := finite_disjoint_closed_family_locally_eq_member s
    (fun C hC => (hJ C hC).isCompact.isClosed) hdis hCs hzC
  have hgWhole : ∀ᶠ v in 𝓝 z,v ∈ frontier Ω ↔ v ∈ segment ℝ z a ∪ segment ℝ z b := by
    filter_upwards [hgF,hCg] with v hv hc
    rw [hfront]
    exact hv.trans hc
  have hzAi : z ∈ A i := by
    obtain ⟨v,hv,hvz⟩ := hAi.left_mem
    exact H.injective hvz ▸ hv
  have hgK : ∀ᶠ v in 𝓝 z,v ∈ ⋃ j,A j ↔ v ∈ A i := by
    let O := ⋃ j ∈ Finset.univ.erase i,A j
    have hO : IsClosed O := isClosed_biUnion_finset (fun j _ => hAc j)
    have hzO : z ∉ O := by
      intro hzO
      obtain ⟨j,hj,hzj⟩ := mem_iUnion₂.mp hzO
      exact disjoint_left.mp (hpair (Finset.mem_erase.mp hj).1.symm) hzAi hzj
    filter_upwards [hO.isOpen_compl.mem_nhds hzO] with v hv
    constructor
    · intro hvK
      obtain ⟨j,hvj⟩ := mem_iUnion.mp hvK
      by_cases hji : j = i
      · exact hji ▸ hvj
      · exact False.elim (hv (mem_iUnion₂.mpr ⟨j,Finset.mem_erase.mpr ⟨hji,Finset.mem_univ j⟩,hvj⟩))
    · intro hvi
      exact mem_iUnion.mpr ⟨i,hvi⟩
  refine ⟨a,b,c,hza,hzb,hzc,hab,hac,hbc,hsa.trans hCF,hsb.trans hCF,
    (fun v hv => mem_iUnion.mpr ⟨i,hsc hv⟩),hgWhole,?_⟩
  filter_upwards [hgK,hPg] with v hv hp
  exact hv.trans hp
end MCWDClassification
