module
public import MCWDClassification.PolygonalJordanNeighborhoodExistence
public import MCWDClassification.RegularJordanHoleFilling
public import MCWDClassification.JordanHoleSphereWitnesses

@[expose] public section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Schoenflies
open LeanEval.Topology.ClassificationOfSurfaces.Moise
namespace MCWDClassification

/-- Construct the actual regular Jordan neighbourhood used by the global
Bolsch argument. It contains the compact connected seed, has compact
closure inside G and finite disjoint Jordan frontier avoiding N; EVERY
complementary sphere component has an actual outside-G witness.
The finite boundary curves retain their actual polygonal carriers. All
existence, boundary and witness assertions are proved outputs. -/
theorem exists_regular_polygonal_jordan_neighbourhood_avoiding_countable
    {K G N : Set ℂ} (hK : IsCompact K) (hKc : IsConnected K)
    (hG : IsOpen G) (hKG : K ⊆ G) (hN : N.Countable) :
    ∃ U : Set ℂ, ∃ s : Finset (Set ℂ), IsOpen U ∧ IsConnected U ∧
      IsCompact (closure U) ∧ K ⊆ U ∧ closure U ⊆ G ∧
      (∀ C ∈ s, TauCeti.IsJordanCurve C) ∧
      (∀ C ∈ s, ∀ D ∈ s, C ≠ D → Disjoint C D) ∧
      frontier U = ⋃ C ∈ s, C ∧ Disjoint (frontier U) N ∧
      (∀ x ∈ sphereComplement U, ∃ y ∈ sphereComplement G,
        y ∈ connectedComponentIn (sphereComplement U) x) ∧
      (∀ C ∈ s, IsPolygonal (EremenkosConjecture.complexPlaneHomeomorph '' C) ∧
        ∃ J : PolygonalCircle, J.carrier = EremenkosConjecture.complexPlaneHomeomorph '' C) := by
  classical
  obtain ⟨A, s, hAo, hAc, hAk, hKA, hAG, hJs, hds, hFs, havoidA, hpolys⟩ :=
    exists_connected_polygonal_jordan_neighbourhood_avoiding_countable hK hKc hG hKG hN
  let e := EremenkosConjecture.complexPlaneHomeomorph
  obtain ⟨p, hp, hJp, hdp, hFp⟩ := exists_finite_jordan_frontier_homeomorph e A s hJs hds hFs
  have hpolyp : ∀ C ∈ p, IsPolygonal C ∧ ∃ J : PolygonalCircle, J.carrier = C := by
    intro C hCp
    rw [hp] at hCp
    obtain ⟨D, hDs, rfl⟩ := Finset.mem_image.mp hCp
    exact hpolys D hDs
  have hApo : IsOpen (e '' A) := e.isOpenMap A hAo
  have hApc : IsConnected (e '' A) := hAc.image e e.continuous.continuousOn
  have hApk : IsCompact (closure (e '' A)) := by
    rw [← e.image_closure]
    exact hAk.image e.continuous
  have hApG : closure (e '' A) ⊆ e '' G := by
    rw [← e.image_closure]
    exact image_mono hAG
  obtain ⟨D, hDp, q, hqp, _, _, _, hRo, hRc, hRk, hAR, hRG, _, hFR, hw⟩ :=
    exists_jordan_neighbourhood_with_outside_hole_witnesses hApo hApc hApk hApG p hJp hdp hFp
  let R := inside D \ ⋃ C ∈ q, C ∪ inside C
  let t := insert D q
  have htp : t ⊆ p := by
    intro C hCt
    rcases Finset.mem_insert.mp hCt with rfl | hCq
    · exact hDp
    · exact hqp hCq
  have hJt : ∀ C ∈ t, TauCeti.IsJordanCurve C := fun C h => hJp C (htp h)
  have hdt : ∀ C ∈ t, ∀ E ∈ t, C ≠ E → Disjoint C E :=
    fun C hC E hE hne => hdp C (htp hC) E (htp hE) hne
  have hFt : frontier R = ⋃ C ∈ t, C := by
    simpa only [t, Finset.set_biUnion_insert] using hFR
  have hFRsub : frontier R ⊆ frontier (e '' A) := by
    intro x hx
    rw [hFt] at hx
    rw [hFp]
    obtain ⟨C, hCt, hxC⟩ := mem_iUnion₂.mp hx
    exact mem_iUnion₂.mpr ⟨C, htp hCt, hxC⟩
  let V := e.symm '' R
  obtain ⟨v, hv, hJv, hdv, hFv⟩ := exists_finite_jordan_frontier_homeomorph e.symm R t hJt hdt hFt
  have hpolyv : ∀ C ∈ v, IsPolygonal (e '' C) ∧
      ∃ J : PolygonalCircle, J.carrier = e '' C := by
    intro C hCv
    rw [hv] at hCv
    obtain ⟨D, hDt, rfl⟩ := Finset.mem_image.mp hCv
    have heq : e '' (e.symm '' D) = D := by
      simp only [image_image, e.apply_symm_apply, image_id']
    rw [heq]
    exact hpolyp D (htp hDt)
  have hVk : IsCompact (closure V) := by
    change IsCompact (closure (e.symm '' R))
    rw [← e.symm.image_closure]
    exact hRk.image e.symm.continuous
  have hKV : K ⊆ V := by
    intro x hx
    exact ⟨e x, hAR (mem_image_of_mem e (hKA hx)), e.symm_apply_apply x⟩
  have hVG : closure V ⊆ G := by
    change closure (e.symm '' R) ⊆ G
    rw [← e.symm.image_closure]
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨z, hz, rfl⟩ := hRG hy
    simpa only [e.symm_apply_apply] using hz
  have hFVA : frontier V ⊆ frontier A := by
    change frontier (e.symm '' R) ⊆ frontier A
    rw [← e.symm.image_frontier]
    rintro _ ⟨y, hy, rfl⟩
    have hyA := hFRsub hy
    rw [← e.image_frontier] at hyA
    obtain ⟨z, hz, rfl⟩ := hyA
    simpa only [e.symm_apply_apply] using hz
  have hback : e.symm '' (e '' G) = G := by
    ext x
    constructor
    · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
      simpa only [e.symm_apply_apply] using hz
    · intro hx
      exact ⟨e x, mem_image_of_mem e hx, e.symm_apply_apply x⟩
  have hregular := sphereComplement_regular_of_jordan_hole_witnesses e.symm (hJp D hDp) q
    (fun C hC => hJp C (hqp hC)) hw
  change ∀ x ∈ sphereComplement V, ∃ y ∈ sphereComplement (e.symm '' (e '' G)),
    y ∈ connectedComponentIn (sphereComplement V) x at hregular
  rw [hback] at hregular
  exact ⟨V, v, e.symm.isOpenMap R hRo, hRc.image e.symm e.symm.continuous.continuousOn,
    hVk, hKV, hVG, hJv, hdv, hFv, havoidA.mono_left hFVA, hregular, hpolyv⟩

end MCWDClassification
