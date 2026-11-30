module
public import MCWDClassification.FinitePlaquedCurveComplement
public import MCWDClassification.AnalyticPlaquesWithinOpen
public import MCWDClassification.NamedEdgeCurvedJordanCycle
public import Schoenflies.Subarc

@[expose] public section
noncomputable section
open Set Function Schoenflies Filter Topology
open scoped Topology
namespace MCWDClassification

/-- Actual proper curved arcs with analytic interior germs leave FINITELY
many actual components in the SAME open connected source. The finite
relative connected cover and local two-sided plaques are derived from the
actual arcs/germs; no finite component set or dual graph is supplied. -/
theorem finite_source_components_of_analytic_proper_arcs
    (e : ℂ ≃ₜ Plane) {C K : Set ℂ} (hC : IsOpen C) (hCc : IsPreconnected C)
    (T : Finset (Set Plane)) (hcover : (⋃ B ∈ T,B) = e '' K)
    (hcuts : ∀ B ∈ T,∃ p q,p ≠ q ∧ IsArcBetween B p q ∧
      p ∈ e '' frontier C ∧ q ∈ e '' frontier C ∧ B \ {p,q} ⊆ e '' C)
    (hregular : ∀ p ∈ K,p ∈ C → FunctionTheory.HasRegularAnalyticArcAt K p) :
    (connectedComponentIn (C \ K) '' (C \ K)).Finite := by
  classical
  let : LocallyConnectedSpace C := hC.locallyConnectedSpace
  let : PreconnectedSpace C := isPreconnected_iff_preconnectedSpace.mp hCc
  let Brel (B : Set Plane) : Set C := (Subtype.val : C → ℂ) ⁻¹' (e.symm '' B)
  let s := T.image Brel
  have hback : (⋃ B ∈ T,e.symm '' B) = K := by
    calc
      (⋃ B ∈ T,e.symm '' B) = e.symm '' (⋃ B ∈ T,B) := by simp only [image_iUnion]
      _ = K := by rw [hcover];simp only [image_image,e.symm_apply_apply,image_id']
  have hUnion : (⋃ B ∈ s,B) = (Subtype.val : C → ℂ) ⁻¹' K := by
    ext x
    constructor
    · intro hx
      obtain ⟨F,hF,hxF⟩ := mem_iUnion₂.mp hx
      obtain ⟨B,hB,rfl⟩ := Finset.mem_image.mp hF
      rw [←hback]
      exact mem_iUnion₂.mpr ⟨B,hB,hxF⟩
    · intro hx
      change (x : ℂ) ∈ K at hx
      rw [←hback] at hx
      obtain ⟨B,hB,hxB⟩ := mem_iUnion₂.mp hx
      exact mem_iUnion₂.mpr ⟨Brel B,Finset.mem_image.mpr ⟨B,hB,rfl⟩,hxB⟩
  have hgeom : ∀ B ∈ s,IsClosed B ∧ IsConnected B := by
    intro F hF
    obtain ⟨B,hB,rfl⟩ := Finset.mem_image.mp hF
    obtain ⟨p,q,_,harc,hp,hq,hint⟩ := hcuts B hB
    have hpF : e.symm p ∈ frontier C := by
      obtain ⟨z,hz,hzp⟩ := hp
      simpa only [←hzp,e.symm_apply_apply] using hz
    have hqF : e.symm q ∈ frontier C := by
      obtain ⟨z,hz,hzq⟩ := hq
      simpa only [←hzq,e.symm_apply_apply] using hz
    have himage : (Subtype.val : C → ℂ) '' Brel B = e.symm '' (B \ {p,q}) := by
      ext x
      constructor
      · rintro ⟨y,hy,rfl⟩
        obtain ⟨v,hv,hvy⟩ := hy
        have hnot (w : Plane) (hw : e.symm w ∈ frontier C) : v ≠ w := by
          intro he
          subst v
          have hyF : (y : ℂ) ∈ frontier C := hvy ▸ hw
          exact hyF.2 (hC.interior_eq.symm ▸ y.property)
        have hvnot : v ∉ ({p,q} : Set Plane) := by
          simpa only [mem_insert_iff,mem_singleton_iff,not_or] using (And.intro (hnot p hpF) (hnot q hqF))
        exact ⟨v,⟨hv,hvnot⟩,hvy⟩
      · rintro ⟨v,hv,rfl⟩
        have hvC : e.symm v ∈ C := by
          obtain ⟨z,hz,hzv⟩ := hint hv
          simpa only [←hzv,e.symm_apply_apply] using hz
        exact ⟨⟨e.symm v,hvC⟩,⟨v,hv.1,rfl⟩,rfl⟩
    have himageConn : IsConnected ((Subtype.val : C → ℂ) '' Brel B) := by
      rw [himage]
      exact harc.isConnected_diff.image e.symm e.symm.continuous.continuousOn
    refine ⟨(harc.isArc.isCompact.image e.symm.continuous).isClosed.preimage continuous_subtype_val,?_,?_⟩
    · obtain ⟨x,y,hy,_⟩ := himageConn.nonempty
      exact ⟨y,hy⟩
    · exact IsInducing.subtypeVal.isPreconnected_image.mp himageConn.isPreconnected
  have hplaques : ∀ p ∈ (⋃ B ∈ s,B),Nonempty (TwoSidedCurvePlaque (⋃ B ∈ s,B) p) := by
    rw [hUnion]
    intro p hp
    obtain ⟨P,hPS⟩ := exists_twoSidedCurvePlaque_analytic_within_open
      (hregular p hp p.property) hC p.property
    exact ⟨P.on_open_subspace hC p.property hPS⟩
  have hfinite := finite_complement_components_of_connected_plaqued_cover s
    (fun B hB => (hgeom B hB).1) (fun B hB => (hgeom B hB).2) hplaques
  rw [hUnion] at hfinite
  have hImageFinite := hfinite.image (fun S : Set C => (Subtype.val : C → ℂ) '' S)
  apply hImageFinite.subset
  rintro S ⟨p,hp,rfl⟩
  let pC : C := ⟨p,hp.1⟩
  refine ⟨connectedComponentIn ((Subtype.val : C → ℂ) ⁻¹' K)ᶜ pC,
    ⟨pC,hp.2,rfl⟩,?_⟩
  have heq : ((Subtype.val : C → ℂ) ⁻¹' K)ᶜ = (Subtype.val : C → ℂ) ⁻¹' (C \ K) := by
    ext x
    simp only [mem_compl_iff,mem_preimage,Set.mem_sdiff,x.property,true_and]
  rw [heq]
  exact image_subtype_connectedComponentIn sdiff_subset hp

end MCWDClassification



