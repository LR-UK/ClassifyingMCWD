module
public import MCWDClassification.AnalyticProperArcPlaquedCover
public import MCWDClassification.AxisPlaquesWithinOpen

@[expose] public section
noncomputable section
open Set Function Schoenflies Filter Topology
open scoped Topology
namespace MCWDClassification

/-- Retain the ACTUAL relative connected closed carrier cover and genuine
plaques derived inside the original source from actual ambient axis charts, including polygonal corners.
These are proof data for actual dual adjacency, not a finite-face or graph
conclusion supplied as a hypothesis. Physical arc labels are unchanged. -/
theorem axis_proper_arc_relative_plaqued_cover
    (e : ℂ ≃ₜ Plane) {C K : Set ℂ} (hC : IsOpen C)
    (T : Finset (Set Plane)) (hcover : (⋃ B ∈ T,B) = e '' K)
    (hcuts : ∀ B ∈ T,∃ p q,p ≠ q ∧ IsArcBetween B p q ∧
      p ∈ e '' frontier C ∧ q ∈ e '' frontier C ∧ B \ {p,q} ⊆ e '' C)
    (haxis : ∀ p ∈ K,p ∈ C → ∃ q : OpenPartialHomeomorph ℂ ℂ,
      p ∈ q.source ∧ q p = 0 ∧ ∀ w ∈ q.source,w ∈ K ↔ (q w).re = 0) :
    (⋃ B ∈ T,(Subtype.val : C → ℂ) ⁻¹' (e.symm '' B)) = (Subtype.val : C → ℂ) ⁻¹' K ∧
    (∀ B ∈ T,IsClosed ((Subtype.val : C → ℂ) ⁻¹' (e.symm '' B)) ∧
      IsConnected ((Subtype.val : C → ℂ) ⁻¹' (e.symm '' B))) ∧
    ∀ p ∈ (⋃ B ∈ T,(Subtype.val : C → ℂ) ⁻¹' (e.symm '' B)),
      Nonempty (TwoSidedCurvePlaque (⋃ B ∈ T,(Subtype.val : C → ℂ) ⁻¹' (e.symm '' B)) p) := by
  classical
  let : LocallyConnectedSpace C := hC.locallyConnectedSpace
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
    obtain ⟨q,hpq,hq0,hqa⟩ := haxis p hp p.property
    obtain ⟨P,hPS⟩ := exists_twoSidedCurvePlaque_axis_within_open
      q hpq hq0 hqa hC p.property
    exact ⟨P.on_open_subspace hC p.property hPS⟩
  have hIndex : (⋃ B ∈ T,Brel B) = ⋃ B ∈ s,B := by
    ext x
    simp only [s,Finset.mem_image,mem_iUnion,exists_prop]
    aesop
  refine ⟨hIndex.trans hUnion,?_,?_⟩
  · intro B hB
    exact hgeom _ (Finset.mem_image.mpr ⟨B,hB,rfl⟩)
  · rw [hIndex]
    exact hplaques

end MCWDClassification
