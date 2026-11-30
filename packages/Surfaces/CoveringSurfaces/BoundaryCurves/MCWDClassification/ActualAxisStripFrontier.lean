module
public import MCWDClassification.ActualAxisClosedStrips
public import MCWDClassification.CompactChartFrontierImage
@[expose] public section
noncomputable section
open Set Function
namespace MCWDClassification
/-- Actual signed edge coordinates, including either orientation d. -/
def axisCoordinateHomeomorph (d : ℝ) (hd : d ≠ 0) : (ℝ × ℝ) ≃ₜ ℂ where
  toFun q := inverseAxisOffsetCoord d q.1 q.2
  invFun z := (z.re,z.im/d)
  left_inv q := by
    apply Prod.ext
    · simp only [inverseAxisOffsetCoord_re]
    · simp only [inverseAxisOffsetCoord_im,mul_div_cancel_left₀ q.2 hd]
  right_inv z := by
    apply Complex.ext
    · simp only [inverseAxisOffsetCoord_re]
    · simp only [inverseAxisOffsetCoord_im]
      field_simp
  continuous_toFun := by unfold inverseAxisOffsetCoord; fun_prop
  continuous_invFun := by fun_prop

/-- The EXACT boundary of the actual closed strip consists of its two
ORIGINAL signed banks and its two ORIGINAL end caps. No boundary-geometry
certificate is supplied. End caps will be hidden in selected vertex disks. -/
theorem axis_closed_strip_frontier_eq_four_sides
    (e : OpenPartialHomeomorph ℂ ℂ) {d a b h : ℝ} (hd : d ≠ 0)
    (hab : a ≤ b) (hh : 0 ≤ h)
    (htarget : ∀ k : ℝ,|k| ≤ h → ∀ t ∈ Icc a b,inverseAxisOffsetCoord d k t ∈ e.target) :
    frontier (axisClosedStrip e d a b h) =
      ((inverseAxisBank e d (-h) '' Icc a b) ∪ (inverseAxisBank e d h '' Icc a b)) ∪
      (((fun k => inverseAxisBank e d k a) '' Icc (-h) h) ∪
        ((fun k => inverseAxisBank e d k b) '' Icc (-h) h)) := by
  let E := (axisCoordinateHomeomorph d hd).toOpenPartialHomeomorph.trans e.symm
  have hKs : Icc (-h) h ×ˢ Icc a b ⊆ E.source := by
    intro q hq
    exact ⟨mem_univ _,htarget q.1 (abs_le.mpr hq.1) q.2 hq.2⟩
  have heq : axisClosedStrip e d a b h = E '' (Icc (-h) h ×ˢ Icc a b) := rfl
  rw [heq,compact_chart_frontier_image E (isCompact_Icc.prod isCompact_Icc) hKs,
    frontier_prod_eq,closure_Icc,closure_Icc,frontier_Icc hab,frontier_Icc (by linarith : -h ≤ h)]
  ext z
  constructor
  · rintro ⟨⟨k,t⟩,hkt,rfl⟩
    rcases hkt with hkt | hkt
    · rcases (mem_insert_iff.mp hkt.2) with ht | ht
      · change t = a at ht
        subst t
        exact Or.inr (Or.inl ⟨k,hkt.1,rfl⟩)
      · have ht' : t = b := mem_singleton_iff.mp ht
        subst t
        exact Or.inr (Or.inr ⟨k,hkt.1,rfl⟩)
    · rcases (mem_insert_iff.mp hkt.1) with hk | hk
      · change k = -h at hk
        subst k
        exact Or.inl (Or.inl ⟨t,hkt.2,rfl⟩)
      · have hk' : k = h := mem_singleton_iff.mp hk
        subst k
        exact Or.inl (Or.inr ⟨t,hkt.2,rfl⟩)
  · rintro ((⟨t,ht,rfl⟩ | ⟨t,ht,rfl⟩) | (⟨k,hk,rfl⟩ | ⟨k,hk,rfl⟩))
    · exact ⟨(-h,t),Or.inr ⟨Set.mem_insert _ _,ht⟩,rfl⟩
    · exact ⟨(h,t),Or.inr ⟨mem_insert_of_mem _ (mem_singleton _),ht⟩,rfl⟩
    · exact ⟨(k,a),Or.inl ⟨hk,Set.mem_insert _ _⟩,rfl⟩
    · exact ⟨(k,b),Or.inl ⟨hk,mem_insert_of_mem _ (mem_singleton _)⟩,rfl⟩
end MCWDClassification
