module
public import MCWDClassification.ActualAxisStripFrontier
@[expose] public section
noncomputable section
open Set Function Metric
namespace MCWDClassification

/-- Exact membership in the ACTUAL closed rectangle strip in its own
original chart; no side-of-boundary conclusion is assumed. -/
theorem axis_closed_strip_source_membership
    (e : OpenPartialHomeomorph ℂ ℂ) {d a b h : ℝ} (hd : d ≠ 0)
    (htarget : ∀ k : ℝ,|k| ≤ h → ∀ t ∈ Icc a b,inverseAxisOffsetCoord d k t ∈ e.target)
    {z : ℂ} (hz : z ∈ e.source) :
    z ∈ axisClosedStrip e d a b h ↔ |(e z).re| ≤ h ∧ (e z).im/d ∈ Icc a b := by
  constructor
  · rintro ⟨⟨k,t⟩,hkt,rfl⟩
    have hcoord := e.right_inv (htarget k (abs_le.mpr hkt.1) t hkt.2)
    change e (inverseAxisBank e d k t) = inverseAxisOffsetCoord d k t at hcoord
    rw [hcoord,inverseAxisOffsetCoord_re,inverseAxisOffsetCoord_im,mul_div_cancel_left₀ t hd]
    exact ⟨abs_le.mpr hkt.1,hkt.2⟩
  · rintro ⟨hk,ht⟩
    refine ⟨((e z).re,(e z).im/d),⟨abs_le.mp hk,ht⟩,?_⟩
    change e.symm (inverseAxisOffsetCoord d (e z).re ((e z).im/d)) = z
    have hcoord : inverseAxisOffsetCoord d (e z).re ((e z).im/d) = e z := by
      apply Complex.ext
      · simp only [inverseAxisOffsetCoord_re]
      · simp only [inverseAxisOffsetCoord_im]
        field_simp
    rw [hcoord,e.left_inv hz]

/-- At either ORIGINAL signed bank, the actual strip complement occupies
exactly its exterior coordinate side in a derived open neighbourhood.
Strict longitudinal placement excludes the two strip end caps. -/
theorem actual_axis_strip_local_exterior_side
    (e : OpenPartialHomeomorph ℂ ℂ) {d a b h t : ℝ} (hd : d ≠ 0) (hh : 0 < h)
    (ht : t ∈ Ioo a b)
    (htarget : ∀ k : ℝ,|k| ≤ h → ∀ s ∈ Icc a b,inverseAxisOffsetCoord d k s ∈ e.target)
    (sign : Bool) :
    let k := if sign then h else -h
    ∃ N : Set ℂ,IsOpen N ∧ inverseAxisBank e d k t ∈ N ∧ N ⊆ e.source ∧
      ∀ z ∈ N,z ∈ (axisClosedStrip e d a b h)ᶜ ↔
        (if sign then 0 < (e z).re-k else (e z).re-k < 0) := by
  let k := if sign then h else -h
  have hk : |k| ≤ h := by cases sign <;> simp only [k,Bool.false_eq_true,ite_false,ite_true,abs_neg,abs_of_pos hh] <;> exact le_rfl
  have hpoint := e.map_target (htarget k hk t (Ioo_subset_Icc_self ht))
  have hepoint : e (inverseAxisBank e d k t) = inverseAxisOffsetCoord d k t := e.right_inv (htarget k hk t (Ioo_subset_Icc_self ht))
  let O : Set ℂ := {w | w.im/d ∈ Ioo a b ∧ (if sign then -h < w.re else w.re < h)}
  have hO : IsOpen O := by
    cases sign <;> change IsOpen {w : ℂ | w.im/d ∈ Ioo a b ∧ _}
    · exact (isOpen_Ioo.preimage (Complex.continuous_im.div_const d)).inter (isOpen_lt Complex.continuous_re continuous_const)
    · exact (isOpen_Ioo.preimage (Complex.continuous_im.div_const d)).inter (isOpen_lt continuous_const Complex.continuous_re)
  let N := e.source ∩ e ⁻¹' O
  have hN : IsOpen N := e.continuousOn.isOpen_inter_preimage e.open_source hO
  have hpN : inverseAxisBank e d k t ∈ N := by
    refine ⟨hpoint,?_⟩
    change e (inverseAxisBank e d k t) ∈ O
    rw [hepoint]
    change (inverseAxisOffsetCoord d k t).im/d ∈ Ioo a b ∧ _
    rw [inverseAxisOffsetCoord_im,mul_div_cancel_left₀ t hd]
    refine ⟨ht,?_⟩
    cases sign <;> simp only [k,Bool.false_eq_true,ite_false,ite_true,inverseAxisOffsetCoord_re] <;> linarith
  refine ⟨N,hN,hpN,inter_subset_left,?_⟩
  intro z hz
  have hzi : (e z).im/d ∈ Icc a b := Ioo_subset_Icc_self hz.2.1
  rw [mem_compl_iff,axis_closed_strip_source_membership e hd htarget hz.1,and_iff_left hzi]
  have hop := hz.2.2
  cases sign <;> simp only [Bool.false_eq_true,ite_false,ite_true] at hop ⊢
  · constructor
    · intro hn
      by_contra hnot
      apply hn
      exact abs_le.mpr ⟨by linarith,hop.le⟩
    · intro hn habs
      have hb := abs_le.mp habs
      linarith [hb.1]
  · constructor
    · intro hn
      by_contra hnot
      apply hn
      exact abs_le.mpr ⟨hop.le,by linarith⟩
    · intro hn habs
      have hb := abs_le.mp habs
      linarith [hb.2]
end MCWDClassification

