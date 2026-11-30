module
public import MCWDClassification.CompactRealChartClosedArcCover
public import Mathlib.Analysis.Complex.Basic
@[expose] public section
noncomputable section
open Set Function Filter
open scoped Topology
namespace MCWDClassification

/-- A real chart on the ACTUAL plane carrier constructs two embedded
compact half-arcs through its point with exact ambient union germ. No
analyticity or pre-existing half-arc family is assumed at a corner. -/
theorem real_chart_two_half_arc_germs
    (K : Set ℂ) (p : K) (e : OpenPartialHomeomorph K ℝ) (hp : p ∈ e.source) :
    ∃ γ : Bool → ℝ → ℂ,
      (∀ b,ContinuousOn (γ b) (Icc 0 1) ∧ InjOn (γ b) (Icc 0 1) ∧
        γ b 0 = p.val ∧ γ b '' Icc 0 1 ⊆ K) ∧
      (∀ᶠ z in 𝓝 p.val,z ∈ K ↔ z ∈ ⋃ b,γ b '' Icc 0 1) := by
  classical
  obtain ⟨a,b,ha,hb,hI⟩ := exists_closed_interval_inside_real_chart e p hp
  let u := e p
  let c := min (u-a) (b-u)
  have hc : 0 < c := lt_min (sub_pos.mpr ha) (sub_pos.mpr hb)
  have hca : c ≤ u-a := min_le_left _ _
  have hcb : c ≤ b-u := min_le_right _ _
  let σ : Bool → ℝ := fun b => if b then -c else c
  let β : Bool → ℝ → K := fun b t => e.symm (u+σ b*t)
  let γ : Bool → ℝ → ℂ := fun b t => (β b t).val
  have htarget (d : Bool) (t : ℝ) (ht : t ∈ Icc 0 1) : u+σ d*t ∈ e.target := by
    apply hI
    have hmul : 0 ≤ c*t ∧ c*t ≤ c := ⟨mul_nonneg hc.le ht.1,by nlinarith [ht.2]⟩
    cases d <;> simp only [σ,Bool.false_eq_true,ite_false,ite_true,neg_mul] <;>
      constructor <;> linarith [hmul.1,hmul.2]
  have hβc (d : Bool) : ContinuousOn (β d) (Icc 0 1) := by
    have hl : Continuous (fun t : ℝ => u+σ d*t) := by fun_prop
    exact e.symm.continuousOn.comp hl.continuousOn (htarget d)
  have hβi (d : Bool) : InjOn (β d) (Icc 0 1) := by
    intro s hs t ht hst
    have heq := congrArg e hst
    change e (e.symm (u+σ d*s)) = e (e.symm (u+σ d*t)) at heq
    rw [e.right_inv (htarget d s hs),e.right_inv (htarget d t ht)] at heq
    have hσ : σ d ≠ 0 := by
      cases d
      · simpa only [σ,Bool.false_eq_true,ite_false] using hc.ne'
      · simpa only [σ,ite_true] using neg_ne_zero.mpr hc.ne' 
    exact mul_left_cancel₀ hσ (add_left_cancel heq)
  have hγ (d : Bool) : ContinuousOn (γ d) (Icc 0 1) ∧ InjOn (γ d) (Icc 0 1) ∧
      γ d 0 = p.val ∧ γ d '' Icc 0 1 ⊆ K := by
    refine ⟨continuous_subtype_val.comp_continuousOn (hβc d),?_,?_,?_⟩
    · intro s hs t ht hst
      exact hβi d hs ht (Subtype.ext hst)
    · simpa only [γ,β,mul_zero,add_zero,u] using congrArg Subtype.val (e.left_inv hp)
    · rintro z ⟨t,ht,rfl⟩
      exact (β d t).property
  let N : Set K := e.symm '' Ioo (u-c) (u+c)
  have hNtarget : Ioo (u-c) (u+c) ⊆ e.target := by
    intro v hv
    apply hI
    constructor <;> linarith [hv.1,hv.2]
  have hN : IsOpen N := e.symm.isOpen_image_of_subset_source isOpen_Ioo hNtarget
  have hpN : p ∈ N := ⟨u,⟨by linarith,by linarith⟩,e.left_inv hp⟩
  have hNcover (x : K) (hx : x ∈ N) : x.val ∈ ⋃ d,γ d '' Icc 0 1 := by
    obtain ⟨v,hv,hvx⟩ := hx
    by_cases huv : u ≤ v
    · have ht : (v-u)/c ∈ Icc (0 : ℝ) 1 := by
        constructor
        · exact div_nonneg (sub_nonneg.mpr huv) hc.le
        · exact (div_le_one hc).mpr (by linarith [hv.2])
      refine mem_iUnion.mpr ⟨false,(v-u)/c,ht,?_⟩
      have heq : u+c*((v-u)/c) = v := by field_simp;ring
      change (e.symm (u+c*((v-u)/c)) : ℂ) = x.val
      rw [heq]
      exact congrArg Subtype.val hvx
    · have hvu : v ≤ u := le_of_not_ge huv
      have ht : (u-v)/c ∈ Icc (0 : ℝ) 1 := by
        constructor
        · exact div_nonneg (sub_nonneg.mpr hvu) hc.le
        · exact (div_le_one hc).mpr (by linarith [hv.1])
      refine mem_iUnion.mpr ⟨true,(u-v)/c,ht,?_⟩
      have heq : u+(-c)*((u-v)/c) = v := by field_simp;ring
      change (e.symm (u+(-c)*((u-v)/c)) : ℂ) = x.val
      rw [heq]
      exact congrArg Subtype.val hvx
  obtain ⟨O,hO,hON⟩ := isOpen_induced_iff.mp hN
  have hpO : p.val ∈ O := by
    change p ∈ (Subtype.val : K → ℂ) ⁻¹' O
    rw [hON]
    exact hpN
  refine ⟨γ,hγ,?_⟩
  filter_upwards [hO.mem_nhds hpO] with z hzO
  constructor
  · intro hzK
    have hzN : (⟨z,hzK⟩ : K) ∈ N := by rw [←hON];exact hzO
    exact hNcover ⟨z,hzK⟩ hzN
  · intro hzγ
    obtain ⟨d,hd⟩ := mem_iUnion.mp hzγ
    exact (hγ d).2.2.2 hd
end MCWDClassification
