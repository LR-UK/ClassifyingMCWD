module
public import MCWDClassification.ActualInnerStripDiskCorners
public import MCWDClassification.ActualAxisStripsVertexSeparation
public import MCWDClassification.SelectedAxisStripInnerRegions
@[expose] public section
noncomputable section
open Set Function Metric
namespace MCWDClassification

/-- The actual exterior of either signed original bank has a derived
half-plane chart away from the rectangle end caps. -/
theorem actual_axis_strip_middle_halfplane_chart
    (e : OpenPartialHomeomorph ℂ ℂ) {d a b h t : ℝ} (hd : d ≠ 0) (hh : 0 < h)
    (ht : t ∈ Ioo a b)
    (htarget : ∀ k : ℝ,|k| ≤ h → ∀ s ∈ Icc a b,inverseAxisOffsetCoord d k s ∈ e.target)
    (sign : Bool) :
    let x := inverseAxisBank e d (if sign then h else -h) t
    ∃ q : OpenPartialHomeomorph ℂ ℂ,x ∈ q.source ∧ q x = 0 ∧
      ∀ z ∈ q.source,z ∈ (axisClosedStrip e d a b h)ᶜ ↔ (q z).im < 0 := by
  let k := if sign then h else -h
  let x := inverseAxisBank e d k t
  have hk : |k| ≤ h := by
    cases sign <;> simp only [k,Bool.false_eq_true,ite_false,ite_true,abs_neg,abs_of_pos hh] <;> exact le_rfl
  have hxe : e x = inverseAxisOffsetCoord d k t := e.right_inv (htarget k hk t (Ioo_subset_Icc_self ht))
  obtain ⟨N,hN,hxN,hNs,hside⟩ := actual_axis_strip_local_exterior_side e hd hh ht htarget sign
  let v := e.restr N
  let A := (Homeomorph.addRight (-(e x))).trans (Homeomorph.mulLeft₀ Complex.I Complex.I_ne_zero)
  let q₀ := v.trans A.toOpenPartialHomeomorph
  have hxq : x ∈ q₀.source := by
    refine ⟨?_,mem_univ _⟩
    change x ∈ (e.restr N).source
    rw [e.restr_source' N hN]
    exact ⟨hNs hxN,hxN⟩
  have hq0 : q₀ x = 0 := by
    change Complex.I * (e x + -(e x)) = 0
    simp only [add_neg_cancel,mul_zero]
  have hqim (z : ℂ) : (q₀ z).im = (e z).re-k := by
    change (Complex.I * (e z + -(e x))).im = _
    simp only [Complex.mul_im,Complex.I_re,Complex.I_im,zero_mul,one_mul,zero_add,
      Complex.add_re,Complex.neg_re,hxe,inverseAxisOffsetCoord_re,sub_eq_add_neg]
  cases sign
  · refine ⟨q₀,hxq,hq0,?_⟩
    intro z hz
    have hzN : z ∈ (e.restr N).source := hz.1
    rw [e.restr_source' N hN] at hzN
    rw [hqim]
    simpa only [Bool.false_eq_true,ite_false,k] using hside z hzN.2
  · let q := q₀.trans (Homeomorph.neg ℂ).toOpenPartialHomeomorph
    refine ⟨q,⟨hxq,mem_univ _⟩,?_,?_⟩
    · change -(q₀ x) = 0
      rw [hq0,neg_zero]
    · intro z hz
      have hzN : z ∈ (e.restr N).source := hz.1.1
      rw [e.restr_source' N hN] at hzN
      change z ∈ (axisClosedStrip e d a b h)ᶜ ↔ -(q₀ z).im < 0
      rw [neg_lt_zero,hqim]
      simpa only [ite_true,k] using hside z hzN.2

/-- The SAME selected inner region has derived half-plane charts at all
occupied original signed-bank points outside its selected vertex disks.
Other strips are excluded by finite compact separation, and strict interior
parameter placement follows because all original end caps lie in the disks. -/
theorem actual_selected_inner_middle_halfplane_charts
    {ι : Type*} [Fintype ι] (V : Finset ℂ)
    (e : ι → OpenPartialHomeomorph ℂ ℂ)
    (hei : ∀ i,AnalyticOnNhd ℂ (e i).symm (e i).target)
    (d a b : ι → ℝ) (hd : ∀ i,d i ≠ 0) (hab : ∀ i,a i < b i)
    (htarget : ∀ i,∀ t ∈ Icc (a i) (b i),inverseAxisOffsetCoord (d i) 0 t ∈ (e i).target)
    (hpair : ∀ i j : ι,i ≠ j →
      (inverseAxisBank (e i) (d i) 0 '' Icc (a i) (b i)) ∩
        (inverseAxisBank (e j) (d j) 0 '' Icc (a j) (b j)) ⊆ (V : Set ℂ))
    (hends : ∀ i,inverseAxisBank (e i) (d i) 0 (a i) ∈ V ∧ inverseAxisBank (e i) (d i) 0 (b i) ∈ V)
    {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ η : ℝ,0 < η ∧ ∀ h ∈ Ioc 0 η,∀ i : ι,∀ sign : Bool,∀ t ∈ Icc (a i) (b i),
      let x := inverseAxisBank (e i) (d i) (if sign then h else -h) t
      x ∉ (⋃ p ∈ V,closedBall p ρ) →
      ∀ W : Set ℂ,IsOpen W → x ∈ W →
      let A := W \ selectedAxisObstacle V e d a b ρ h
      ∃ q : OpenPartialHomeomorph ℂ ℂ,x ∈ q.source ∧ q x = 0 ∧
        (∀ z ∈ q.source,z ∈ A ↔ (q z).im < 0) ∧
        (∀ z ∈ q.source,z ∈ frontier A ↔ (q z).im = 0) ∧ x ∈ frontier A := by
  classical
  obtain ⟨ηs,hηs,hsep⟩ := finite_actual_axis_strips_disjoint_outside_vertex_disks V e hei d a b hd htarget hpair hρ
  have hc (i : ι) := inverse_axis_parallel_banks_uniform_spherical_control (e i) (hei i) (hd i) (htarget i) hρ
  choose ηi hηi hcoord hcontrol _ using hc
  obtain ⟨ηc,hηc,hηcle⟩ := finite_positive_family_common_lower_bound ηi hηi
  refine ⟨min ηs ηc,lt_min hηs hηc,?_⟩
  intro h hh i sign t htt
  dsimp only
  intro hxD W hW hxW
  let k := if sign then h else -h
  let x := inverseAxisBank (e i) (d i) k t
  let D := ⋃ p ∈ V,closedBall p ρ
  let Kstrip := fun j : ι => axisClosedStrip (e j) (d j) (a j) (b j) h
  let K := D ∪ ⋃ j : {j : ι // j ≠ i},Kstrip j.val
  have hk : |k| ≤ h := by
    cases sign <;> simp only [k,Bool.false_eq_true,ite_false,ite_true,abs_neg,abs_of_pos hh.1] <;> exact le_rfl
  have hbounds (j : ι) (l : ℝ) (hl : |l| ≤ h) : |l| ≤ ηi j :=
    hl.trans ((hh.2.trans (min_le_right _ _)).trans (hηcle j))
  have hseph := hsep (fun _ => h) (fun _ => ⟨hh.1.le,hh.2.trans (min_le_left _ _)⟩)
  have hcap : inverseAxisBank (e i) (d i) k (a i) ∈ D ∧ inverseAxisBank (e i) (d i) k (b i) ∈ D := by
    constructor
    · exact mem_iUnion₂.mpr ⟨_,(hends i).1,(((hcontrol i k (hbounds i k hk)).2.2 (a i) (left_mem_Icc.mpr (hab i).le)).2.2.1).le⟩
    · exact mem_iUnion₂.mpr ⟨_,(hends i).2,(((hcontrol i k (hbounds i k hk)).2.2 (b i) (right_mem_Icc.mpr (hab i).le)).2.2.1).le⟩
  have hti : t ∈ Ioo (a i) (b i) := by
    refine ⟨lt_of_le_of_ne htt.1 ?_,lt_of_le_of_ne htt.2 ?_⟩
    · intro heq
      exact hxD (heq ▸ hcap.1)
    · intro heq
      exact hxD (heq.symm ▸ hcap.2)
  have hK : IsClosed K := (isClosed_biUnion_finset (fun _ _ => isClosed_closedBall)).union
    (isClosed_iUnion_of_finite (fun j => (hseph.1 j.val).isClosed))
  have hxi : x ∈ Kstrip i := ⟨(k,t),⟨abs_le.mp hk,htt⟩,rfl⟩
  have hxK : x ∉ K := by
    rintro (hxD' | hxS)
    · exact hxD hxD'
    · obtain ⟨j,hxj⟩ := mem_iUnion.mp hxS
      exact disjoint_left.mp (hseph.2 j.property.symm) ⟨hxi,hxD⟩ ⟨hxj,hxD⟩
  obtain ⟨q,hxq,hq0,hqU⟩ := actual_axis_strip_middle_halfplane_chart (e i) (hd i) hh.1 hti
    (fun l hl => hcoord i l (hbounds i l hl)) sign
  have hset : (W ∩ (Kstrip i)ᶜ) \ K = W \ selectedAxisObstacle V e d a b ρ h := by
    have heq : Kstrip i ∪ K = selectedAxisObstacle V e d a b ρ h := by
      ext z
      constructor
      · rintro (hzi | (hzD | hzS))
        · exact Or.inr (mem_iUnion.mpr ⟨i,hzi⟩)
        · exact Or.inl hzD
        · obtain ⟨j,hzj⟩ := mem_iUnion.mp hzS
          exact Or.inr (mem_iUnion.mpr ⟨j.val,hzj⟩)
      · rintro (hzD | hzS)
        · exact Or.inr (Or.inl hzD)
        · obtain ⟨j,hzj⟩ := mem_iUnion.mp hzS
          by_cases hji : j = i
          · exact Or.inl (hji ▸ hzj)
          · exact Or.inr (Or.inr (mem_iUnion.mpr ⟨⟨j,hji⟩,hzj⟩))
    rw [← heq]
    ext z
    simp only [mem_sdiff,mem_inter_iff,mem_compl_iff,mem_union,not_or]
    tauto
  have hdata := local_halfplane_chart_after_closed_obstacle_exclusion hW hxW hK hxK q hxq hq0 hqU
  rwa [hset] at hdata
end MCWDClassification
