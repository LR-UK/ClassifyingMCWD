module
public import MCWDClassification.TopologicalFiniteStarLocalOpenArcs
public import MCWDClassification.AnalyticInverseAxisRadial
@[expose] public section
noncomputable section
open Set Function Filter Metric
open scoped Topology
namespace MCWDClassification

/-- A shorter ORIGINAL topological half-arc has an exact regular analytic
inverse-axis reparameterization. Both closed/open physical images and the
original endpoints are retained; analyticity is asserted only for the new
ambient parameter, on a neighbourhood of every unit-interval point. -/
theorem analytic_half_arc_exact_axis_reparameterization
    (γ : ℝ → ℂ) (p : ℂ)
    (hc : ContinuousOn γ (Icc 0 1)) (hi : InjOn γ (Icc 0 1)) (hzero : γ 0 = p)
    (e : OpenPartialHomeomorph ℂ ℂ) (hp : p ∈ e.source) (he0 : e p = 0)
    (hei : AnalyticOnNhd ℂ e.symm e.target)
    (haxis : ∀ᶠ z in 𝓝 p,z ∈ γ '' Icc 0 1 → (e z).re = 0)
    (N : Set ℂ) (hN : IsOpen N) (hpN : p ∈ N) :
    ∃ (a d : ℝ),0 < a ∧ a < 1 ∧ d ≠ 0 ∧ (∀ t ∈ Icc (0 : ℝ) 1,(((d*t : ℝ) : ℂ)*Complex.I) ∈ e.target) ∧ γ '' Icc 0 a ⊆ N ∧
      let β := fun t : ℝ => e.symm (((d*t : ℝ) : ℂ)*Complex.I)
      AnalyticOnNhd ℝ β (Icc 0 1) ∧ (∀ t ∈ Icc 0 1,deriv β t ≠ 0) ∧
      InjOn β (Icc 0 1) ∧ β 0 = p ∧ β 1 = γ a ∧
      β '' Icc 0 1 = γ '' Icc 0 a ∧ β '' Ioo 0 1 = γ '' Ioo 0 a := by
  obtain ⟨O,hO,hOo,hpO⟩ := _root_.mem_nhds_iff.mp haxis
  let V := (e.source ∩ O) ∩ N
  have hV : IsOpen V := (e.open_source.inter hOo).inter hN
  obtain ⟨a,M,ha,hM,hpM,hMV,hcover⟩ := finite_embedded_star_initial_windows
    (γ '' Icc 0 1) (fun _ : Unit => γ) p (fun _ => hc) (fun _ => hi) (fun _ => hzero)
    V hV ⟨⟨hp,hpO⟩,hpN⟩ (fun z hz => mem_iUnion.mpr ⟨(),hz.1⟩)
  let b := a ()
  have hb : 0 < b := (ha ()).1
  have hb1 : b < 1 := (ha ()).2.1
  have hsmall : γ '' Icc 0 b ⊆ V := (ha ()).2.2
  have hI : Icc (0 : ℝ) b ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc le_rfl hb1.le
  have hsrc (t : ℝ) (ht : t ∈ Icc 0 b) : γ t ∈ e.source := (hsmall ⟨t,ht,rfl⟩).1.1
  have hre (t : ℝ) (ht : t ∈ Icc 0 b) : (e (γ t)).re = 0 :=
    hO (hsmall ⟨t,ht,rfl⟩).1.2 ⟨t,hI ht,rfl⟩
  let u : ℝ → ℝ := fun t => (e (γ t)).im
  have huc : ContinuousOn u (Icc 0 b) := Complex.continuous_im.comp_continuousOn
    (e.continuousOn.comp (hc.mono hI) hsrc)
  have hui : InjOn u (Icc 0 b) := by
    intro t ht s hs hts
    apply hi (hI ht) (hI hs)
    apply e.injOn (hsrc t ht) (hsrc s hs)
    exact Complex.ext (by rw [hre t ht,hre s hs]) hts
  have hu0 : u 0 = 0 := by simp only [u,hzero,he0,Complex.zero_im]
  let d := u b
  have hd : d ≠ 0 := by
    intro hd0
    have hb0 := hui (right_mem_Icc.mpr hb.le) (left_mem_Icc.mpr hb.le) (hd0.trans hu0.symm)
    exact hb.ne' hb0
  let h : ℝ → ℝ := fun t => u t/d
  have hhc : ContinuousOn h (Icc 0 b) := huc.div_const d
  have hhi : InjOn h (Icc 0 b) := fun t ht s hs hh => hui ht hs ((div_left_inj' hd).mp hh)
  have hh0 : h 0 = 0 := by simp only [h,hu0,zero_div]
  have hhb : h b = 1 := div_self hd
  have hhm : StrictMonoOn h (Icc 0 b) := hhc.strictMonoOn_of_injOn_Icc hb.le
    (by rw [hh0,hhb];exact zero_le_one) hhi
  have hclosed : h '' Icc 0 b = Icc 0 1 := by
    simpa only [hh0,hhb] using hhc.image_Icc_of_monotoneOn hb.le hhm.monotoneOn
  have hopen : h '' Ioo 0 b = Ioo 0 1 := by
    simpa only [hh0,hhb] using hhc.image_Ioo_of_strictMonoOn hb.le hhm
  have hcoord (t : ℝ) (ht : t ∈ Icc 0 b) : e (γ t) = ((u t : ℝ) : ℂ)*Complex.I := by
    apply Complex.ext
    · simp only [Complex.mul_re,Complex.ofReal_re,Complex.I_re,mul_zero,
        Complex.ofReal_im,Complex.I_im,zero_mul,sub_zero,hre t ht]
    · simp only [Complex.mul_im,Complex.ofReal_re,Complex.I_im,mul_one,
        Complex.ofReal_im,Complex.I_re,zero_mul,add_zero,u]
  have hcancel (t : ℝ) : d*h t = u t := by dsimp only [h];field_simp
  let β := fun t : ℝ => e.symm (((d*t : ℝ) : ℂ)*Complex.I)
  have hback (t : ℝ) (ht : t ∈ Icc 0 b) : β (h t) = γ t := by
    dsimp only [β]
    rw [hcancel,←hcoord t ht]
    exact e.left_inv (hsrc t ht)
  have htarget (t : ℝ) (ht : t ∈ Icc 0 1) : (((d*t : ℝ) : ℂ)*Complex.I) ∈ e.target := by
    obtain ⟨s,hs,hst⟩ := hclosed.symm ▸ ht
    rw [←hst,hcancel,←hcoord s hs]
    exact e.map_source (hsrc s hs)
  have hβi : InjOn β (Icc 0 1) := by
    intro t ht s hs hts
    have hh := congrArg e hts
    change e (e.symm (((d*t : ℝ) : ℂ)*Complex.I)) = e (e.symm (((d*s : ℝ) : ℂ)*Complex.I)) at hh
    rw [e.right_inv (htarget t ht),e.right_inv (htarget s hs)] at hh
    apply mul_left_cancel₀ hd
    simpa using congrArg Complex.im hh
  refine ⟨b,d,hb,hb1,hd,htarget,(fun z hz => (hsmall hz).2),
    (fun t ht => analytic_inverse_axis_analyticAt e hei (htarget t ht)),
    (fun t ht => (analytic_inverse_axis_deriv_ne_zero e hei hd (htarget t ht)).2),hβi,?_,?_,?_,?_⟩
  · simpa only [hh0,hzero] using hback 0 (left_mem_Icc.mpr hb.le)
  · simpa only [hhb] using hback b (right_mem_Icc.mpr hb.le)
  · rw [←hclosed,image_image]
    exact image_congr hback
  · rw [←hopen,image_image]
    exact image_congr (fun t ht => hback t (Ioo_subset_Icc_self ht))
end MCWDClassification
