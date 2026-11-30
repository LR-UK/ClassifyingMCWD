module
public import MCWDClassification.CurvedPolarGapTopology
@[expose] public section
noncomputable section
open Set Function Metric Schoenflies
open scoped Topology
namespace MCWDClassification

/-- The existing two-sided germ formulas yield actual approaches to BOTH
ends of a circular gap, including the opposite-direction case. -/
theorem arcCCW_endpoint_germ_window {u w : Plane}
    (hu : Plane.IsDirection u) (hw : Plane.IsDirection w) (hne : u ≠ w) :
    ∃ a : ℝ,0 < a ∧ ∀ t ∈ Ioo (0 : ℝ) a,
      u+t • Plane.perp u ∈ Plane.arcCCW u w ∧
      w-t • Plane.perp w ∈ Plane.arcCCW u w := by
  rcases lt_trichotomy (Plane.det u w) 0 with hneg | hzero | hpos
  · have hpos' : 0 < Plane.det w u := by rw [Plane.det_comm];linarith
    refine ⟨1,zero_lt_one,fun t ht => ?_⟩
    constructor
    · simpa only [one_smul] using Plane.germ_mem_arcCCW_rev_of_right hpos' ht.1 1
    · simpa only [one_smul] using Plane.germ_mem_arcCCW_rev_of_left hpos' ht.1 1
  · have hwneg : w = -u := Plane.eq_neg_of_det_eq_zero hu hw hne hzero
    have hi : inner ℝ u w = -1 := by
      rw [hwneg,inner_neg_right,real_inner_self_eq_norm_sq,hu.norm]
      norm_num
    refine ⟨1,zero_lt_one,fun t ht => ?_⟩
    have h1 : Plane.det u (u+t • Plane.perp u) = t := by
      simpa only [one_smul,hu.norm,one_pow,mul_one] using Plane.det_germ_self u 1 t
    have h2 : Plane.det (u+t • Plane.perp u) w = t := by
      simpa [hzero,hi] using Plane.det_germ u w 1 t
    have heq : w-t • Plane.perp w = 1 • w+(-t) • Plane.perp w := by module
    have h3 : Plane.det u (w-t • Plane.perp w) = t := by
      rw [heq]
      simpa [hzero,hi] using Plane.det_germ' u w 1 (-t)
    have h4 : Plane.det (w-t • Plane.perp w) w = t := by
      rw [heq]
      simpa [hw.norm] using Plane.det_germ_self' w 1 (-t)
    exact ⟨Or.inl ⟨h1.symm ▸ ht.1,h2.symm ▸ ht.1⟩,
      Or.inl ⟨h3.symm ▸ ht.1,h4.symm ▸ ht.1⟩⟩
  · obtain ⟨a,ha,hg⟩ := Plane.exists_germ_threshold hpos
    refine ⟨a,ha,fun t ht => ?_⟩
    simpa only [one_smul] using (hg 1 t zero_lt_one ht.1 (by simpa only [mul_one] using ht.2)).2

/-- BOTH actual endpoints belong to the closure of their circular gap. -/
theorem arcCCW_endpoints_mem_closure {u w : Plane}
    (hu : Plane.IsDirection u) (hw : Plane.IsDirection w) (hne : u ≠ w) :
    u ∈ closure (Plane.arcCCW u w) ∧ w ∈ closure (Plane.arcCCW u w) := by
  obtain ⟨a,ha,hg⟩ := arcCCW_endpoint_germ_window hu hw hne
  have hz : (0 : ℝ) ∈ closure (Ioo (0 : ℝ) a) := by rw [closure_Ioo ha.ne];exact left_mem_Icc.mpr ha.le
  have hc1 : Continuous (fun t : ℝ => u+t • Plane.perp u) := continuous_const.add (continuous_id.smul continuous_const)
  have hc2 : Continuous (fun t : ℝ => w-t • Plane.perp w) := continuous_const.sub (continuous_id.smul continuous_const)
  constructor
  · simpa only [zero_smul,add_zero] using hc1.continuousAt.continuousWithinAt.mem_closure hz (fun t ht => (hg t ht).1)
  · simpa only [zero_smul,sub_zero] using hc2.continuousAt.continuousWithinAt.mem_closure hz (fun t ht => (hg t ht).2)

/-- Radial normalization of the existing circular gap approaches its
actual endpoints at a fixed positive radius. -/
theorem curvedPolarGap_boundary_points_mem_closure {r : ℝ}
    (u w : Ioo (0 : ℝ) r → Plane)
    (hdu : ∀ ρ,Plane.IsDirection (u ρ)) (hdw : ∀ ρ,Plane.IsDirection (w ρ))
    (hne : ∀ ρ,u ρ ≠ w ρ) (ρ : Ioo (0 : ℝ) r) :
    (ρ : ℝ) • u ρ ∈ closure (curvedPolarGap r u w) ∧
      (ρ : ℝ) • w ρ ∈ closure (curvedPolarGap r u w) := by
  let f : Plane → Plane := fun v => (ρ : ℝ) • Plane.dir v
  have hf (v : Plane) (hv : v ≠ 0) : ContinuousAt f v := by
    change ContinuousAt (fun a : Plane => (ρ : ℝ) • (‖a‖⁻¹ • a)) v
    exact (continuous_const (y := (ρ : ℝ))).continuousAt.smul
      ((continuous_norm.continuousAt.inv₀ (norm_ne_zero_iff.mpr hv)).smul continuousAt_id)
  have hmap : MapsTo f (Plane.arcCCW (u ρ) (w ρ)) (curvedPolarGap r u w) := by
    intro v hv
    have hv0 : v ≠ 0 := by
      intro heq
      rw [heq] at hv
      simp [Plane.arcCCW,Plane.det] at hv
    refine ⟨ρ,?_,?_⟩
    · change ‖(ρ : ℝ) • Plane.dir v‖ = (ρ : ℝ)
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos ρ.property.1,(Plane.isDirection_dir hv0).norm,mul_one]
    · exact (Plane.smul_mem_arcCCW ρ.property.1).mpr ((Plane.dir_mem_arcCCW_iff hv0).mpr hv)
  have hp := arcCCW_endpoints_mem_closure (hdu ρ) (hdw ρ) (hne ρ)
  constructor
  · simpa only [f,Plane.dir_self (hdu ρ)] using (hf _ (hdu ρ).ne_zero).continuousWithinAt.mem_closure hp.1 hmap
  · simpa only [f,Plane.dir_self (hdw ρ)] using (hf _ (hdw ρ).ne_zero).continuousWithinAt.mem_closure hp.2 hmap
end MCWDClassification
