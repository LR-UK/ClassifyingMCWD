module
public import MCWDClassification.CirclePathAngularJoin
public import MCWDClassification.CurvedPolarGapTopology
public import Mathlib.Topology.Connected.LocallyPathConnected
@[expose] public section
noncomputable section
open Set Function Metric Schoenflies
namespace MCWDClassification

/-- Two ACTUAL unit directions in the same determinant-defined circular
gap have angular representatives less than one turn apart whose entire
interpolation stays in that gap. No tangent or angular-order premise. -/
theorem arcCCW_exists_short_angular_join {u w x y : Plane}
    (hu : Plane.IsDirection u) (hw : Plane.IsDirection w) (hne : u ≠ w)
    (hx : Plane.IsDirection x) (hy : Plane.IsDirection y)
    (hxgap : x ∈ Plane.arcCCW u w) (hygap : y ∈ Plane.arcCCW u w) :
    ∃ α β : ℝ,
      Complex.orthonormalBasisOneI.repr (Circle.exp α : ℂ) = x ∧
      Complex.orthonormalBasisOneI.repr (Circle.exp β : ℂ) = y ∧
      |β-α| < 2*Real.pi ∧ ∀ t ∈ Icc (0 : ℝ) 1,
        Complex.orthonormalBasisOneI.repr (Circle.exp (α+(β-α)*t) : ℂ) ∈ Plane.arcCCW u w := by
  let D := Plane.arcCCW u w ∩ ball (0 : Plane) 2
  have hDo : IsOpen D :=
    (isOpen_moving_arcCCW (fun _ : Plane => u) id (fun _ : Plane => w)
      continuous_const continuous_id continuous_const).inter isOpen_ball
  have hDc : IsConnected D := Plane.isConnected_arcCCW_ball_of_ne hu hw hne (by norm_num)
  have hxD : x ∈ D := ⟨hxgap,by simpa only [mem_ball,dist_zero_right,hx.norm] using (by norm_num : (1:ℝ)<2)⟩
  have hyD : y ∈ D := ⟨hygap,by simpa only [mem_ball,dist_zero_right,hy.norm] using (by norm_num : (1:ℝ)<2)⟩
  obtain ⟨q,hq⟩ := (hDo.isConnected_iff_isPathConnected.mp hDc).joinedIn x hxD y hyD
  have hqne (t : unitInterval) : q t ≠ 0 := by
    intro hzero
    have hh := (hq t).1
    rw [hzero] at hh
    simp [Plane.arcCCW,Plane.det] at hh
  let qC : unitInterval → Circle := fun t =>
    ⟨Complex.orthonormalBasisOneI.repr.symm (Plane.dir (q t)),by
      apply mem_sphere_zero_iff_norm.mpr
      rw [Complex.orthonormalBasisOneI.repr.symm.norm_map,(Plane.isDirection_dir (hqne t)).norm]⟩
  have hqc : Continuous qC := by
    apply Continuous.subtype_mk
    change Continuous (fun t => Complex.orthonormalBasisOneI.repr.symm (‖q t‖⁻¹ • q t))
    exact Complex.orthonormalBasisOneI.repr.symm.continuous.comp
      ((q.continuous.norm.inv₀ (fun t => norm_ne_zero_iff.mpr (hqne t))).smul q.continuous)
  have hrepr (t : unitInterval) : Complex.orthonormalBasisOneI.repr (qC t : ℂ) = Plane.dir (q t) :=
    Complex.orthonormalBasisOneI.repr.apply_symm_apply _
  have hqgap (t : unitInterval) : Complex.orthonormalBasisOneI.repr (qC t : ℂ) ∈ Plane.arcCCW u w := by
    rw [hrepr]
    exact (Plane.dir_mem_arcCCW_iff (hqne t)).mpr (hq t).1
  let qP : Path (qC 0) (qC 1) := {toFun := qC,continuous_toFun := hqc,source' := rfl,target' := rfl}
  have hproper : Set.range qP ≠ univ := by
    let uC : Circle := ⟨Complex.orthonormalBasisOneI.repr.symm u,by
      apply mem_sphere_zero_iff_norm.mpr
      rw [Complex.orthonormalBasisOneI.repr.symm.norm_map,hu.norm]⟩
    intro hall
    obtain ⟨t,ht⟩ : uC ∈ Set.range qP := hall.symm ▸ mem_univ uC
    have hh := hqgap t
    change qC t = uC at ht
    rw [ht] at hh
    have hh' : u ∈ Plane.arcCCW u w := by simpa only [uC,LinearIsometryEquiv.apply_symm_apply] using hh
    exact Plane.left_notMem_arcCCW u w hh'
  obtain ⟨α,β,hα,hβ,hwidth,hjoin⟩ := circle_path_exists_short_angular_join qP hproper
  refine ⟨α,β,?_,?_,hwidth,?_⟩
  · rw [hα]
    rw [hrepr,q.source,Plane.dir,hx.norm,inv_one,one_smul]
  · rw [hβ]
    rw [hrepr,q.target,Plane.dir,hy.norm,inv_one,one_smul]
  · intro t ht
    obtain ⟨v,hv⟩ := hjoin t ht
    rw [← hv]
    exact hqgap v
end MCWDClassification
