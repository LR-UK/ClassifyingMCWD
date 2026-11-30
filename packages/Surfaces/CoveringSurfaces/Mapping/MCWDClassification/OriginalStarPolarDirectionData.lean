module
public import MCWDClassification.ComplexStarPolarCoordinates
@[expose] public section
noncomputable section
open Set Function Metric Schoenflies
namespace MCWDClassification

/-- All polar direction data are derived from the ORIGINAL physical
branches, including the exact physical trace identity. -/
theorem original_star_polar_direction_data
    {ι : Type*} (γ : ι → ℝ → ℂ) (p : ℂ) (s : ι → ℝ) (r : ℝ)
    (hs : ∀ i,0 < s i)
    (hc : ∀ i,ContinuousOn (γ i) (Icc 0 (s i))) (hzero : ∀ i,γ i 0 = p)
    (hmono : ∀ i,StrictMonoOn (fun t => ‖γ i t-p‖) (Icc 0 (s i)))
    (hend : ∀ i,‖γ i (s i)-p‖ = r)
    (hpair : ∀ i j,i ≠ j → (γ i '' Icc 0 (s i)) ∩ (γ j '' Icc 0 (s j)) ⊆ {p}) :
    ∃ e : ∀ i,Icc (0 : ℝ) (s i) ≃ₜ Icc (0 : ℝ) r,
      (∀ i t,(e i t : ℝ) = ‖γ i t-p‖) ∧
      (∀ i ρ,‖γ i ((e i).symm ρ)-p‖ = (ρ : ℝ)) ∧
      (∀ i,range (fun ρ : Icc (0 : ℝ) r => γ i ((e i).symm ρ)) = γ i '' Icc 0 (s i)) ∧
      (∀ i,Continuous (originalStarRadialDirection γ p e i)) ∧
      (∀ i ρ,Plane.IsDirection (originalStarRadialDirection γ p e i ρ)) ∧
      (∀ ρ,Injective (fun i => originalStarRadialDirection γ p e i ρ)) ∧
      (physicalStarPlaneCoordinates p) ⁻¹' curvedPolarBranches r (originalStarRadialDirection γ p e) =
        (⋃ i,γ i '' Icc 0 (s i)) ∩ (ball p r \ {p}) := by
  obtain ⟨e,he,hrad,himage,hinj⟩ :=
    finite_physical_branches_radius_parameters γ p s r hs hc hzero hmono hend hpair
  let inc : Ioo (0 : ℝ) r → Icc (0 : ℝ) r := fun ρ => ⟨ρ.val,ρ.property.1.le,ρ.property.2.le⟩
  have hsphere (i : ι) (ρ : Ioo (0 : ℝ) r) : γ i ((e i).symm (inc ρ)) ∈ sphere p (ρ : ℝ) := by
    simpa only [mem_sphere,dist_eq_norm] using hrad i (inc ρ)
  refine ⟨e,he,hrad,himage,?_,?_,?_,original_star_polar_branch_identity γ p e he hrad⟩
  · intro i
    have hinc : Continuous inc := continuous_subtype_val.subtype_mk _
    have hzc : Continuous (fun ρ : Ioo (0 : ℝ) r => γ i ((e i).symm (inc ρ))) :=
      (continuousOn_iff_continuous_domRestrict.mp (hc i)).comp ((e i).symm.continuous.comp hinc)
    apply continuous_physicalCircleExitDirection _ p hzc
    intro ρ h
    have hh := hrad i (inc ρ)
    rw [h,sub_self,norm_zero] at hh
    exact ρ.property.1.ne' hh.symm
  · intro i ρ
    apply Plane.isDirection_dir
    intro h
    have hn := congrArg norm h
    simp only [LinearIsometryEquiv.norm_map,norm_zero] at hn
    have hh := hrad i (inc ρ)
    exact ρ.property.1.ne' (hh.symm.trans hn)
  · intro ρ i j hij
    apply hinj (inc ρ) ρ.property.1
    exact physicalCircleExitDirection_injOn_sphere p ρ.property.1 (hsphere i ρ) (hsphere j ρ) hij
end MCWDClassification
