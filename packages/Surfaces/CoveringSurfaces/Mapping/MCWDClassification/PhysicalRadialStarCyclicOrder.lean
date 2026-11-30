module
public import MCWDClassification.PhysicalCircleExitCyclicOrder
public import MCWDClassification.PhysicalBranchRadiusParameter
public import MCWDClassification.ContinuousCircleCyclicOrder
@[expose] public section
noncomputable section
open Set Function Metric
namespace MCWDClassification

/-- Moving actual points away from the hub have continuous direction. -/
theorem continuous_physicalCircleExitDirection
    {X : Type*} [TopologicalSpace X] (z : X → ℂ) (p : ℂ)
    (hc : Continuous z) (hne : ∀ x,z x ≠ p) :
    Continuous (fun x => physicalCircleExitDirection p (z x)) := by
  have hq : Continuous (fun x => Complex.orthonormalBasisOneI.repr (z x-p)) :=
    Complex.orthonormalBasisOneI.repr.continuous.comp (hc.sub continuous_const)
  have hqne (x : X) : Complex.orthonormalBasisOneI.repr (z x-p) ≠ 0 := by
    intro h
    have hh : z x-p = 0 := Complex.orthonormalBasisOneI.repr.injective (by simpa using h)
    exact hne x (sub_eq_zero.mp hh)
  exact (hq.norm.inv₀ (fun x => norm_ne_zero_iff.mpr (hqne x))).smul hq

/-- The radial coordinates derived from actual disjoint branches retain one
fixed cyclic incidence of the ORIGINAL labels on EVERY positive circle.
The data are precisely compact prefixes, strict radial increase and actual
intersection only at the hub; no fan or constant-order hypothesis is input. -/
theorem physical_radial_star_cyclic_order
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
      (∀ ρ : Icc (0 : ℝ) r,0 < (ρ : ℝ) → Injective (fun i => γ i ((e i).symm ρ))) ∧
      let inc : Ioc (0 : ℝ) r → Icc (0 : ℝ) r := fun ρ => ⟨ρ.val,ρ.property.1.le,ρ.property.2⟩
      let d := fun i (ρ : Ioc (0 : ℝ) r) => physicalCircleExitDirection p (γ i ((e i).symm (inc ρ)))
      (∀ i,Continuous (d i)) ∧
      ∀ i j (ρ σ : Ioc (0 : ℝ) r),
        Schoenflies.Plane.IsSectorPair (range (fun k => d k ρ)) (d i ρ) (d j ρ) ↔
          Schoenflies.Plane.IsSectorPair (range (fun k => d k σ)) (d i σ) (d j σ) := by
  obtain ⟨e,he,hrad,himage,hinj⟩ := finite_physical_branches_radius_parameters γ p s r hs hc hzero hmono hend hpair
  let inc : Ioc (0 : ℝ) r → Icc (0 : ℝ) r := fun ρ => ⟨ρ.val,ρ.property.1.le,ρ.property.2⟩
  let z := fun i (ρ : Ioc (0 : ℝ) r) => γ i ((e i).symm (inc ρ))
  let d := fun i (ρ : Ioc (0 : ℝ) r) => physicalCircleExitDirection p (z i ρ)
  have hinc : Continuous inc := continuous_subtype_val.subtype_mk _
  have hzc (i : ι) : Continuous (z i) :=
    (continuousOn_iff_continuous_domRestrict.mp (hc i)).comp ((e i).symm.continuous.comp hinc)
  have hzs (i : ι) (ρ : Ioc (0 : ℝ) r) : z i ρ ∈ sphere p (ρ : ℝ) := by
    simpa only [mem_sphere,dist_eq_norm] using hrad i (inc ρ)
  have hzne (i : ι) (ρ : Ioc (0 : ℝ) r) : z i ρ ≠ p := by
    intro h
    have hn := hrad i (inc ρ)
    change ‖z i ρ-p‖ = (ρ : ℝ) at hn
    rw [h,sub_self,norm_zero] at hn
    exact ρ.property.1.ne' hn.symm
  have hdc (i : ι) : Continuous (d i) := continuous_physicalCircleExitDirection (z i) p (hzc i) (hzne i)
  have hdd (i : ι) (ρ : Ioc (0 : ℝ) r) : Schoenflies.Plane.IsDirection (d i ρ) := by
    apply Schoenflies.Plane.isDirection_dir
    intro h
    have hh : z i ρ-p = 0 := Complex.orthonormalBasisOneI.repr.injective (by simpa using h)
    exact hzne i ρ (sub_eq_zero.mp hh)
  have hdi (ρ : Ioc (0 : ℝ) r) : Injective (fun i => d i ρ) := by
    intro i j hij
    apply hinj (inc ρ) ρ.property.1
    exact physicalCircleExitDirection_injOn_sphere p ρ.property.1 (hzs i ρ) (hzs j ρ) hij
  let : PreconnectedSpace (Ioc (0 : ℝ) r) :=
    isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ioc
  exact ⟨e,he,hrad,himage,hinj,hdc,
    fun i j ρ σ => continuous_distinct_directions_sector_pairs d hdc hdd hdi i j ρ σ⟩
end MCWDClassification
