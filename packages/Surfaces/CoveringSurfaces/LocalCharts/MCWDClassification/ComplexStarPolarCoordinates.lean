module
public import MCWDClassification.PhysicalRadialStarCyclicOrder
public import MCWDClassification.CurvedPolarSectorComponents
@[expose] public section
noncomputable section
open Set Function Metric Schoenflies
namespace MCWDClassification

/-- Fixed affine isometric coordinates centered at the ORIGINAL hub. -/
def physicalStarPlaneCoordinates (p : ℂ) : ℂ ≃ₜ Plane :=
  (Homeomorph.addRight (-p)).trans Complex.orthonormalBasisOneI.repr.toHomeomorph

@[simp] theorem physicalStarPlaneCoordinates_apply (p z : ℂ) :
    physicalStarPlaneCoordinates p z = Complex.orthonormalBasisOneI.repr (z-p) := rfl

@[simp] theorem norm_physicalStarPlaneCoordinates (p z : ℂ) :
    ‖physicalStarPlaneCoordinates p z‖ = ‖z-p‖ := Complex.orthonormalBasisOneI.repr.norm_map _

/-- The physical direction at radius rho, retaining the original branch
and its derived inverse radius homeomorphism. -/
def originalStarRadialDirection {ι : Type*} (γ : ι → ℝ → ℂ) (p : ℂ)
    {s : ι → ℝ} {r : ℝ} (e : ∀ i,Icc (0 : ℝ) (s i) ≃ₜ Icc (0 : ℝ) r)
    (i : ι) (ρ : Ioo (0 : ℝ) r) : Plane :=
  physicalCircleExitDirection p (γ i ((e i).symm ⟨ρ.val,ρ.property.1.le,ρ.property.2.le⟩))

/-- Exact original-image identity: polar traces are the ORIGINAL compact
branch images inside the open disk, with just the hub removed. -/
theorem original_star_polar_branch_identity
    {ι : Type*} (γ : ι → ℝ → ℂ) (p : ℂ) {s : ι → ℝ} {r : ℝ}
    (e : ∀ i,Icc (0 : ℝ) (s i) ≃ₜ Icc (0 : ℝ) r)
    (he : ∀ i t,(e i t : ℝ) = ‖γ i t-p‖)
    (hrad : ∀ i ρ,‖γ i ((e i).symm ρ)-p‖ = (ρ : ℝ)) :
    (physicalStarPlaneCoordinates p) ⁻¹' curvedPolarBranches r (originalStarRadialDirection γ p e) =
      (⋃ i,γ i '' Icc 0 (s i)) ∩ (ball p r \ {p}) := by
  let E := physicalStarPlaneCoordinates p
  ext z
  constructor
  · intro hz
    obtain ⟨i,ρ,hρ⟩ := mem_iUnion.mp hz
    let τ : Icc (0 : ℝ) r := ⟨ρ.val,ρ.property.1.le,ρ.property.2.le⟩
    let w := γ i ((e i).symm τ)
    have hwn : ‖E w‖ = (ρ : ℝ) := by
      simpa only [E,norm_physicalStarPlaneCoordinates] using hrad i τ
    have hsame : (ρ : ℝ) • originalStarRadialDirection γ p e i ρ = E w := by
      change (ρ : ℝ) • (‖E w‖⁻¹ • E w) = E w
      rw [hwn,smul_smul,mul_inv_cancel₀ ρ.property.1.ne',one_smul]
    have hwz : w = z := E.injective (hsame.symm.trans hρ)
    refine ⟨mem_iUnion.mpr ⟨i,?_⟩,?_,?_⟩
    · exact ⟨(e i).symm τ,((e i).symm τ).property,hwz⟩
    · have hzn : ‖z-p‖ = (ρ : ℝ) := by
        rw [←hwz]
        exact hrad i τ
      simpa only [mem_ball,dist_eq_norm,hzn] using ρ.property.2
    · intro hzp
      have hw : w = p := hwz.trans hzp
      have hn := hrad i τ
      change ‖w-p‖ = (ρ : ℝ) at hn
      rw [hw,sub_self,norm_zero] at hn
      exact ρ.property.1.ne' hn.symm
  · rintro ⟨hz,hzb,hzp⟩
    obtain ⟨i,t,ht,htz⟩ := mem_iUnion.mp hz
    let τ := e i ⟨t,ht⟩
    have hτ : (τ : ℝ) = ‖z-p‖ := by rw [he,htz]
    have hτ0 : 0 < (τ : ℝ) := by
      rw [hτ]
      exact norm_pos_iff.mpr (sub_ne_zero.mpr hzp)
    have hτr : (τ : ℝ) < r := by simpa only [mem_ball,dist_eq_norm,←hτ] using hzb
    let ρ : Ioo (0 : ℝ) r := ⟨τ.val,hτ0,hτr⟩
    have hback : γ i ((e i).symm ⟨ρ.val,ρ.property.1.le,ρ.property.2.le⟩) = z := by
      have htau : (⟨ρ.val,ρ.property.1.le,ρ.property.2.le⟩ : Icc (0 : ℝ) r) = τ := Subtype.ext rfl
      rw [htau]
      simpa only [τ,(e i).symm_apply_apply] using htz
    apply mem_iUnion.mpr
    refine ⟨i,ρ,?_⟩
    change (ρ : ℝ) • Plane.dir (E (γ i ((e i).symm ⟨ρ.val,ρ.property.1.le,ρ.property.2.le⟩))) = E z
    rw [hback,Plane.dir]
    have hzn : ‖E z‖ = (ρ : ℝ) := by simpa only [E,norm_physicalStarPlaneCoordinates] using hτ.symm
    rw [hzn,smul_smul,mul_inv_cancel₀ ρ.property.1.ne',one_smul]
end MCWDClassification
