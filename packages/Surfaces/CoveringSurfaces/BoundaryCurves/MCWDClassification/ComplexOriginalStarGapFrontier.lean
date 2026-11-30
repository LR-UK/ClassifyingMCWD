module
public import MCWDClassification.CurvedPolarGapLocalFrontier
public import MCWDClassification.ComplexOriginalStarSectors
@[expose] public section
noncomputable section
open Set Function Metric Schoenflies
namespace MCWDClassification

@[simp] theorem physicalStarPlaneCoordinates_preimage_ball (p : ℂ) (r : ℝ) :
    (physicalStarPlaneCoordinates p) ⁻¹' ball (0 : Plane) r = ball p r := by
  ext z
  simp only [mem_preimage,mem_ball,dist_eq_norm,sub_zero,norm_physicalStarPlaneCoordinates]

@[simp] theorem physicalStarPlaneCoordinates_preimage_zero (p : ℂ) :
    (physicalStarPlaneCoordinates p) ⁻¹' ({0} : Set Plane) = {p} := by
  ext z
  have hp0 : physicalStarPlaneCoordinates p p = 0 := by simp only [physicalStarPlaneCoordinates_apply,sub_self,map_zero]
  change physicalStarPlaneCoordinates p z = 0 ↔ z = p
  rw [←hp0]
  exact (physicalStarPlaneCoordinates p).injective.eq_iff

/-- The single-labelled physical trace identity retains the ORIGINAL
branch image, and excludes only the hub and outer cutting circle. -/
theorem original_star_single_polar_trace_identity
    {ι : Type*} (γ : ι → ℝ → ℂ) (p : ℂ) {s : ι → ℝ} {r : ℝ}
    (e : ∀ i,Icc (0 : ℝ) (s i) ≃ₜ Icc (0 : ℝ) r)
    (he : ∀ i t,(e i t : ℝ) = ‖γ i t-p‖)
    (hrad : ∀ i ρ,‖γ i ((e i).symm ρ)-p‖ = (ρ : ℝ)) (i : ι) :
    (physicalStarPlaneCoordinates p) ⁻¹' curvedPolarBoundaryTrace r (originalStarRadialDirection γ p e i) =
      (γ i '' Icc 0 (s i)) ∩ (ball p r \ {p}) := by
  have h := original_star_polar_branch_identity (fun _ : Unit => γ i) p (fun _ => e i)
    (fun _ => he i) (fun _ => hrad i)
  simpa only [curvedPolarBranches,curvedPolarBoundaryTrace,originalStarRadialDirection,iUnion_const] using h

/-- Exact local frontier along the ORIGINAL two adjacent branches. The
analytic/side-count applications need no claim about the outer circle. -/
theorem complexOriginalStarGap_frontier_inter_ball
    {ι : Type*} (γ : ι → ℝ → ℂ) (p : ℂ) {s : ι → ℝ} {r : ℝ} (hr : 0 < r)
    (e : ∀ i,Icc (0 : ℝ) (s i) ≃ₜ Icc (0 : ℝ) r)
    (he : ∀ i t,(e i t : ℝ) = ‖γ i t-p‖)
    (hrad : ∀ i ρ,‖γ i ((e i).symm ρ)-p‖ = (ρ : ℝ))
    (hs : ∀ i,0 < s i) (hzero : ∀ i,γ i 0 = p)
    (hc : ∀ i,Continuous (originalStarRadialDirection γ p e i))
    (hd : ∀ i ρ,Plane.IsDirection (originalStarRadialDirection γ p e i ρ))
    (i j : ι) (hne : ∀ ρ,originalStarRadialDirection γ p e i ρ ≠ originalStarRadialDirection γ p e j ρ) :
    frontier (complexOriginalStarGap γ p e (i,j)) ∩ ball p r =
      (γ i '' Icc 0 (s i) ∪ γ j '' Icc 0 (s j)) ∩ ball p r := by
  have hbase := curvedPolarGap_frontier_inter_ball hr
    (originalStarRadialDirection γ p e i) (originalStarRadialDirection γ p e j)
    (hc i) (hc j) (hd i) (hd j) hne
  have hpre := congrArg (fun T => (physicalStarPlaneCoordinates p) ⁻¹' T) hbase
  rw [preimage_inter,(physicalStarPlaneCoordinates p).preimage_frontier,
    physicalStarPlaneCoordinates_preimage_ball,preimage_union,preimage_union,
    physicalStarPlaneCoordinates_preimage_zero,
    original_star_single_polar_trace_identity γ p e he hrad i,
    original_star_single_polar_trace_identity γ p e he hrad j] at hpre
  refine hpre.trans ?_
  have hpi : p ∈ γ i '' Icc 0 (s i) := ⟨0,⟨le_rfl,(hs i).le⟩,hzero i⟩
  ext z
  have hzi : z = p → z ∈ γ i '' Icc 0 (s i) := fun h => h.symm ▸ hpi
  have hzb : z = p → z ∈ ball p r := fun h => h.symm ▸ mem_ball_self hr
  simp only [mem_union,mem_singleton_iff,mem_inter_iff,mem_sdiff]
  tauto

/-- Exact disk-local closure, expressed solely using the actual complex
gap and ORIGINAL compact branch images. -/
theorem complexOriginalStarGap_closure_inter_ball
    {ι : Type*} (γ : ι → ℝ → ℂ) (p : ℂ) {s : ι → ℝ} {r : ℝ} (hr : 0 < r)
    (e : ∀ i,Icc (0 : ℝ) (s i) ≃ₜ Icc (0 : ℝ) r)
    (he : ∀ i t,(e i t : ℝ) = ‖γ i t-p‖)
    (hrad : ∀ i ρ,‖γ i ((e i).symm ρ)-p‖ = (ρ : ℝ))
    (hs : ∀ i,0 < s i) (hzero : ∀ i,γ i 0 = p)
    (hc : ∀ i,Continuous (originalStarRadialDirection γ p e i))
    (hd : ∀ i ρ,Plane.IsDirection (originalStarRadialDirection γ p e i ρ))
    (i j : ι) (hne : ∀ ρ,originalStarRadialDirection γ p e i ρ ≠ originalStarRadialDirection γ p e j ρ) :
    closure (complexOriginalStarGap γ p e (i,j)) ∩ ball p r =
      (complexOriginalStarGap γ p e (i,j) ∪ γ i '' Icc 0 (s i) ∪ γ j '' Icc 0 (s j)) ∩ ball p r := by
  have hf := complexOriginalStarGap_frontier_inter_ball γ p hr e he hrad hs hzero hc hd i j hne
  rw [closure_eq_self_union_frontier]
  ext z
  have hzf := Set.ext_iff.mp hf z
  simp only [mem_inter_iff,mem_union] at hzf ⊢
  tauto
end MCWDClassification
