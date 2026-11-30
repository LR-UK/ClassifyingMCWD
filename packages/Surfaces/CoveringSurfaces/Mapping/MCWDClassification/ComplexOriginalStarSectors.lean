module
public import MCWDClassification.OriginalStarPolarDirectionData
@[expose] public section
noncomputable section
open Set Function Metric Schoenflies
namespace MCWDClassification

/-- The literal complex gap with its ORIGINAL adjacent branch labels. -/
def complexOriginalStarGap {ι : Type*} (γ : ι → ℝ → ℂ) (p : ℂ)
    {s : ι → ℝ} {r : ℝ} (e : ∀ i,Icc (0 : ℝ) (s i) ≃ₜ Icc (0 : ℝ) r)
    (ij : ι × ι) : Set ℂ :=
  (physicalStarPlaneCoordinates p) ⁻¹' curvedPolarGap r
    (originalStarRadialDirection γ p e ij.1) (originalStarRadialDirection γ p e ij.2)

/-- Exact complementary sectors of the ORIGINAL complex branch images.
All directions, cyclic pairs, open regions and component labels are derived
from ordinary actual compact radial-star data; no fan premise is used. -/
theorem complex_original_star_sector_components
    {ι : Type*} [Fintype ι] (γ : ι → ℝ → ℂ) (p : ℂ) (s : ι → ℝ) {r : ℝ} (hr : 0 < r)
    (hs : ∀ i,0 < s i)
    (hc : ∀ i,ContinuousOn (γ i) (Icc 0 (s i))) (hzero : ∀ i,γ i 0 = p)
    (hmono : ∀ i,StrictMonoOn (fun t => ‖γ i t-p‖) (Icc 0 (s i)))
    (hend : ∀ i,‖γ i (s i)-p‖ = r)
    (hpair : ∀ i j,i ≠ j → (γ i '' Icc 0 (s i)) ∩ (γ j '' Icc 0 (s j)) ⊆ {p})
    (h2 : ∃ i j : ι,i ≠ j) :
    ∃ (e : ∀ i,Icc (0 : ℝ) (s i) ≃ₜ Icc (0 : ℝ) r) (P : Set (ι × ι)),
      (∀ i t,(e i t : ℝ) = ‖γ i t-p‖) ∧
      (∀ i ρ,‖γ i ((e i).symm ρ)-p‖ = (ρ : ℝ)) ∧ P.Finite ∧
      (∀ ij,ij ∈ P ↔ ∀ ρ,Plane.IsSectorPair
        (range (fun k => originalStarRadialDirection γ p e k ρ))
        (originalStarRadialDirection γ p e ij.1 ρ) (originalStarRadialDirection γ p e ij.2 ρ)) ∧
      (∀ ij ∈ P,IsOpen (complexOriginalStarGap γ p e ij) ∧
        IsConnected (complexOriginalStarGap γ p e ij) ∧
        ∀ z ∈ complexOriginalStarGap γ p e ij,
          connectedComponentIn (ball p r \ ⋃ i,γ i '' Icc 0 (s i)) z = complexOriginalStarGap γ p e ij) ∧
      (∀ ij ∈ P,∀ kl ∈ P,ij ≠ kl → Disjoint (complexOriginalStarGap γ p e ij) (complexOriginalStarGap γ p e kl)) ∧
      (⋃ ij ∈ P,complexOriginalStarGap γ p e ij) = ball p r \ ⋃ i,γ i '' Icc 0 (s i) := by
  obtain ⟨e,he,hrad,_himage,hdc,hdd,hdi,htrace⟩ :=
    original_star_polar_direction_data γ p s r hs hc hzero hmono hend hpair
  let d := originalStarRadialDirection γ p e
  let E := physicalStarPlaneCoordinates p
  let B := ⋃ i,γ i '' Icc 0 (s i)
  have hpB : p ∈ B := by
    obtain ⟨i,j,_⟩ := h2
    exact mem_iUnion.mpr ⟨i,0,⟨le_rfl,(hs i).le⟩,hzero i⟩
  have hEb : E ⁻¹' ball (0 : Plane) r = ball p r := by
    ext z
    simp only [mem_preimage,mem_ball,dist_eq_norm,sub_zero,E,norm_physicalStarPlaneCoordinates]
  have hEp : E ⁻¹' ({0} : Set Plane) = {p} := by
    ext z
    have hp0 : E p = 0 := by simp only [E,physicalStarPlaneCoordinates_apply,sub_self,map_zero]
    change E z = 0 ↔ z = p
    rw [←hp0]
    exact E.injective.eq_iff
  have hU : E ⁻¹' (ball (0 : Plane) r \ ({0} ∪ curvedPolarBranches r d)) = ball p r \ B := by
    rw [preimage_sdiff,preimage_union,hEb,hEp,htrace]
    ext z
    have hzpb : z = p → z ∈ B := fun h => h.symm ▸ hpB
    simp only [mem_sdiff,mem_union,mem_singleton_iff,mem_inter_iff]
    tauto
  obtain ⟨P,hfin,hP,htop,hdis,hcover⟩ := finite_curved_polar_sector_partition hr d hdc hdd hdi h2
  let Q : ι × ι → Set ℂ := complexOriginalStarGap γ p e
  have hQo (ij : ι × ι) (hp : ij ∈ P) : IsOpen (Q ij) := (htop ij hp).1.preimage E.continuous
  have hQc (ij : ι × ι) (hp : ij ∈ P) : IsConnected (Q ij) := E.isConnected_preimage.mpr (htop ij hp).2
  have hQd (ij : ι × ι) (hp : ij ∈ P) (kl : ι × ι) (hq : kl ∈ P) (hne : ij ≠ kl) : Disjoint (Q ij) (Q kl) := by
    rw [Set.disjoint_left]
    intro z hz hz'
    exact Set.disjoint_left.mp (hdis ij hp kl hq hne) hz hz'
  have hQcover : (⋃ ij ∈ P,Q ij) = ball p r \ B := by
    calc
      (⋃ ij ∈ P,Q ij) = E ⁻¹' (⋃ ij ∈ P,curvedPolarGap r (d ij.1) (d ij.2)) := by
        simp only [Q,complexOriginalStarGap,E,d,preimage_iUnion]
      _ = E ⁻¹' (ball (0 : Plane) r \ ({0} ∪ curvedPolarBranches r d)) := congrArg (fun T => E ⁻¹' T) hcover
      _ = ball p r \ B := hU
  let A : P → Set ℂ := fun ij => Q ij.val
  have hAcover : (⋃ ij : P,A ij) = ball p r \ B := by
    rw [←hQcover]
    ext z
    constructor
    · intro hz
      obtain ⟨ij,hz'⟩ := mem_iUnion.mp hz
      exact mem_iUnion₂.mpr ⟨ij.val,ij.property,hz'⟩
    · intro hz
      obtain ⟨ij,hij,hz'⟩ := mem_iUnion₂.mp hz
      exact mem_iUnion.mpr ⟨⟨ij,hij⟩,hz'⟩
  refine ⟨e,P,he,hrad,hfin,hP,?_,hQd,hQcover⟩
  intro ij hij
  refine ⟨hQo ij hij,hQc ij hij,?_⟩
  intro z hz
  rw [←hAcover]
  exact component_iUnion_disjoint_open_family A
    (fun j => hQo j.val j.property) (fun j => hQc j.val j.property)
    (fun j k hne => hQd j.val j.property k.val k.property (fun heq => hne (Subtype.ext heq)))
    ⟨ij,hij⟩ hz
end MCWDClassification
