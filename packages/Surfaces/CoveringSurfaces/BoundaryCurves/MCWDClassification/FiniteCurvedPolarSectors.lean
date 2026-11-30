module
public import MCWDClassification.CurvedPolarGapTopology
@[expose] public section
noncomputable section
open Set Function Metric Schoenflies
namespace MCWDClassification

/-- Actual curved branch traces in the open punctured disk, expressed in
their genuine radius coordinate. -/
def curvedPolarBranches {ι : Type*} (r : ℝ)
    (d : ι → Ioo (0 : ℝ) r → Plane) : Set Plane :=
  ⋃ i,range (fun ρ : Ioo (0 : ℝ) r => (ρ : ℝ) • d i ρ)

/-- Continuous distinct physical direction branches determine a finite
partition of their ACTUAL disk complement into connected open curved gaps.
The gap labels are the original consecutive branch labels. -/
theorem finite_curved_polar_sector_partition
    {ι : Type*} [Fintype ι] {r : ℝ} (hr : 0 < r)
    (d : ι → Ioo (0 : ℝ) r → Plane) (hc : ∀ i,Continuous (d i))
    (hd : ∀ i ρ,Plane.IsDirection (d i ρ)) (hi : ∀ ρ,Injective (fun i => d i ρ))
    (h2 : ∃ i j : ι,i ≠ j) :
    ∃ P : Set (ι × ι),P.Finite ∧
      (∀ ij,ij ∈ P ↔ ∀ ρ,Plane.IsSectorPair (range (fun k => d k ρ)) (d ij.1 ρ) (d ij.2 ρ)) ∧
      (∀ ij ∈ P,IsOpen (curvedPolarGap r (d ij.1) (d ij.2)) ∧
        IsConnected (curvedPolarGap r (d ij.1) (d ij.2))) ∧
      (∀ ij ∈ P,∀ kl ∈ P,ij ≠ kl →
        Disjoint (curvedPolarGap r (d ij.1) (d ij.2)) (curvedPolarGap r (d kl.1) (d kl.2))) ∧
      (⋃ ij ∈ P,curvedPolarGap r (d ij.1) (d ij.2)) =
        ball (0 : Plane) r \ ({0} ∪ curvedPolarBranches r d) := by
  classical
  let : ConnectedSpace (Ioo (0 : ℝ) r) := isConnected_iff_connectedSpace.mp (isConnected_Ioo hr)
  let ρ₀ : Ioo (0 : ℝ) r := ⟨r/2,half_pos hr,half_lt_self hr⟩
  let P : Set (ι × ι) := {ij | Plane.IsSectorPair
    (range (fun k => d k ρ₀)) (d ij.1 ρ₀) (d ij.2 ρ₀)}
  have hP (ij : ι × ι) : ij ∈ P ↔ ∀ ρ,Plane.IsSectorPair
      (range (fun k => d k ρ)) (d ij.1 ρ) (d ij.2 ρ) := by
    constructor
    · intro hp ρ
      exact (continuous_distinct_directions_sector_pairs d hc hd hi ij.1 ij.2 ρ₀ ρ).mp hp
    · intro hp
      exact hp ρ₀
  have htop (ij : ι × ι) (hp : ij ∈ P) :
      IsOpen (curvedPolarGap r (d ij.1) (d ij.2)) ∧
      IsConnected (curvedPolarGap r (d ij.1) (d ij.2)) :=
    ⟨isOpen_curvedPolarGap _ _ (hc _) (hc _),
      isConnected_curvedPolarGap hr _ _ (hc _) (hc _) (hd _) (hd _)
        (fun ρ => ((hP ij).mp hp ρ).2.2.1)⟩
  have hdis (ij : ι × ι) (hp : ij ∈ P) (kl : ι × ι) (hq : kl ∈ P) (hne : ij ≠ kl) :
      Disjoint (curvedPolarGap r (d ij.1) (d ij.2)) (curvedPolarGap r (d kl.1) (d kl.2)) := by
    rw [Set.disjoint_left]
    rintro z ⟨ρ,hρ,hz⟩ ⟨σ,hσ,hw⟩
    have heq : σ = ρ := Subtype.ext (hσ.symm.trans hρ)
    subst σ
    have hdir : ∀ v ∈ range (fun k => d k ρ),Plane.IsDirection v := by
      rintro v ⟨k,rfl⟩
      exact hd k ρ
    obtain ⟨h1,h2⟩ := Plane.IsSectorPair.unique hdir ((hP ij).mp hp ρ) ((hP kl).mp hq ρ) hz hw
    exact hne (Prod.ext (hi ρ h1) (hi ρ h2))
  refine ⟨P,Set.toFinite _,hP,htop,hdis,?_⟩
  ext z
  constructor
  · intro hz
    obtain ⟨ij,hij,ρ,hρ,hzarc⟩ := mem_iUnion₂.mp hz
    refine ⟨?_,?_⟩
    · simpa only [mem_ball,dist_zero_right,hρ] using ρ.property.2
    · rintro (hz0 | hzbranch)
      · have hz0' : z = 0 := hz0
        rw [hz0',norm_zero] at hρ
        exact ρ.property.1.ne' hρ.symm
      · obtain ⟨k,σ,hσ⟩ := mem_iUnion.mp hzbranch
        have hn : (σ : ℝ) = (ρ : ℝ) := by
          have hh := congrArg norm hσ
          simpa only [norm_smul,Real.norm_eq_abs,abs_of_pos σ.property.1,(hd k σ).norm,mul_one,hρ] using hh
        have hs : σ = ρ := Subtype.ext hn
        subst σ
        rw [←hσ] at hzarc
        exact ((hP ij).mp hij ρ).2.2.2 _ (mem_range_self k)
          ((Plane.smul_mem_arcCCW ρ.property.1).mp hzarc)
  · intro hz
    have hz0 : z ≠ 0 := fun heq => hz.2 (Or.inl heq)
    have hzr : ‖z‖ < r := by simpa only [mem_ball,dist_zero_right] using hz.1
    let ρ : Ioo (0 : ℝ) r := ⟨‖z‖,norm_pos_iff.mpr hz0,hzr⟩
    have hdir : ∀ v ∈ range (fun k => d k ρ),Plane.IsDirection v := by
      rintro v ⟨k,rfl⟩
      exact hd k ρ
    have htwo : ∃ a ∈ range (fun k => d k ρ),∃ b ∈ range (fun k => d k ρ),a ≠ b := by
      obtain ⟨i,j,hij⟩ := h2
      exact ⟨d i ρ,mem_range_self i,d j ρ,mem_range_self j,(hi ρ).ne hij⟩
    have hfree : Plane.dir z ∉ range (fun k => d k ρ) := by
      rintro ⟨i,hei⟩
      apply hz.2
      right
      apply mem_iUnion.mpr
      refine ⟨i,ρ,?_⟩
      dsimp only at hei ⊢
      rw [hei]
      change ‖z‖ • (‖z‖⁻¹ • z) = z
      rw [smul_smul,mul_inv_cancel₀ (norm_ne_zero_iff.mpr hz0),one_smul]
    obtain ⟨a,b,hab,hzab⟩ := Plane.exists_isSectorPair (Set.finite_range _) hdir htwo hz0 hfree
    obtain ⟨i,hi'⟩ := hab.1
    obtain ⟨j,hj'⟩ := hab.2.1
    subst a
    subst b
    have hp : (i,j) ∈ P :=
      (continuous_distinct_directions_sector_pairs d hc hd hi i j ρ ρ₀).mp hab
    exact mem_iUnion₂.mpr ⟨(i,j),hp,ρ,rfl,hzab⟩
end MCWDClassification
