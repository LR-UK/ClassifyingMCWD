module
public import MCWDClassification.PolarArcEndpointClosure
@[expose] public section
noncomputable section
open Set Function Metric Schoenflies
namespace MCWDClassification

/-- Literal moving branch trace on positive radii, not a straight ray. -/
def curvedPolarBoundaryTrace (r : ℝ) (u : Ioo (0 : ℝ) r → Plane) : Set Plane :=
  range (fun ρ : Ioo (0 : ℝ) r => (ρ : ℝ) • u ρ)

/-- Reversing the same two physical boundary labels gives disjoint gaps. -/
theorem curvedPolarGap_reverse_disjoint {r : ℝ} (u w : Ioo (0 : ℝ) r → Plane) :
    Disjoint (curvedPolarGap r u w) (curvedPolarGap r w u) := by
  rw [Set.disjoint_left]
  rintro z ⟨ρ,hρ,hz⟩ ⟨σ,hσ,hw⟩
  have heq : σ = ρ := Subtype.ext (hσ.symm.trans hρ)
  subst σ
  exact Plane.notMem_arcCCW_swap hz (Plane.mem_arcCCW_rotate.mp hw)

/-- The hub is approached by each actual curved gap, without a limiting
tangent separation hypothesis. -/
theorem zero_mem_closure_curvedPolarGap {r : ℝ} (hr : 0 < r)
    (u w : Ioo (0 : ℝ) r → Plane)
    (hdu : ∀ ρ,Plane.IsDirection (u ρ)) (hdw : ∀ ρ,Plane.IsDirection (w ρ))
    (hne : ∀ ρ,u ρ ≠ w ρ) : (0 : Plane) ∈ closure (curvedPolarGap r u w) := by
  suffices (0 : Plane) ∈ closure (closure (curvedPolarGap r u w)) by simpa only [closure_closure] using this
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  let a := min r ε/2
  have ha : 0 < a := half_pos (lt_min hr hε)
  have har : a < r := (half_lt_self (lt_min hr hε)).trans_le (min_le_left _ _)
  have hae : a < ε := (half_lt_self (lt_min hr hε)).trans_le (min_le_right _ _)
  let ρ : Ioo (0 : ℝ) r := ⟨a,ha,har⟩
  refine ⟨(ρ : ℝ) • u ρ,(curvedPolarGap_boundary_points_mem_closure u w hdu hdw hne ρ).1,?_⟩
  simpa only [dist_zero_left,norm_smul,Real.norm_eq_abs,abs_of_pos ρ.property.1,(hdu ρ).norm,mul_one] using hae

/-- Neither physical boundary trace nor the hub lies inside its open gap. -/
theorem curvedPolarGap_disjoint_boundary {r : ℝ} (u w : Ioo (0 : ℝ) r → Plane)
    (hdu : ∀ ρ,Plane.IsDirection (u ρ)) (hdw : ∀ ρ,Plane.IsDirection (w ρ)) :
    Disjoint (curvedPolarGap r u w) ({0} ∪ curvedPolarBoundaryTrace r u ∪ curvedPolarBoundaryTrace r w) := by
  rw [Set.disjoint_left]
  rintro z ⟨ρ,hρ,hz⟩ ((hz0 | hzu) | hzw)
  · have hz0' : z = 0 := hz0
    rw [hz0',norm_zero] at hρ
    exact ρ.property.1.ne' hρ.symm
  · obtain ⟨σ,hσ⟩ := hzu
    have hnorm := congrArg norm hσ
    have hval : (σ : ℝ) = (ρ : ℝ) := by
      simpa only [norm_smul,Real.norm_eq_abs,abs_of_pos σ.property.1,(hdu σ).norm,mul_one,hρ] using hnorm
    have heq : σ = ρ := Subtype.ext hval
    subst σ
    rw [←hσ] at hz
    exact Plane.left_notMem_arcCCW _ _ ((Plane.smul_mem_arcCCW ρ.property.1).mp hz)
  · obtain ⟨σ,hσ⟩ := hzw
    have hnorm := congrArg norm hσ
    have hval : (σ : ℝ) = (ρ : ℝ) := by
      simpa only [norm_smul,Real.norm_eq_abs,abs_of_pos σ.property.1,(hdw σ).norm,mul_one,hρ] using hnorm
    have heq : σ = ρ := Subtype.ext hval
    subst σ
    rw [←hσ] at hz
    exact Plane.right_notMem_arcCCW _ _ ((Plane.smul_mem_arcCCW ρ.property.1).mp hz)

/-- Exact closure INSIDE the original disk: the gap, hub, and its two
physical adjacent traces, even for tangential branches. -/
theorem curvedPolarGap_closure_inter_ball {r : ℝ} (hr : 0 < r)
    (u w : Ioo (0 : ℝ) r → Plane) (hu : Continuous u) (hw : Continuous w)
    (hdu : ∀ ρ,Plane.IsDirection (u ρ)) (hdw : ∀ ρ,Plane.IsDirection (w ρ))
    (hne : ∀ ρ,u ρ ≠ w ρ) :
    closure (curvedPolarGap r u w) ∩ ball (0 : Plane) r =
      curvedPolarGap r u w ∪ ({0} ∪ curvedPolarBoundaryTrace r u ∪ curvedPolarBoundaryTrace r w) := by
  ext z
  constructor
  · rintro ⟨hzcl,hzb⟩
    by_cases hzq : z ∈ curvedPolarGap r u w
    · exact Or.inl hzq
    right
    by_cases hz0 : z = 0
    · exact Or.inl (Or.inl hz0)
    let ρ : Ioo (0 : ℝ) r := ⟨‖z‖,norm_pos_iff.mpr hz0,by simpa only [mem_ball,dist_zero_right] using hzb⟩
    have hrec : (ρ : ℝ) • Plane.dir z = z := by
      change ‖z‖ • (‖z‖⁻¹ • z) = z
      rw [smul_smul,mul_inv_cancel₀ (norm_ne_zero_iff.mpr hz0),one_smul]
    by_cases hzu : Plane.dir z = u ρ
    · exact Or.inl (Or.inr ⟨ρ,by dsimp only;rw [←hzu];exact hrec⟩)
    by_cases hzw : Plane.dir z = w ρ
    · exact Or.inr ⟨ρ,by dsimp only;rw [←hzw];exact hrec⟩
    have hnot : Plane.dir z ∉ Plane.arcCCW (u ρ) (w ρ) := by
      intro h
      exact hzq ⟨ρ,rfl,(Plane.dir_mem_arcCCW_iff hz0).mp h⟩
    have hrev : z ∈ curvedPolarGap r w u := ⟨ρ,rfl,(Plane.dir_mem_arcCCW_iff hz0).mp
      (Plane.mem_arcCCW_rev_of_notMem (hdu ρ) (hdw ρ) (hne ρ) (Plane.isDirection_dir hz0) hzu hzw hnot)⟩
    exact False.elim (Set.disjoint_left.mp ((curvedPolarGap_reverse_disjoint u w).closure_left
      (isOpen_curvedPolarGap w u hw hu)) hzcl hrev)
  · intro hz
    rcases hz with hzq | ((hz0 | hzu) | hzw)
    · have hzmem := hzq
      obtain ⟨ρ,hρ,_⟩ := hzq
      exact ⟨subset_closure hzmem,by simpa only [mem_ball,dist_zero_right,hρ] using ρ.property.2⟩
    · have hz0' : z = 0 := hz0
      subst z
      exact ⟨zero_mem_closure_curvedPolarGap hr u w hdu hdw hne,mem_ball_self hr⟩
    · obtain ⟨ρ,rfl⟩ := hzu
      refine ⟨(curvedPolarGap_boundary_points_mem_closure u w hdu hdw hne ρ).1,?_⟩
      simpa only [mem_ball,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos ρ.property.1,(hdu ρ).norm,mul_one] using ρ.property.2
    · obtain ⟨ρ,rfl⟩ := hzw
      refine ⟨(curvedPolarGap_boundary_points_mem_closure u w hdu hdw hne ρ).2,?_⟩
      simpa only [mem_ball,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos ρ.property.1,(hdw ρ).norm,mul_one] using ρ.property.2

/-- Exact disk-local frontier: only the hub and the two ORIGINAL adjacent
physical traces. No statement about the outer cutting circle is needed. -/
theorem curvedPolarGap_frontier_inter_ball {r : ℝ} (hr : 0 < r)
    (u w : Ioo (0 : ℝ) r → Plane) (hu : Continuous u) (hw : Continuous w)
    (hdu : ∀ ρ,Plane.IsDirection (u ρ)) (hdw : ∀ ρ,Plane.IsDirection (w ρ))
    (hne : ∀ ρ,u ρ ≠ w ρ) :
    frontier (curvedPolarGap r u w) ∩ ball (0 : Plane) r =
      {0} ∪ curvedPolarBoundaryTrace r u ∪ curvedPolarBoundaryTrace r w := by
  have heq := curvedPolarGap_closure_inter_ball hr u w hu hw hdu hdw hne
  have hd := curvedPolarGap_disjoint_boundary u w hdu hdw
  rw [frontier,(isOpen_curvedPolarGap u w hu hw).interior_eq]
  ext z
  have hz := Set.ext_iff.mp heq z
  have hdis : z ∈ curvedPolarGap r u w → z ∈ ({0} ∪ curvedPolarBoundaryTrace r u ∪ curvedPolarBoundaryTrace r w) → False :=
    fun h1 h2 => Set.disjoint_left.mp hd h1 h2
  simp only [mem_inter_iff,mem_sdiff,mem_union] at hz hdis ⊢
  tauto
end MCWDClassification
