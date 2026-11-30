module
public import Schoenflies.SkeletonSectors
@[expose] public section
noncomputable section
open Set Function Metric
namespace MCWDClassification

/-- The direction of an ACTUAL point from a hub, in the fixed oriented
Euclidean coordinates. This is not its curve's limiting tangent. -/
def physicalCircleExitDirection (p z : ℂ) : Schoenflies.Plane :=
  Schoenflies.Plane.dir (Complex.orthonormalBasisOneI.repr (z-p))

/-- Normalizing actual points of one positive-radius circle loses no labels. -/
theorem physicalCircleExitDirection_injOn_sphere (p : ℂ) {r : ℝ} (hr : 0 < r) :
    InjOn (physicalCircleExitDirection p) (sphere p r) := by
  intro z hz w hw h
  have hzN : ‖z-p‖ = r := by simpa only [mem_sphere,dist_eq_norm] using hz
  have hwN : ‖w-p‖ = r := by simpa only [mem_sphere,dist_eq_norm] using hw
  have hh : r⁻¹ • Complex.orthonormalBasisOneI.repr (z-p) =
      r⁻¹ • Complex.orthonormalBasisOneI.repr (w-p) := by
    simpa only [physicalCircleExitDirection,Schoenflies.Plane.dir,
      LinearIsometryEquiv.norm_map,hzN,hwN] using h
  have he : Complex.orthonormalBasisOneI.repr (z-p) = Complex.orthonormalBasisOneI.repr (w-p) := by
    simpa only [smul_smul,mul_inv_cancel₀ hr.ne',one_smul] using congrArg (fun x : Schoenflies.Plane => r • x) hh
  exact sub_left_inj.mp (Complex.orthonormalBasisOneI.repr.injective he)

/-- Every free point of the ACTUAL exit circle lies in a unique cyclic gap
between two original branch labels. Consecutiveness is derived from the
existing determinant-based cyclic order, with no distinct-tangent premise. -/
theorem finite_sphere_exits_unique_cyclic_gap
    {ι : Type*} [Fintype ι] (ξ : ι → ℂ) (p : ℂ) {r : ℝ} (hr : 0 < r)
    (hξ : ∀ i,ξ i ∈ sphere p r) (hinj : Injective ξ)
    (h2 : ∃ i j : ι,i ≠ j) {z : ℂ}
    (hz : z ∈ sphere p r) (hzfree : z ∉ range ξ) :
    ∃! ij : ι × ι,
      Schoenflies.Plane.IsSectorPair (range (fun i => physicalCircleExitDirection p (ξ i)))
        (physicalCircleExitDirection p (ξ ij.1)) (physicalCircleExitDirection p (ξ ij.2)) ∧
      Complex.orthonormalBasisOneI.repr (z-p) ∈ Schoenflies.Plane.arcCCW
        (physicalCircleExitDirection p (ξ ij.1)) (physicalCircleExitDirection p (ξ ij.2)) := by
  let d := fun i => physicalCircleExitDirection p (ξ i)
  let D := range d
  have hdi : Injective d := fun i j h => hinj
    (physicalCircleExitDirection_injOn_sphere p hr (hξ i) (hξ j) h)
  have hnorm (w : ℂ) (hw : w ∈ sphere p r) :
      Complex.orthonormalBasisOneI.repr (w-p) ≠ 0 := by
    have hn : ‖w-p‖ = r := by simpa only [mem_sphere,dist_eq_norm] using hw
    intro hh
    have hn0 := congrArg norm hh
    simp only [LinearIsometryEquiv.norm_map,norm_zero,hn] at hn0
    exact hr.ne' hn0
  have hdir : ∀ v ∈ D,Schoenflies.Plane.IsDirection v := by
    rintro v ⟨i,rfl⟩
    exact Schoenflies.Plane.isDirection_dir (hnorm (ξ i) (hξ i))
  have hD2 : ∃ a ∈ D,∃ b ∈ D,a ≠ b := by
    obtain ⟨i,j,hij⟩ := h2
    exact ⟨d i,mem_range_self i,d j,mem_range_self j,hdi.ne hij⟩
  have hfree : Schoenflies.Plane.dir (Complex.orthonormalBasisOneI.repr (z-p)) ∉ D := by
    rintro ⟨i,hi⟩
    have he : ξ i = z := physicalCircleExitDirection_injOn_sphere p hr (hξ i) hz hi
    exact hzfree ⟨i,he⟩
  obtain ⟨v,w,hpair,hzw⟩ := Schoenflies.Plane.exists_isSectorPair
    (Set.finite_range d) hdir hD2 (hnorm z hz) hfree
  obtain ⟨i,hi⟩ := hpair.1
  obtain ⟨j,hj⟩ := hpair.2.1
  subst v
  subst w
  refine ⟨(i,j),⟨hpair,hzw⟩,?_⟩
  intro ij hij
  obtain ⟨he1,he2⟩ := Schoenflies.Plane.IsSectorPair.unique hdir hij.1 hpair hij.2 hzw
  exact Prod.ext (hdi he1) (hdi he2)

/-- The cyclic gaps form a finite label-indexed partition of the free exit
circle. This is a partition on the circle only, not a claim that the curved
star's disk complement has already been straightened. -/
theorem finite_sphere_exit_cyclic_partition
    {ι : Type*} [Fintype ι] (ξ : ι → ℂ) (p : ℂ) {r : ℝ} (hr : 0 < r)
    (hξ : ∀ i,ξ i ∈ sphere p r) (hinj : Injective ξ) (h2 : ∃ i j : ι,i ≠ j) :
    let P := {ij : ι × ι | Schoenflies.Plane.IsSectorPair
      (range (fun i => physicalCircleExitDirection p (ξ i)))
      (physicalCircleExitDirection p (ξ ij.1)) (physicalCircleExitDirection p (ξ ij.2))}
    P.Finite ∧ (∀ ij ∈ P,ij.1 ≠ ij.2) ∧
    ∀ z ∈ sphere p r,z ∉ range ξ ↔ ∃! ij : ι × ι,ij ∈ P ∧
      Complex.orthonormalBasisOneI.repr (z-p) ∈ Schoenflies.Plane.arcCCW
        (physicalCircleExitDirection p (ξ ij.1)) (physicalCircleExitDirection p (ξ ij.2)) := by
  dsimp only
  refine ⟨Set.toFinite _,?_,?_⟩
  · intro ij hij heq
    exact hij.2.2.1 (congrArg (fun i => physicalCircleExitDirection p (ξ i)) heq)
  · intro z hz
    constructor
    · exact finite_sphere_exits_unique_cyclic_gap ξ p hr hξ hinj h2 hz
    · rintro ⟨ij,hij,_⟩ ⟨k,rfl⟩
      have hn : Complex.orthonormalBasisOneI.repr (ξ k-p) ≠ 0 := by
        have hn : ‖ξ k-p‖ = r := by simpa only [mem_sphere,dist_eq_norm] using hξ k
        intro hh
        have hn0 := congrArg norm hh
        simp only [LinearIsometryEquiv.norm_map,norm_zero,hn] at hn0
        exact hr.ne' hn0
      exact hij.1.2.2.2 _ (mem_range_self k)
        ((Schoenflies.Plane.dir_mem_arcCCW_iff hn).mpr hij.2)
end MCWDClassification
