module
public import MCWDClassification.SurfaceBoundaryCircleLocality
public import Mathlib.Analysis.Complex.Norm

@[expose] public section
set_option autoImplicit false
noncomputable section
open Set Function Topology
namespace MCWDClassification

/-- An actual complex open neighbourhood of an imaginary-axis point
contains a symmetric rectangle with that point on its central axis. -/
theorem exists_axis_rectangle_inside_open
    (T : Set ℂ) (hT : IsOpen T) (p : ℂ) (hp : p ∈ T) (hpr : p.re = 0) :
    ∃ a : ℝ, 0 < a ∧ ∃ I : Set ℝ, IsOpen I ∧ p.im ∈ I ∧
      {z : ℂ | -a < z.re ∧ z.re < a ∧ z.im ∈ I} ⊆ T := by
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp (hT.mem_nhds hp)
  let a := r / 3
  have ha : 0 < a := by dsimp [a]; positivity
  let I := Ioo (p.im - a) (p.im + a)
  refine ⟨a,ha,I,isOpen_Ioo,⟨by linarith,by linarith⟩,?_⟩
  intro z hz
  apply hball
  rw [Metric.mem_ball,dist_eq_norm]
  have hre : |(z - p).re| < a := by
    rw [Complex.sub_re,hpr,sub_zero]
    exact abs_lt.mpr ⟨hz.1,hz.2.1⟩
  have him : |(z - p).im| < a := by
    rw [Complex.sub_im]
    apply abs_lt.mpr
    have hi : p.im - a < z.im ∧ z.im < p.im + a := hz.2.2
    exact ⟨by linarith [hi.1],by linarith [hi.2]⟩
  have hn := Complex.norm_le_abs_re_add_abs_im (z - p)
  have haeq : a = r / 3 := rfl
  linarith

/-- Retain the local half-plane and chosen boundary-circle description
while choosing an actual target rectangle. No global collar is assumed. -/
theorem exists_boundary_circle_rectangle
    {X : Type*} [TopologicalSpace X]
    (S C : Set X) (e : OpenPartialHomeomorph X ℂ)
    (hS : ∀ x ∈ e.source, x ∈ S ↔ 0 < (e x).re)
    (hC : ∀ x ∈ e.source, x ∈ frontier S ↔ x ∈ C)
    (p : X) (hp : p ∈ e.source) (hpC : p ∈ C) :
    ∃ a : ℝ, 0 < a ∧ ∃ I : Set ℝ, IsOpen I ∧ (e p).im ∈ I ∧
      {z : ℂ | -a < z.re ∧ z.re < a ∧ z.im ∈ I} ⊆ e.target := by
  have hpf : p ∈ frontier S := (hC p hp).mpr hpC
  have hpr : (e p).re = 0 :=
    (closure_frontier_of_local_right_halfplane e S hS p hp).2.mp hpf
  exact exists_axis_rectangle_inside_open e.target e.open_target (e p) (e.map_source hp) hpr

end MCWDClassification
#print axioms MCWDClassification.exists_axis_rectangle_inside_open
#print axioms MCWDClassification.exists_boundary_circle_rectangle
