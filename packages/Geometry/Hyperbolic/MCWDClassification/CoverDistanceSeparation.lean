module
public import MCWDClassification.DeckGeometry
public import MCWDClassification.DiscDistanceBounds

@[expose] public section
open Set Function Metric
open scoped Manifold
noncomputable section
namespace MCWDClassification
open AreaDeficit.Surfaces

variable {M : Type*} [TopologicalSpace M] [T1Space M] [ChartedSpace ℂ M]
  [IsManifold 𝓘(ℂ) 1 M]

/-- Distinct points have positive quotient hyperbolic distance. A closed
fibre misses a neighbourhood of the fixed first lift; the disc-distance
lower bound then gives a positive lower bound for every competing lift. -/
theorem coverDistance_pos_of_ne (p : DiscCover M) {x y : M} (hxy : x ≠ y) :
    0 < coverDistance p x y := by
  obtain ⟨a, rfl⟩ := p.surjective x
  have hO : IsOpen (p.projection ⁻¹' ({y}ᶜ)) :=
    isClosed_singleton.isOpen_compl.preimage p.holomorphic.continuous
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hO a hxy
  have hsep (b : unitDisc) (hb : p.projection b = y) : ε ≤ ‖(a : ℂ) - (b : ℂ)‖ := by
    have hd : ε ≤ dist b a := le_of_not_gt (fun h => (hball (mem_ball.mpr h)) hb)
    simpa only [Subtype.dist_eq, dist_eq_norm, norm_sub_rev] using hd
  have hpositive : 0 < 2 * Real.arsinh ε :=
    mul_pos (by norm_num) (Real.arsinh_pos_iff.mpr hε)
  apply hpositive.trans_le
  rw [coverDistance_eq_fixed_lift_inf]
  obtain ⟨b₀, hb₀⟩ := p.surjective y
  apply le_csInf (s := {r : ℝ | ∃ b : unitDisc, p.projection b = y ∧
    r = RiemannDynamics.hyperbolicDistDisk (a : ℂ) (b : ℂ)}) ⟨_, b₀, hb₀, rfl⟩
  rintro r ⟨b, hb, rfl⟩
  exact (mul_le_mul_of_nonneg_left (Real.arsinh_le_arsinh.mpr (hsep b hb))
    (by norm_num : (0 : ℝ) ≤ 2)).trans
      (two_arsinh_norm_sub_le_disc_distance a.property b.property)

@[simp] theorem coverDistance_eq_zero_iff (p : DiscCover M) (x y : M) :
    coverDistance p x y = 0 ↔ x = y := by
  constructor
  · intro h
    by_contra hxy
    have hp := coverDistance_pos_of_ne p hxy
    rw [h] at hp
    exact lt_irrefl _ hp
  · rintro rfl
    exact coverDistance_self p x

end MCWDClassification
