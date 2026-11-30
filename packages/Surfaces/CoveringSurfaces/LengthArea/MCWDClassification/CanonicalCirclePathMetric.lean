module
public import MCWDClassification.CircleArcCCWExactClosedPath
public import MCWDClassification.CircularJoinSphericalVariation
@[expose] public section
noncomputable section
open Set Function Metric Schoenflies
open scoped ENNReal
namespace MCWDClassification

/-- The original Mathlib circle path, placed on a literal physical circle,
has the spherical metric budget for at most one full turn. -/
theorem circle_path_physical_spherical_variation (p : ℂ) {ρ : ℝ} (hρ : 0 < ρ)
    (x y : Circle) :
    eVariationOn (fun t => NoWanderingDomains.stereoEmbed
      ((p+(ρ : ℂ)*(Circle.path x y t : ℂ) : ℂ) : OnePoint ℂ)) univ ≤
      ENNReal.ofReal (4*Real.pi*ρ) := by
  let α := (x : ℂ).arg
  let β := Circle.angleDiff x y + α
  have hwidth : |β-α| ≤ 2*Real.pi := by
    change |Circle.angleDiff x y + α-α| ≤ _
    rw [add_sub_cancel_right,abs_of_nonneg (Circle.angleDiff_nonneg x y)]
    exact (Circle.angleDiff_lt_two_pi x y).le
  obtain ⟨q,hq,_,hvar⟩ := circle_angular_join_spherical_variation p hρ α β hwidth
  have heq (t : unitInterval) : p+(ρ : ℂ)*(Circle.path x y t : ℂ) = q t := by
    rw [hq t,Circle.path_apply,Circle.coe_exp]
    unfold circleMap
    congr 3
    apply congrArg (fun v : ℝ => (v : ℂ)*Complex.I)
    rw [Path.segment_apply,AffineMap.lineMap_apply_ring]
    change ((1-(t : ℝ))*α+(t : ℝ)*(Circle.angleDiff x y+α) : ℝ) = α+(β-α)*(t : ℝ)
    dsimp only [β]
    ring
  simpa only [heq] using hvar

/-- Reversing that same path preserves the metric budget; no derivative
of an arbitrary topological reparametrization is used. -/
theorem circle_path_reverse_physical_spherical_variation (p : ℂ) {ρ : ℝ} (hρ : 0 < ρ)
    (x y : Circle) :
    eVariationOn (fun t => NoWanderingDomains.stereoEmbed
      ((p+(ρ : ℂ)*((Circle.path x y).symm t : ℂ) : ℂ) : OnePoint ℂ)) univ ≤
      ENNReal.ofReal (4*Real.pi*ρ) := by
  exact (eVariationOn.comp_le_of_antitoneOn
    (fun t => NoWanderingDomains.stereoEmbed ((p+(ρ : ℂ)*(Circle.path x y t : ℂ) : ℂ) : OnePoint ℂ))
    unitInterval.symm (unitInterval.strictAnti_symm.antitone.antitoneOn univ) (mapsTo_univ _ _)).trans
    (circle_path_physical_spherical_variation p hρ x y)
end MCWDClassification


