module
public import MCWDClassification.ConnectedLeafLevelRelations
public import MCWDClassification.ProjectedCoordinateFoliations

@[expose] public section
open Set Function AreaDeficit.Surfaces
open scoped Manifold
noncomputable section
namespace MCWDClassification

/-- A change of parameter and a nonzero real-affine coordinate change
carry whole connected level components onto one another. -/
theorem image_levelComponent_homeomorph_of_affine
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (u : X → ℝ) (v : Y → ℝ) (e : X ≃ₜ Y)
    (a b : ℝ) (ha : a ≠ 0) (h : ∀ x, v (e x) = a * u x + b) (x : X) :
    e '' levelComponent u x = levelComponent v (e x) := by
  rw [levelComponent_eq_of_nonzero_affine u (v ∘ e) a b ha h x]
  exact image_levelComponent_homeomorph (v ∘ e) v e (fun _ => rfl) x

/-- Compatible covering changes and affine scalar changes leave the
projected leaf unchanged. The conjugacy assumptions are explicit. -/
theorem projected_levelComponent_eq_of_affine_cover_change
    {M : Type*} (p r : unitDisc → M) (e : unitDisc ≃ₜ unitDisc)
    (hp : ∀ x, r (e x) = p x) (u v : unitDisc → ℝ)
    (a b : ℝ) (ha : a ≠ 0) (h : ∀ x, v (e x) = a * u x + b) (x : unitDisc) :
    p '' levelComponent u x = r '' levelComponent v (e x) := by
  rw [← image_levelComponent_homeomorph_of_affine u v e a b ha h x, image_image]
  congr 1
  funext y
  exact (hp y).symm

/-- Real nonzero scaling and complex translation preserve both projected
coordinate families under a compatible change of covering. This is the
coordinate-invariance ingredient, not yet comparison of preferred lifts. -/
theorem projected_coordinate_leaves_eq_of_affine_cover_change
    {M : Type*} (p r : unitDisc → M) (e : unitDisc ≃ₜ unitDisc)
    (hp : ∀ x, r (e x) = p x) (q s : unitDisc → ℂ)
    (a : ℝ) (b : ℂ) (ha : a ≠ 0)
    (h : ∀ x, s (e x) = (a : ℂ) * q x + b) (x : unitDisc) :
    (p '' levelComponent (fun y => (q y).im) x =
      r '' levelComponent (fun y => (s y).im) (e x)) ∧
    (p '' levelComponent (fun y => (q y).re) x =
      r '' levelComponent (fun y => (s y).re) (e x)) := by
  constructor
  · apply projected_levelComponent_eq_of_affine_cover_change p r e hp
      (fun y => (q y).im) (fun y => (s y).im) a b.im ha
    intro y
    simp [h y, Complex.mul_im]
  · apply projected_levelComponent_eq_of_affine_cover_change p r e hp
      (fun y => (q y).re) (fun y => (s y).re) a b.re ha
    intro y
    simp [h y, Complex.mul_re]

end MCWDClassification
