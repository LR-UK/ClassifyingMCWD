module
public import MCWDClassification.SingularAnalyticFoliations

@[expose] public section
open Set Function Filter AreaDeficit.Surfaces
open scoped Topology Manifold
noncomputable section
namespace MCWDClassification

/-- The horizontal pullback foliation of a nonconstant holomorphic disc
potential. Critical points are allowed by the local germ definition. -/
theorem exists_disc_imaginary_level_foliation
    (q : unitDisc → ℂ) (hq : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) q)
    (hn : ¬ ∃ c : ℂ, ∀ x, q x = c) :
    ∃ C : SingularAnalyticFoliation unitDisc,
      ∀ x, C.leaf x = levelComponent (fun y => (q y).im) x := by
  refine ⟨levelComponentFoliation (fun y => (q y).im) ?_, fun _ => rfl⟩
  intro x
  exact ⟨univ, q, isOpen_univ, mem_univ x, hq.mdifferentiableOn,
    (fun y _ => disc_holomorphic_not_eventually_constant q hq hn y),
    (fun _ _ => rfl)⟩

/-- Both coordinate pullbacks in the foliation construction. Multiplication
by I turns vertical coordinate levels into horizontal levels, so the same
analytic singular-foliation construction applies to the perpendicular family.
This is an upstairs construction, not yet covering descent. -/
theorem exists_disc_coordinate_foliations
    (q : unitDisc → ℂ) (hq : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) q)
    (hn : ¬ ∃ c : ℂ, ∀ x, q x = c) :
    ∃ C L : SingularAnalyticFoliation unitDisc,
      (∀ x, C.leaf x = levelComponent (fun y => (q y).im) x) ∧
      (∀ x, L.leaf x = levelComponent (fun y => (q y).re) x) := by
  obtain ⟨C, hC⟩ := exists_disc_imaginary_level_foliation q hq hn
  have hrot : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (fun x => Complex.I * q x) :=
    ((show Differentiable ℂ (fun z : ℂ => Complex.I * z) from differentiable_id.const_mul Complex.I).mdifferentiable).comp hq
  have hnrot : ¬ ∃ c : ℂ, ∀ x, Complex.I * q x = c := by
    rintro ⟨c, hc⟩
    apply hn
    refine ⟨-Complex.I * c, ?_⟩
    intro x
    rw [← hc x]
    simp [← mul_assoc]
  obtain ⟨L, hL⟩ := exists_disc_imaginary_level_foliation
    (fun x => Complex.I * q x) hrot hnrot
  refine ⟨C, L, hC, ?_⟩
  intro x
  simpa [Complex.mul_im] using hL x

/-- Additive changes of a scalar coordinate preserve its leaf partition. -/
theorem image_levelComponent_additive_homeomorph
    {X : Type*} [TopologicalSpace X] (u : X → ℝ) (e : X ≃ₜ X)
    (t : ℝ) (he : ∀ x, u (e x) = u x + t) (x : X) :
    e '' levelComponent u x = levelComponent u (e x) := by
  have h := image_levelComponent_homeomorph u (fun y => u y - t) e
    (fun y => by rw [he y]; ring) x
  simpa only [levelComponent, sub_left_inj] using h

/-- A real translation in a holomorphic coordinate preserves both families
of connected coordinate leaves. This is the invariance step used for deck
transformations after equivariance of the limit map. -/
theorem image_coordinate_leaves_of_translation
    (q : unitDisc → ℂ) (e : unitDisc ≃ₜ unitDisc) (t : ℝ)
    (he : ∀ x, q (e x) = q x + (t : ℂ)) (x : unitDisc) :
    (e '' levelComponent (fun y => (q y).im) x =
      levelComponent (fun y => (q y).im) (e x)) ∧
    (e '' levelComponent (fun y => (q y).re) x =
      levelComponent (fun y => (q y).re) (e x)) := by
  constructor
  · apply image_levelComponent_additive_homeomorph _ e 0
    intro y
    simp [he y]
  · apply image_levelComponent_additive_homeomorph _ e t
    intro y
    simp [he y]
end MCWDClassification
