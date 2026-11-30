module
public import MCWDClassification.NormalizedContractingFoliations

@[expose] public section
open Set Function AreaDeficit.Surfaces
open scoped Manifold
noncomputable section
namespace MCWDClassification
variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
  [IsManifold 𝓘(ℂ) 1 M]

/-- The normalized harmonic orbit-level criterion determines the same
connected lifted leaves as any full translation coordinate. -/
theorem normalized_lifted_levelComponent_eq_coordinate
    (p : DiscCover M) (H : ClosedSubgroup DiscAut)
    (G : unitDisc → unitDisc) (ψ : unitDisc → ℂ) (u : M → ℝ)
    (hi : Injective ψ)
    (ht : ∀ γ : H, ∃ t : ℝ, ∀ a, ψ (γ.val.val a) = ψ a + (t : ℂ))
    (hf : ∀ t : ℝ, ∃ γ : H, ∀ a, ψ (γ.val.val a) = ψ a + (t : ℂ))
    (hu : ∀ a b, u (p.projection a) = u (p.projection b) ↔
      ∃ γ : H, γ.val.val (G a) = G b) (a : unitDisc) :
    levelComponent (u ∘ p.projection) a =
      levelComponent (fun b => (ψ (G b)).im) a := by
  apply levelComponent_eq_of_same_levels
  intro b c
  exact (hu b c).trans
    (imaginary_eq_iff_translation_orbit H ψ hi ht hf (G b) (G c)).symm

/-- On the surfaces themselves, normalization preserves the connected
leaves of the descended translation coordinate. This compares whole
connected components, not just equality of pointwise level values. -/
theorem normalized_surface_levelComponent_eq_coordinate
    (p : DiscCover M) (H : ClosedSubgroup DiscAut)
    (G : unitDisc → unitDisc) (ψ : unitDisc → ℂ) (u v : M → ℝ)
    (hi : Injective ψ)
    (ht : ∀ γ : H, ∃ t : ℝ, ∀ a, ψ (γ.val.val a) = ψ a + (t : ℂ))
    (hf : ∀ t : ℝ, ∃ γ : H, ∀ a, ψ (γ.val.val a) = ψ a + (t : ℂ))
    (hu : ∀ a b, u (p.projection a) = u (p.projection b) ↔
      ∃ γ : H, γ.val.val (G a) = G b)
    (hv : ∀ a, v (p.projection a) = (ψ (G a)).im) (x : M) :
    levelComponent u x = levelComponent v x := by
  apply levelComponent_eq_of_same_levels
  intro y z
  obtain ⟨a, rfl⟩ := p.surjective y
  obtain ⟨b, rfl⟩ := p.surjective z
  rw [hv a, hv b]
  exact (hu a b).trans
    (imaginary_eq_iff_translation_orbit H ψ hi ht hf (G a) (G b)).symm

end MCWDClassification
