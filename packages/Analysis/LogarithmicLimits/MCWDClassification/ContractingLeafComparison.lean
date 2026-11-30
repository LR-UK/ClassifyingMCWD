module
public import MCWDClassification.TranslationCoordinateComparison
public import MCWDClassification.LevelComponents

@[expose] public section
open Set Function AreaDeficit.Surfaces
noncomputable section
namespace MCWDClassification

/-- A homeomorphism preserving the level equivalence relation transports
connected level components, even if the levels themselves are disconnected. -/
theorem image_levelComponent_of_level_relation
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (u : X → ℝ) (v : Y → ℝ) (e : X ≃ₜ Y)
    (h : ∀ x y, u x = u y ↔ v (e x) = v (e y)) (x : X) :
    e '' levelComponent u x = levelComponent v (e x) := by
  have hc : levelComponent u x = levelComponent (v ∘ e) x := by
    unfold levelComponent
    congr 1
    ext y
    exact h y x
  rw [hc]
  exact image_levelComponent_homeomorph (v ∘ e) v e (fun _ => rfl) x

/-- Compatible projections identify the transported connected leaves. -/
theorem projected_levelComponent_eq_of_level_relation
    {M : Type*} (p q : unitDisc → M) (e : unitDisc ≃ₜ unitDisc)
    (hp : ∀ a, q (e a) = p a) (u v : unitDisc → ℝ)
    (h : ∀ a b, u a = u b ↔ v (e a) = v (e b)) (a : unitDisc) :
    p '' levelComponent u a = q '' levelComponent v (e a) := by
  rw [← image_levelComponent_of_level_relation u v e h a, image_image]
  congr 1
  funext b
  exact (hp b).symm

/-- Equality of projected contracting-coordinate leaves from the actual
limit-map and limit-group comparison identities. -/
theorem projected_contracting_leaves_eq_of_limit_comparison
    {M : Type*} (p q : unitDisc → M) (e E : DiscAut)
    (hp : ∀ a, q (e.val a) = p a)
    (G H : unitDisc → unitDisc) (hlim : ∀ a, E.val (G a) = H (e.val a))
    (A B : ClosedSubgroup DiscAut)
    (hc : A.toSubgroup.map (MulAut.conj E).toMonoidHom = B.toSubgroup)
    (φ ψ : unitDisc → ℂ) (hφinj : Injective φ) (hψinj : Injective ψ)
    (hφtrans : ∀ γ : A, ∃ t : ℝ, ∀ x, φ (γ.val.val x) = φ x + (t : ℂ))
    (hφfull : ∀ t : ℝ, ∃ γ : A, ∀ x, φ (γ.val.val x) = φ x + (t : ℂ))
    (hψtrans : ∀ γ : B, ∃ t : ℝ, ∀ x, ψ (γ.val.val x) = ψ x + (t : ℂ))
    (hψfull : ∀ t : ℝ, ∃ γ : B, ∀ x, ψ (γ.val.val x) = ψ x + (t : ℂ))
    (a : unitDisc) :
    p '' levelComponent (fun b => (φ (G b)).im) a =
      q '' levelComponent (fun b => (ψ (H b)).im) (e.val a) := by
  apply projected_levelComponent_eq_of_level_relation p q e.val hp
    (fun b => (φ (G b)).im) (fun b => (ψ (H b)).im)
  intro x y
  have h := translation_coordinate_levels_under_conjugacy A B E hc φ ψ
    hφinj hψinj hφtrans hφfull hψtrans hψfull (G x) (G y)
  simpa only [hlim] using h

end MCWDClassification
