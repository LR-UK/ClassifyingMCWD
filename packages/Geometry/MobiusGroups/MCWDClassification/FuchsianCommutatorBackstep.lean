module
public import MCWDClassification.CommutingConjugates
public import Mathlib.GroupTheory.FreeGroup.Basic

@[expose] public section
open Set
noncomputable section
namespace MCWDClassification

/-- In a torsion-free discrete disc group, commutation with a conjugate
already implies commutation with the conjugating element. -/
theorem fuchsian_commute_of_commuting_conjugate
    (H : ClosedSubgroup DiscAut) (hH : IsTorsionFreeFuchsian H)
    (e r : H) (hc : Commute e.val (r.val⁻¹ * e.val * r.val)) :
    Commute e.val r.val := by
  by_cases he : e.val = 1
  · rw [he]; exact Commute.one_left _
  let f : Bool → DiscAut := fun b => if b then r.val else e.val
  let ρ : FreeGroup Bool →* DiscAut := FreeGroup.lift f
  have hrange : ρ.range ≤ H.toSubgroup := by
    apply FreeGroup.range_lift_le
    rintro _ ⟨b, rfl⟩
    cases b <;> simp only [f, Bool.false_eq_true, ↓reduceIte] <;>
      first | exact e.property | exact r.property
  have hw : ρ (FreeGroup.of false) ≠ 1 := by simpa [ρ, f] using he
  have hgen := FreeGroup.closure_range_of Bool
  have hconj : ∀ a ∈ Set.range (FreeGroup.of : Bool → FreeGroup Bool),
      Commute (ρ (FreeGroup.of false)) ((ρ a)⁻¹ * ρ (FreeGroup.of false) * ρ a) := by
    rintro _ ⟨b, rfl⟩
    cases b
    · simp [ρ, f, Commute.refl]
    · simpa [ρ, f] using hc
  have h := fuchsian_representation_commute_of_generator_conjugates
    _ hgen H hH ρ hrange (FreeGroup.of false) hw hconj
  simpa [ρ, f] using h (FreeGroup.of false) (FreeGroup.of true)

/-- The backwards step for an iterated commutator chain in a Fuchsian group. -/
theorem fuchsian_commute_of_commuting_commutator
    (H : ClosedSubgroup DiscAut) (hH : IsTorsionFreeFuchsian H)
    (e r : H) (hc : Commute e.val (e.val * r.val * e.val⁻¹ * r.val⁻¹)) :
    Commute e.val r.val := by
  have hx := hc.inv_right.mul_right (Commute.refl e.val)
  have hid : (e.val * r.val * e.val⁻¹ * r.val⁻¹)⁻¹ * e.val =
      r.val * e.val * r.val⁻¹ := by group
  rw [hid] at hx
  have h := fuchsian_commute_of_commuting_conjugate H hH e r⁻¹
    (by simpa using hx)
  simpa using h.inv_right

/-- Termination of a fixed-left commutator chain forces its initial pair to commute. -/
theorem fuchsian_commute_of_commutator_chain_terminates
    (H : ClosedSubgroup DiscAut) (hH : IsTorsionFreeFuchsian H)
    (e : H) (c : ℕ → H)
    (hstep : ∀ n, c (n + 1) = e * c n * e⁻¹ * (c n)⁻¹)
    (N : ℕ) (hN : c N = 1) : Commute e.val (c 0).val := by
  have hback : ∀ n, Commute e.val (c n).val → Commute e.val (c 0).val := by
    intro n
    induction n with
    | zero => exact fun h => h
    | succ n ih =>
      intro h
      apply ih
      apply fuchsian_commute_of_commuting_commutator H hH e (c n)
      simpa [hstep n] using h
  apply hback N
  rw [hN]
  exact Commute.one_right _

end MCWDClassification
