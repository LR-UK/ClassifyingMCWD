module
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic

@[expose] public section
open Set Function
namespace MCWDClassification

/-- Integer translates of a joining arc carry an injective real coordinate.
The coordinate advances by the same nonzero amount on each arc; adjacent
closed arcs agree at their shared endpoint. -/
theorem injOn_translated_arcs_of_affine_coordinate
    {X : Type*} (P : ℤ → Icc (0 : ℝ) 1 → X)
    (hjoin : ∀ n, P n ⟨1, by simp⟩ = P (n + 1) ⟨0, by simp⟩)
    (q : X → ℝ) (c t : ℝ) (ht : t ≠ 0)
    (hcoord : ∀ n s, q (P n s) = c + ((n : ℝ) + (s : ℝ)) * t) :
    InjOn q (range (fun v : ℤ × Icc (0 : ℝ) 1 => P v.1 v.2)) := by
  rintro x ⟨⟨n, s⟩, rfl⟩ y ⟨⟨m, r⟩, rfl⟩ heq
  have hmul : ((n : ℝ) + (s : ℝ)) * t = ((m : ℝ) + (r : ℝ)) * t := by
    rw [hcoord, hcoord] at heq
    linarith
  have hsum : (n : ℝ) + (s : ℝ) = (m : ℝ) + (r : ℝ) := mul_right_cancel₀ ht hmul
  have hnm : n ≤ m + 1 := by
    have : (n : ℝ) ≤ (m : ℝ) + 1 := by linarith [s.property.1, r.property.2]
    exact_mod_cast this
  have hmn : m ≤ n + 1 := by
    have : (m : ℝ) ≤ (n : ℝ) + 1 := by linarith [r.property.1, s.property.2]
    exact_mod_cast this
  have hcases : n = m ∨ n + 1 = m ∨ m + 1 = n := by omega
  rcases hcases with h | h | h
  · subst m
    have hs : s = r := Subtype.ext (by linarith)
    rw [hs]
  · subst m
    have hs : s = ⟨1, by simp⟩ := Subtype.ext (by push_cast at hsum; linarith [s.property.2, r.property.1])
    have hr : r = ⟨0, by simp⟩ := Subtype.ext (by push_cast at hsum; linarith [s.property.2, r.property.1])
    rw [hs, hr]
    exact hjoin n
  · subst n
    have hs : s = ⟨0, by simp⟩ := Subtype.ext (by push_cast at hsum; linarith [r.property.2, s.property.1])
    have hr : r = ⟨1, by simp⟩ := Subtype.ext (by push_cast at hsum; linarith [r.property.2, s.property.1])
    rw [hs, hr]
    exact (hjoin m).symm

/-- Deck-action form: the endpoint relation and affine coordinate on the
original arc imply injectivity on the union of all its integer translates. -/
theorem injOn_deck_translated_arc_coordinate
    {Γ X : Type*} [Group Γ] [MulAction Γ X]
    (e : Γ) (β : Icc (0 : ℝ) 1 → X)
    (hjoin : β ⟨1, by simp⟩ = e • β ⟨0, by simp⟩)
    (q : X → ℝ) (c t : ℝ) (ht : t ≠ 0)
    (hcoord : ∀ s, q (β s) = c + (s : ℝ) * t)
    (hshift : ∀ (n : ℤ) x, q ((e ^ n) • x) = q x + (n : ℝ) * t) :
    InjOn q (range (fun v : ℤ × Icc (0 : ℝ) 1 => (e ^ v.1) • β v.2)) := by
  refine injOn_translated_arcs_of_affine_coordinate
    (fun n s => (e ^ n) • β s) ?_ q c t ht ?_
  · intro n
    rw [hjoin, zpow_add, zpow_one, mul_smul]
  · intro n s
    rw [hshift, hcoord]
    ring

end MCWDClassification
