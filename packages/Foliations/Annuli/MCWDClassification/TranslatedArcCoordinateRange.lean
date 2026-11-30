module
public import MCWDClassification.TranslatedArcInjectivity
public import Mathlib.Algebra.Order.Floor.Ring

@[expose] public section
open Set Function
namespace MCWDClassification

/-- The coordinate on the union of translated joining arcs attains every
real value, using its integer and fractional parts. -/
theorem surjOn_translated_arcs_of_affine_coordinate
    {X : Type*} (P : ℤ → Icc (0 : ℝ) 1 → X)
    (q : X → ℝ) (c t : ℝ) (ht : t ≠ 0)
    (hcoord : ∀ n s, q (P n s) = c + ((n : ℝ) + (s : ℝ)) * t) :
    SurjOn q (range (fun v : ℤ × Icc (0 : ℝ) 1 => P v.1 v.2)) univ := by
  intro y _
  let s : Icc (0 : ℝ) 1 := ⟨Int.fract ((y - c) / t),
    Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
  refine ⟨P ⌊(y - c) / t⌋ s, ⟨(⌊(y - c) / t⌋, s), rfl⟩, ?_⟩
  rw [hcoord]
  change c + ((⌊(y - c) / t⌋ : ℝ) + Int.fract ((y - c) / t)) * t = y
  rw [Int.floor_add_fract, div_mul_cancel₀ _ ht]
  ring

/-- The joining-arc coordinate is a bijection from the translated union
to the real line. Topological compatibility and equality with the entire
lifted leaf are separate obligations. -/
theorem bijOn_translated_arcs_of_affine_coordinate
    {X : Type*} (P : ℤ → Icc (0 : ℝ) 1 → X)
    (hjoin : ∀ n, P n ⟨1, by simp⟩ = P (n + 1) ⟨0, by simp⟩)
    (q : X → ℝ) (c t : ℝ) (ht : t ≠ 0)
    (hcoord : ∀ n s, q (P n s) = c + ((n : ℝ) + (s : ℝ)) * t) :
    BijOn q (range (fun v : ℤ × Icc (0 : ℝ) 1 => P v.1 v.2)) univ :=
  ⟨fun _ _ => mem_univ _, injOn_translated_arcs_of_affine_coordinate P hjoin q c t ht hcoord,
    surjOn_translated_arcs_of_affine_coordinate P q c t ht hcoord⟩

end MCWDClassification
