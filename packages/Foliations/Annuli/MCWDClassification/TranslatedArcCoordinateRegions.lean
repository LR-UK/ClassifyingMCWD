module
public import MCWDClassification.TranslatedArcWholeLeaf

@[expose] public section
open Set Function
namespace MCWDClassification

/-- Transport one injective coordinate neighbourhood containing an arc
and its next translate to every adjacent pair of integer translates. -/
theorem translated_arc_coordinate_regions
    {X : Type*} [TopologicalSpace X]
    (e : ℤ → X ≃ₜ X) (hsucc : ∀ n x, e (n + 1) x = e n (e 1 x))
    (β : Icc (0 : ℝ) 1 → X) (q : X → ℂ) (t : ℝ)
    (hshift : ∀ n x, q (e n x) = q x + ((n : ℝ) * t : ℝ))
    (U : Set X) (hU : IsOpen U) (hi : InjOn q U)
    (hβU : ∀ s, β s ∈ U) (heβU : ∀ s, e 1 (β s) ∈ U) :
    ∀ n, ∃ V : Set X, IsOpen V ∧ InjOn q V ∧
      (∀ s, e n (β s) ∈ V) ∧ (∀ s, e (n + 1) (β s) ∈ V) := by
  intro n
  refine ⟨e n '' U, (e n).isOpenMap U hU, ?_, ?_, ?_⟩
  · rintro x ⟨a, ha, rfl⟩ y ⟨b, hb, rfl⟩ heq
    rw [hshift, hshift] at heq
    exact congrArg (e n) (hi ha hb (add_right_cancel heq))
  · intro s; exact mem_image_of_mem (e n) (hβU s)
  · intro s
    rw [hsucc]
    exact mem_image_of_mem (e n) (heβU s)

/-- A single common coordinate neighbourhood and the deck translation law
already give bijectivity of the real coordinate on the entire lifted leaf.
Global injectivity is derived through translated arcs. -/
theorem deck_translated_arc_whole_leaf_bijective
    {X : Type*} [TopologicalSpace X] [T2Space X]
    (e : ℤ → X ≃ₜ X) (hzero : ∀ x, e 0 x = x)
    (hsucc : ∀ n x, e (n + 1) x = e n (e 1 x))
    (β : Icc (0 : ℝ) 1 → X) (hβ : Continuous β)
    (hend : β ⟨1, by simp⟩ = e 1 (β ⟨0, by simp⟩))
    (q : X → ℂ) (hq : Continuous q) (c : ℂ) (t : ℝ) (ht : t ≠ 0)
    (hcoord : ∀ s, q (β s) = c + ((s : ℝ) * t : ℝ))
    (hshift : ∀ n x, q (e n x) = q x + ((n : ℝ) * t : ℝ))
    (U : Set X) (hU : IsOpen U) (hi : InjOn q U)
    (hβU : ∀ s, β s ∈ U) (heβU : ∀ s, e 1 (β s) ∈ U) :
    BijOn (fun x => (q x).re)
      (levelComponent (fun x => (q x).im) (β ⟨0, by simp⟩)) univ := by
  have hjoin : ∀ n, e n (β ⟨1, by simp⟩) = e (n + 1) (β ⟨0, by simp⟩) := by
    intro n
    rw [hend, hsucc]
  have hc : ∀ n s, q (e n (β s)) = c + (((n : ℝ) + (s : ℝ)) * t : ℝ) := by
    intro n s
    rw [hshift, hcoord]
    push_cast
    ring
  have h := bijOn_real_coordinate_whole_translated_leaf (fun n s => e n (β s))
    (fun n => (e n).continuous.comp hβ) hjoin q hq c t ht hc
    (translated_arc_coordinate_regions e hsucc β q t hshift U hU hi hβU heβU)
  simpa only [hzero] using h

end MCWDClassification
