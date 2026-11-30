module
public import MCWDClassification.TranslatedArcLocalCoverage

@[expose] public section
open Set Function
namespace MCWDClassification

/-- Adjacent injective coordinate neighbourhoods suffice to identify the
translated joining-arc union with the entire connected horizontal leaf. -/
theorem translated_arcs_eq_whole_level_component
    {X : Type*} [TopologicalSpace X] [T2Space X]
    (P : ℤ → Icc (0 : ℝ) 1 → X) (hP : ∀ n, Continuous (P n))
    (hjoin : ∀ n, P n ⟨1, by simp⟩ = P (n + 1) ⟨0, by simp⟩)
    (q : X → ℂ) (hq : Continuous q) (c : ℂ) (t : ℝ) (ht : t ≠ 0)
    (hcoord : ∀ n s, q (P n s) = c + (((n : ℝ) + (s : ℝ)) * t : ℝ))
    (hregions : ∀ n, ∃ U : Set X, IsOpen U ∧ InjOn q U ∧
      (∀ s, P n s ∈ U) ∧ (∀ s, P (n + 1) s ∈ U)) :
    (⋃ n, range (P n)) = levelComponent (fun x => (q x).im) (P 0 ⟨0, by simp⟩) := by
  apply translated_arc_union_eq_levelComponent P hP hjoin (fun x => (q x).re)
    (Complex.continuous_re.comp hq) c.re t ht
  · intro n s
    simpa only [Complex.add_re, Complex.ofReal_re] using congrArg Complex.re (hcoord n s)
  · intro n s
    simp only [hcoord, Complex.add_im, Complex.ofReal_im, add_zero]
  · exact translated_arcs_local_level_coverage P hjoin q hq c t ht hcoord hregions

/-- The real coordinate is bijective on the whole lifted leaf obtained
from the translated joining arcs. This does not yet assert continuity of
the inverse or the band-wide strip coordinate. -/
theorem bijOn_real_coordinate_whole_translated_leaf
    {X : Type*} [TopologicalSpace X] [T2Space X]
    (P : ℤ → Icc (0 : ℝ) 1 → X) (hP : ∀ n, Continuous (P n))
    (hjoin : ∀ n, P n ⟨1, by simp⟩ = P (n + 1) ⟨0, by simp⟩)
    (q : X → ℂ) (hq : Continuous q) (c : ℂ) (t : ℝ) (ht : t ≠ 0)
    (hcoord : ∀ n s, q (P n s) = c + (((n : ℝ) + (s : ℝ)) * t : ℝ))
    (hregions : ∀ n, ∃ U : Set X, IsOpen U ∧ InjOn q U ∧
      (∀ s, P n s ∈ U) ∧ (∀ s, P (n + 1) s ∈ U)) :
    BijOn (fun x => (q x).re)
      (levelComponent (fun x => (q x).im) (P 0 ⟨0, by simp⟩)) univ := by
  have heq := translated_arcs_eq_whole_level_component P hP hjoin q hq c t ht hcoord hregions
  have hrange : range (fun v : ℤ × Icc (0 : ℝ) 1 => P v.1 v.2) = ⋃ n, range (P n) := by
    ext x
    simp only [mem_range, mem_iUnion, Prod.exists]
  rw [← heq, ← hrange]
  apply bijOn_translated_arcs_of_affine_coordinate P hjoin (fun x => (q x).re) c.re t ht
  intro n s
  simpa only [Complex.add_re, Complex.ofReal_re] using congrArg Complex.re (hcoord n s)

end MCWDClassification
