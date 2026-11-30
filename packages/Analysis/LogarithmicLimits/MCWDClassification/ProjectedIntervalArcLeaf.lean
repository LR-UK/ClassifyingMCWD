module
public import MCWDClassification.ProjectedTranslationArcLeaf
public import Mathlib.Topology.Order.ProjIcc

@[expose] public section
open Set Function
namespace MCWDClassification

/-- Whole-leaf equality for the continuous interval arcs constructed in
Theorem 4.7. A real-parameter extension is constructed by interval projection,
and the translation displacement is derived from the joined endpoints. -/
theorem projected_interval_translation_arc_eq_levelComponent
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    (π : X → Y) (hπc : Continuous π) (hπo : IsOpenMap π)
    (e : X → X) (hπe : ∀ x, π (e x) = π x)
    (u : Y → ℝ) (q : X → ℂ) (hu : ∀ x, u (π x) = (q x).im)
    (U : Set X) (hU : IsOpen U) (hq : ContinuousOn q U) (hqi : InjOn q U)
    (β : C(Icc (0 : ℝ) 1, X)) (hβi : Injective β)
    (hβU : ∀ t, β t ∈ U) (heβU : ∀ t, e (β t) ∈ U)
    (hend : e (β ⟨0, by simp⟩) = β ⟨1, by simp⟩)
    (hlevel : ∀ t, (q (β t)).im = (q (β ⟨1, by simp⟩)).im)
    (τ : ℝ) (htrans : ∀ x, q (e x) = q x + (τ : ℂ)) :
    π '' range β = levelComponent u (π (β ⟨1, by simp⟩)) := by
  let α : ℝ → X := fun s => β (projIcc 0 1 (by norm_num) s)
  have hα (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : α s = β ⟨s, hs⟩ := by
    simp only [α, projIcc_of_mem _ hs]
  have h0 := hα 0 (by simp)
  have h1 := hα 1 (by simp)
  have hcont : Continuous α := β.continuous.comp continuous_projIcc
  have hi : InjOn α (Icc (0 : ℝ) 1) := by
    intro s hs t ht heq
    rw [hα s hs, hα t ht] at heq
    exact congrArg Subtype.val (hβi heq)
  have htau : τ = (q (α 1)).re - (q (α 0)).re := by
    have ht := congrArg Complex.re (htrans (β ⟨0, by simp⟩))
    rw [hend] at ht
    simp only [Complex.add_re, Complex.ofReal_re] at ht
    rw [h0, h1]
    linarith
  have himage : α '' Icc (0 : ℝ) 1 = range β := by
    ext x
    constructor
    · rintro ⟨s, hs, rfl⟩
      exact ⟨⟨s, hs⟩, (hα s hs).symm⟩
    · rintro ⟨t, rfl⟩
      exact ⟨t, t.property, hα t t.property⟩
  have hresult := projected_translation_arc_eq_levelComponent π hπc hπo e hπe u q hu
    U hU hq hqi α (a := 0) (b := 1) (by norm_num) hcont.continuousOn hi
    (fun s hs => by rw [hα s hs]; exact hβU _)
    (fun s hs => by change e (α s) ∈ U; rw [hα s hs]; exact heβU _)
    (by simpa only [h0, h1] using hend)
    (fun s hs => by rw [hα s hs, h1]; exact hlevel _)
    (fun s _ => by rw [← htau]; exact htrans (α s))
  simpa only [himage, h1] using hresult

end MCWDClassification
