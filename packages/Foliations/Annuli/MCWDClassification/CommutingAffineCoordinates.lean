module
public import MCWDClassification.BoundaryCayleyAffine

@[expose] public section
noncomputable section
namespace MCWDClassification
open AreaDeficit.Surfaces

/-- Commuting real affine maps are translations, or have a common real centre.
This is the second fixed-point calculation in the Cayley coordinate. -/
theorem commuting_real_affine_dichotomy {ι : Type*} (s t : ι → ℝ)
    (hc : ∀ i j, s i * t j + t i = s j * t i + t j) :
    (∀ i, s i = 1) ∨ ∃ x : ℝ, ∀ i, t i = (1 - s i) * x := by
  classical
  by_cases h : ∀ i, s i = 1
  · exact Or.inl h
  · push Not at h
    obtain ⟨i, hi⟩ := h
    have hn : 1 - s i ≠ 0 := sub_ne_zero.mpr (Ne.symm hi)
    refine Or.inr ⟨t i / (1 - s i), ?_⟩
    intro j
    rw [← mul_div_assoc]
    apply (eq_div_iff hn).mpr
    nlinarith [hc i j]

/-- A commuting group fixing a boundary point has positive real affine
coordinates; either all slopes are one or all maps share a real centre. -/
theorem discGroup_boundaryCayley_affine_dichotomy (H : Subgroup DiscAut) (a : Circle)
    (hfix : ∀ e : H, discAutClosedMap e.val ⟨a, by simp⟩ = (a : ℂ))
    (hcomm : ∀ e f : H, Commute e.val f.val) :
    ∃ s t : H → ℝ, (∀ e, 0 < s e) ∧
      (∀ e (z : unitDisc), boundaryCayley a (e.val.val z : ℂ) =
        (s e : ℂ) * boundaryCayley a (z : ℂ) + (t e : ℂ)) ∧
      ((∀ e, s e = 1) ∨ ∃ x : ℝ, ∀ e, t e = (1 - s e) * x) := by
  classical
  have hh := fun e : H => discAut_boundaryCayley_real_affine e.val a (hfix e)
  choose s t hs he using hh
  refine ⟨s, t, hs, he, commuting_real_affine_dichotomy s t ?_⟩
  intro e f
  have hc := congrArg (fun g : DiscAut => boundaryCayley a (g.val discZero : ℂ))
    (hcomm e f).eq
  change boundaryCayley a (e.val.val (f.val.val discZero) : ℂ) =
    boundaryCayley a (f.val.val (e.val.val discZero) : ℂ) at hc
  rw [he e, he f, he f, he e] at hc
  have hr := congrArg Complex.re hc
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero] at hr
  nlinarith

/-- The two actual coordinate actions. This asserts containment in the
translation/dilation model, not fullness of either model group. -/
theorem discGroup_boundaryCayley_translation_or_dilation (H : Subgroup DiscAut) (a : Circle)
    (hfix : ∀ e : H, discAutClosedMap e.val ⟨a, by simp⟩ = (a : ℂ))
    (hcomm : ∀ e f : H, Commute e.val f.val) :
    (∀ e : H, ∃ t : ℝ, ∀ z : unitDisc,
      boundaryCayley a (e.val.val z : ℂ) = boundaryCayley a (z : ℂ) + (t : ℂ)) ∨
    (∃ x : ℝ, ∀ e : H, ∃ s : ℝ, 0 < s ∧ ∀ z : unitDisc,
      boundaryCayley a (e.val.val z : ℂ) - (x : ℂ) =
        (s : ℂ) * (boundaryCayley a (z : ℂ) - (x : ℂ))) := by
  obtain ⟨s, t, hs, he, hd⟩ := discGroup_boundaryCayley_affine_dichotomy H a hfix hcomm
  rcases hd with h | ⟨x, hx⟩
  · left
    intro e
    refine ⟨t e, ?_⟩
    intro z
    simpa [h e] using he e z
  · right
    refine ⟨x, ?_⟩
    intro e
    refine ⟨s e, hs e, ?_⟩
    intro z
    rw [he e z, hx e]
    push_cast
    ring
end MCWDClassification

