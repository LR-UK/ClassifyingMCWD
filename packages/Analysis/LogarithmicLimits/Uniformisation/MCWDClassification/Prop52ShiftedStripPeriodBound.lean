module
public import MCWDClassification.Prop52StripPeriodComparison

@[expose] public section
open Set Function Metric AreaDeficit.Surfaces
noncomputable section
namespace MCWDClassification

/-- The checked strip period comparison in the author's lower-boundary
normalization. An equivariant map into -1<Im<0 bounds the source height1. -/
theorem prop52_lower_strip_height_le_one
    (f : ℂ → ℂ) (a b t : ℝ) (hab : a < b) (ht : 0 < t)
    (hf : DifferentiableOn ℂ f {ζ : ℂ | a < ζ.im ∧ ζ.im < b})
    (hm : MapsTo f {ζ : ℂ | a < ζ.im ∧ ζ.im < b}
      {w : ℂ | -1 < w.im ∧ w.im < 0})
    (hp : ∀ ζ : ℂ, a < ζ.im → ζ.im < b → f (ζ+(t : ℂ)) = f ζ+(t : ℂ)) :
    b-a ≤ 1 := by
  let L : ℂ → ℂ := fun ζ => ζ+(a : ℂ)*Complex.I
  let F : ℂ → ℂ := fun ζ => f (L ζ)+Complex.I
  have hL : Differentiable ℂ L := differentiable_id.add (differentiable_const _)
  have hLm : MapsTo L (translationStrip (b-a)) {ζ : ℂ | a < ζ.im ∧ ζ.im < b} := by
    intro ζ hζ
    change 0 < ζ.im ∧ ζ.im < b-a at hζ
    change a < (L ζ).im ∧ (L ζ).im < b
    have he : (L ζ).im = ζ.im+a := by simp [L]
    rw [he]
    constructor <;> linarith
  have hF : DifferentiableOn ℂ F (translationStrip (b-a)) :=
    (hf.comp hL.differentiableOn hLm).add (differentiableOn_const Complex.I)
  have hFm : MapsTo F (translationStrip (b-a)) (translationStrip 1) := by
    intro ζ hζ
    have hh := hm (hLm hζ)
    change 0 < (f (L ζ)+Complex.I).im ∧ (f (L ζ)+Complex.I).im < 1
    simp only [Complex.add_im,Complex.I_im]
    constructor <;> linarith [hh.1,hh.2]
  have hFp (ζ : ℂ) (hζ : ζ ∈ translationStrip (b-a)) : F (ζ+(t : ℂ)) = F ζ+(t : ℂ) := by
    have hh := hLm hζ
    have he : L (ζ+(t : ℂ)) = L ζ+(t : ℂ) := by dsimp only [L]; ring
    dsimp only [F]
    rw [he,hp _ hh.1 hh.2]
    ring
  have hh := strip_translation_period_height_bound (sub_pos.mpr hab) zero_lt_one hF hFm t t hFp
  rw [abs_of_pos ht,div_one] at hh
  have hmul := (le_div_iff₀ (sub_pos.mpr hab)).mp hh
  nlinarith
end MCWDClassification
