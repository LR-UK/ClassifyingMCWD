module
public import MCWDClassification.Prop52PeriodicClosedBandImage

@[expose] public section
open Set Function Filter Metric unitInterval
open scoped Topology
noncomputable section
namespace MCWDClassification

/-- Exact translation fibres give injectivity on the half-open fundamental
rectangle, including BOTH horizontal boundary lines. -/
theorem prop52_fundamental_rectangle_injective_of_translation_fibres
    (p : ℂ → ℂ) (t a b : ℝ) (ht : 0 < t)
    (hfibre : ∀ ζ : ℂ, a ≤ ζ.im → ζ.im ≤ b → ∀ ω : ℂ, a ≤ ω.im → ω.im ≤ b →
      p ζ = p ω → ∃ k : ℤ, ω = ζ+((k • t : ℝ) : ℂ)) :
    InjOn p (Ico (0 : ℝ) t ×ℂ Icc a b) := by
  intro ζ hζ ω hω heq
  obtain ⟨k,hk⟩ := hfibre ζ hζ.2.1 hζ.2.2 ω hω.2.1 hω.2.2 heq
  have hkr : ω.re = ζ.re+(k : ℝ)*t := by
    simpa only [Complex.add_re,Complex.ofReal_re,zsmul_eq_mul] using congrArg Complex.re hk
  have hklt : (k : ℝ) < 1 := (mul_lt_mul_iff_left₀ ht).mp (by
    nlinarith [hζ.1.1,hζ.1.2,hω.1.1,hω.1.2])
  have hkgt : (-1 : ℝ) < (k : ℝ) := (mul_lt_mul_iff_left₀ ht).mp (by
    nlinarith [hζ.1.1,hζ.1.2,hω.1.1,hω.1.2])
  have hklt' : k < 1 := by exact_mod_cast hklt
  have hkgt' : (-1 : ℤ) < k := by exact_mod_cast hkgt
  have hk0 : k = 0 := by omega
  simpa only [hk0,zero_zsmul,Complex.ofReal_zero,add_zero] using hk.symm

/-- Each horizontal boundary image is a genuine Jordan curve, from the
actual closed-band fibre criterion rather than an assumed boundary extension. -/
theorem prop52_periodic_band_horizontal_jordan
    (p : ℂ → ℂ) (t a b : ℝ) (ht : 0 < t)
    (hp : ContinuousOn p {z : ℂ | a ≤ z.im ∧ z.im ≤ b})
    (hper : ∀ z : ℂ, a ≤ z.im → z.im ≤ b → p (z+(t : ℂ)) = p z)
    (hfibre : ∀ ζ : ℂ, a ≤ ζ.im → ζ.im ≤ b → ∀ ω : ℂ, a ≤ ω.im → ω.im ≤ b →
      p ζ = p ω → ∃ k : ℤ, ω = ζ+((k • t : ℝ) : ℂ))
    (y : ℝ) (hy : y ∈ Icc a b) :
    TauCeti.IsJordanCurve (range (fun s : ℝ => p ((s : ℂ)+(y : ℂ)*Complex.I))) := by
  let q : C(ℝ,ℂ) := ⟨fun s => p ((s : ℂ)+(y : ℂ)*Complex.I),
    hp.comp_continuous (Complex.continuous_ofReal.add continuous_const) (fun s => by simpa using hy)⟩
  have hqper : Periodic q t := prop52_horizontal_periodic_of_complex_period p t a b y hy hper
  have hqi : InjOn q (Ico (0 : ℝ) t) := by
    intro s hs r hr hsr
    have hrect := prop52_fundamental_rectangle_injective_of_translation_fibres p t a b ht hfibre
    have hs' : (s : ℂ)+(y : ℂ)*Complex.I ∈ Ico (0 : ℝ) t ×ℂ Icc a b := by
      simpa [Complex.mem_reProdIm] using And.intro hs hy
    have hr' : (r : ℂ)+(y : ℂ)*Complex.I ∈ Ico (0 : ℝ) t ×ℂ Icc a b := by
      simpa [Complex.mem_reProdIm] using And.intro hr hy
    have heq := hrect hs' hr' hsr
    simpa using congrArg Complex.re heq
  have hqr : q '' Icc (0 : ℝ) t = range q := by
    simpa only [zero_add] using hqper.image_Icc ht 0
  have hJ := prop52_jordan_of_simple_fundamental_segment q t ht
    (by simpa only [zero_add] using (hqper 0).symm) hqi
  rw [hqr] at hJ
  exact hJ

/-- A positively parametrised unit-interval fundamental loop has the WHOLE
periodic horizontal image as its range. -/
theorem prop52_periodic_unit_interval_range
    {X : Type*} (q : ℝ → X) (t : ℝ) (ht : 0 < t) (hq : Periodic q t) :
    range (fun s : I => q (t*(s : ℝ))) = range q := by
  apply Subset.antisymm
  · rintro x ⟨s,rfl⟩
    exact mem_range_self _
  · intro x hx
    have hqr : q '' Icc (0 : ℝ) t = range q := by simpa only [zero_add] using hq.image_Icc ht 0
    obtain ⟨s,hs,hsx⟩ := hqr.symm ▸ hx
    let r : I := ⟨s/t,div_nonneg hs.1 ht.le,(div_le_one ht).mpr hs.2⟩
    refine ⟨r,?_⟩
    change q (t*(s/t)) = x
    rw [mul_div_cancel₀ _ ht.ne']
    exact hsx
end MCWDClassification
