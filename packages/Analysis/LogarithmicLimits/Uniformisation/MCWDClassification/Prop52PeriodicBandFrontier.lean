module
public import MCWDClassification.Prop52PeriodicBandJordanCurves

@[expose] public section
open Set Function Filter Metric
open scoped Topology
noncomputable section
namespace MCWDClassification

/-- Exact translation fibres preserve actual imaginary height. -/
theorem prop52_band_fibres_preserve_height
    (p : ℂ → ℂ) (t a b : ℝ)
    (hfibre : ∀ ζ : ℂ, a ≤ ζ.im → ζ.im ≤ b → ∀ ω : ℂ, a ≤ ω.im → ω.im ≤ b →
      p ζ = p ω → ∃ k : ℤ, ω = ζ+((k • t : ℝ) : ℂ))
    (ζ ω : ℂ) (hζ : a ≤ ζ.im ∧ ζ.im ≤ b) (hω : a ≤ ω.im ∧ ω.im ≤ b)
    (heq : p ζ = p ω) : ζ.im = ω.im := by
  obtain ⟨k,hk⟩ := hfibre ζ hζ.1 hζ.2 ω hω.1 hω.2 heq
  simpa only [Complex.add_im,Complex.ofReal_im,add_zero] using (congrArg Complex.im hk).symm

/-- The ACTUAL periodic-band image is a compactly bordered Jordan annulus:
its exact frontier consists of the two actual horizontal boundary images.
No continuous extension of an inverse annulus coordinate is assumed. -/
theorem prop52_periodic_band_boundary_geometry
    (p : ℂ → ℂ) (t a b : ℝ) (ht : 0 < t) (hab : a < b)
    (hp : ContinuousOn p {z : ℂ | a ≤ z.im ∧ z.im ≤ b})
    (hper : ∀ z : ℂ, a ≤ z.im → z.im ≤ b → p (z+(t : ℂ)) = p z)
    (hfibre : ∀ ζ : ℂ, a ≤ ζ.im → ζ.im ≤ b → ∀ ω : ℂ, a ≤ ω.im → ω.im ≤ b →
      p ζ = p ω → ∃ k : ℤ, ω = ζ+((k • t : ℝ) : ℂ))
    (hO : IsOpen (p '' {z : ℂ | a < z.im ∧ z.im < b}))
    (hzero : ∀ z : ℂ, a ≤ z.im → z.im ≤ b → p z ≠ 0) :
    IsConnected (p '' {z : ℂ | a < z.im ∧ z.im < b}) ∧
    IsCompact (closure (p '' {z : ℂ | a < z.im ∧ z.im < b})) ∧
    frontier (p '' {z : ℂ | a < z.im ∧ z.im < b}) =
      range (fun s : ℝ => p ((s : ℂ)+(a : ℂ)*Complex.I)) ∪
      range (fun s : ℝ => p ((s : ℂ)+(b : ℂ)*Complex.I)) ∧
    TauCeti.IsJordanCurve (range (fun s : ℝ => p ((s : ℂ)+(a : ℂ)*Complex.I))) ∧
    TauCeti.IsJordanCurve (range (fun s : ℝ => p ((s : ℂ)+(b : ℂ)*Complex.I))) ∧
    Disjoint (range (fun s : ℝ => p ((s : ℂ)+(a : ℂ)*Complex.I)))
      (range (fun s : ℝ => p ((s : ℂ)+(b : ℂ)*Complex.I))) ∧
    (0 : ℂ) ∉ closure (p '' {z : ℂ | a < z.im ∧ z.im < b}) := by
  let O : Set ℂ := {z | a < z.im ∧ z.im < b}
  let Q : Set ℂ := {z | a ≤ z.im ∧ z.im ≤ b}
  let R (y : ℝ) : Set ℂ := range (fun s : ℝ => p ((s : ℂ)+(y : ℂ)*Complex.I))
  have hOQ : O ⊆ Q := fun _ hz => ⟨hz.1.le,hz.2.le⟩
  have hcl : closure (p '' O) = p '' Q := prop52_closure_periodic_band_image p t a b ht hab hp hper
  have hboundary (y : ℝ) (hy : y ∈ Icc a b) (hend : y = a ∨ y = b) :
      R y ⊆ (p '' Q) \ (p '' O) := by
    rintro w ⟨s,rfl⟩
    have hz : (s : ℂ)+(y : ℂ)*Complex.I ∈ Q := by simpa [Q] using hy
    refine ⟨mem_image_of_mem p hz,?_⟩
    rintro ⟨z,hzO,hzeq⟩
    have he := prop52_band_fibres_preserve_height p t a b hfibre z
      ((s : ℂ)+(y : ℂ)*Complex.I) (hOQ hzO) hz hzeq
    have him : z.im = y := by simpa using he
    rcases hend with rfl | rfl <;> linarith [hzO.1,hzO.2]
  have hfr : frontier (p '' O) = R a ∪ R b := by
    rw [hO.frontier_eq,hcl]
    apply Subset.antisymm
    · rintro w ⟨⟨z,hz,rfl⟩,hnot⟩
      have hend : z.im = a ∨ z.im = b := by
        rcases eq_or_lt_of_le hz.1 with heq | hlt
        · exact Or.inl heq.symm
        · exact Or.inr (le_antisymm hz.2 (le_of_not_gt (fun hh => hnot ⟨z,⟨hlt,hh⟩,rfl⟩)))
      rcases hend with heq | heq
      · left
        refine ⟨z.re,?_⟩
        change p ((z.re : ℂ)+(a : ℂ)*Complex.I) = p z
        rw [←heq,Complex.re_add_im]
      · right
        refine ⟨z.re,?_⟩
        change p ((z.re : ℂ)+(b : ℂ)*Complex.I) = p z
        rw [←heq,Complex.re_add_im]
    · exact union_subset (hboundary a ⟨le_rfl,hab.le⟩ (Or.inl rfl))
        (hboundary b ⟨hab.le,le_rfl⟩ (Or.inr rfl))
  have hJ₁ := prop52_periodic_band_horizontal_jordan p t a b ht hp hper hfibre a ⟨le_rfl,hab.le⟩
  have hJ₂ := prop52_periodic_band_horizontal_jordan p t a b ht hp hper hfibre b ⟨hab.le,le_rfl⟩
  have hdis : Disjoint (R a) (R b) := by
    apply disjoint_left.mpr
    rintro w ⟨s,hs⟩ ⟨r,hr⟩
    have he := prop52_band_fibres_preserve_height p t a b hfibre
      ((s : ℂ)+(a : ℂ)*Complex.I) ((r : ℂ)+(b : ℂ)*Complex.I)
      (by simpa using And.intro (le_refl a) hab.le) (by simpa using And.intro hab.le (le_refl b)) (hs.trans hr.symm)
    have heq : a = b := by simpa using he
    exact hab.ne heq
  have hnonempty : O.Nonempty := by
    refine ⟨((a+b)/2 : ℝ)*Complex.I,?_⟩
    change a < (((a+b)/2 : ℝ)*Complex.I).im ∧ (((a+b)/2 : ℝ)*Complex.I).im < b
    simp only [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,
      mul_one,mul_zero,add_zero]
    constructor <;> linarith
  have hconv : Convex ℝ O := (convex_halfSpace_im_gt a).inter (convex_halfSpace_im_lt b)
  refine ⟨(show IsConnected O from ⟨hnonempty,hconv.isPreconnected⟩).image p (hp.mono hOQ),
    hcl.symm ▸ (prop52_periodic_closed_band_compact_image p t a b ht hp hper).1,
    hfr,hJ₁,hJ₂,hdis,?_⟩
  rw [hcl]
  rintro ⟨z,hz,hzeq⟩
  exact hzero z hz.1 hz.2 hzeq
end MCWDClassification
