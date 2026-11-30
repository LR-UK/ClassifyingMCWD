module
public import MCWDClassification.ConformalTranslationQuotient
public import MCWDClassification.PositiveHolomorphicPeriod
public import Mathlib.Topology.Algebra.Order.Field

@[expose] public section
open Set Function Filter Topology AreaDeficit.Surfaces
open scoped Manifold
noncomputable section
namespace MCWDClassification

/-- The standard modulus formula for a round annulus with positive inner
and outer radii. Positivity and ordering are imposed by the using theorems;
this real-valued expression is not a modulus definition for punctured discs. -/
def roundAnnulusModulus (inner outer : ℝ) : ℝ :=
  Real.log (outer / inner) / (2 * Real.pi)

/-- The exponential quotient of a strip has modulus height divided by period,
with the paper's factor 2π convention (update4 line 249). -/
theorem roundAnnulusModulus_strip_radius (height t : ℝ) (ht : t ≠ 0) :
    roundAnnulusModulus (Real.exp (-(2 * Real.pi / t) * height)) 1 = height / t := by
  unfold roundAnnulusModulus
  rw [Real.log_div (by norm_num) (Real.exp_ne_zero _), Real.log_one, Real.log_exp]
  field_simp
  ring

/-- The positive-period strip quotient is conformally a round annulus of
the explicitly computed modulus. The surface coordinate is constructed. -/
theorem strip_quotient_conformal_coordinate_and_modulus
    {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ) 1 M]
    (p : DiscCover M) (height : ℝ) (hh : 0 < height)
    (E : unitDisc ≃ₜ translationStrip height)
    (hE : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (fun z : unitDisc => (E z : ℂ)))
    (t : ℝ) (ht : 0 < t)
    (hperiod : ∀ a b : unitDisc, p.projection a = p.projection b ↔
      ∃ n : ℤ, (E b : ℂ) = (E a : ℂ) + ((n • t : ℝ) : ℂ)) :
    ∃ (r : ℝ) (e : OpenPartialHomeomorph M ℂ),
      0 < r ∧ r < 1 ∧ e.source = univ ∧
      e.target = {w : ℂ | r < ‖w‖ ∧ ‖w‖ < 1} ∧
      MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) e e.source ∧
      MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) e.symm e.target ∧
      roundAnnulusModulus r 1 = height / t := by
  have hopen : IsOpen (translationStrip height) :=
    (isOpen_lt continuous_const Complex.continuous_im).inter
      (isOpen_lt Complex.continuous_im continuous_const)
  obtain ⟨e, hes, het, heq, he, hei⟩ :=
    surface_conformal_coordinate_of_translation_period p (translationStrip height) _
      hopen E hE t (ne_of_gt ht) (translationExp_image_strip t ht height) hperiod
  refine ⟨Real.exp (-(2 * Real.pi / t) * height), e, Real.exp_pos _, ?_,
    hes, het, he, hei, roundAnnulusModulus_strip_radius height t (ne_of_gt ht)⟩
  apply Real.exp_lt_one_iff.mpr
  exact mul_neg_of_neg_of_pos
    (neg_neg_of_pos (div_pos (mul_pos (by norm_num) Real.pi_pos) ht)) hh

/-- A fixed positive-height strip has unbounded quotient modulus when its
positive translation periods tend to zero. Identification of the actual
annular region and its periods remains a separate geometric obligation. -/
theorem strip_quotient_modulus_tendsto_atTop
    (height : ℝ) (hh : 0 < height) (t : ℕ → ℝ)
    (hpos : ∀ᶠ n in atTop, 0 < t n) (ht : Tendsto t atTop (𝓝 0)) :
    Tendsto (fun n => roundAnnulusModulus
      (Real.exp (-(2 * Real.pi / t n) * height)) 1) atTop atTop := by
  apply tendsto_atTop.2
  intro b
  have hd : 0 < max b 0 + 1 := by positivity
  have he := ht.eventually (gt_mem_nhds (div_pos hh hd))
  filter_upwards [hpos, he] with n hn hsmall
  rw [roundAnnulusModulus_strip_radius height (t n) (ne_of_gt hn)]
  apply le_of_lt
  apply (lt_div_iff₀ hn).2
  have hmul : t n * (max b 0 + 1) < height := (lt_div_iff₀ hd).mp hsmall
  have hb : b ≤ max b 0 := le_max_left _ _
  nlinarith

/-- A nontrivial cyclic covering group contained in a strip translation
group supplies the conformal annulus coordinate and its modulus formula;
no coordinate holomorphicity or period is left as an extra hypothesis. -/
theorem cyclic_strip_surface_coordinate_and_modulus
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
    [IsManifold 𝓘(ℂ) 1 M] (p : DiscCover M)
    [IsCyclic (discDeckGroup p)] [Nontrivial (discDeckGroup p)]
    (H : ClosedSubgroup DiscAut) (height : ℝ) (hh : 0 < height)
    (hH : ConformallyConjugateToTranslations H (translationStrip height))
    (hKH : discDeckGroup p ≤ H.toSubgroup) :
    ∃ (t r : ℝ) (e : OpenPartialHomeomorph M ℂ),
      0 < t ∧ 0 < r ∧ r < 1 ∧ e.source = univ ∧
      e.target = {w : ℂ | r < ‖w‖ ∧ ‖w‖ < 1} ∧
      MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) e e.source ∧
      MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) e.symm e.target ∧
      roundAnnulusModulus r 1 = height / t := by
  obtain ⟨E, hE, t, ht, hp⟩ :=
    exists_positive_holomorphic_cover_coordinate p H (translationStrip height) hH hKH
  obtain ⟨r, e, hrest⟩ :=
    strip_quotient_conformal_coordinate_and_modulus p height hh E hE t ht hp
  exact ⟨t, r, e, ht, hrest⟩

end MCWDClassification
