module
public import MCWDClassification.Prop52AnnularLimitCircleBounds
public import Mathlib.Analysis.SpecificLimits.Basic

/-! The universal collar step in McMullen's annular compactness argument.
The resulting radius is ONE radius for the whole family of normalized
embeddings. It is not a radius selected separately along a sequence. -/
@[expose] public section
open Set Filter Metric Function Complex
open scoped Topology
noncomputable section
namespace MCWDClassification

/-- One universal source collar controls every normalized univalent
nonvanishing map whose marked unit-circle set separates zero. The bound
is uniform over the family, obtained by a genuine compactness contradiction. -/
theorem exists_uniform_annular_collar_for_marked_compact
    (K : Set ({0}ᶜ : Set ℂ)) (hK : IsCompact K) (hKne : K.Nonempty)
    (hunit : ∀ z ∈ K, ‖(z : ℂ)‖ = 1) :
    ∃ M : ℝ, 4 < M ∧ ∀ f : ℂ → ℂ,
      DifferentiableOn ℂ f {z | 1/M < ‖z‖ ∧ ‖z‖ < M} →
      InjOn f {z | 1/M < ‖z‖ ∧ ‖z‖ < M} →
      (∀ z, 1/M < ‖z‖ → ‖z‖ < M → f z ≠ 0) → f 1 = 1 →
      (0 : ℂ) ∈ TauCeti.filledHull ((fun z : ({0}ᶜ : Set ℂ) => f z) '' K) →
      ∀ z ∈ K, (1 : ℝ)/2 < ‖f z‖ ∧ ‖f z‖ < 2 := by
  classical
  by_contra h
  have hbad : ∀ M : ℝ, 4 < M → ∃ f : ℂ → ℂ,
      (DifferentiableOn ℂ f {z | 1/M < ‖z‖ ∧ ‖z‖ < M} ∧
       InjOn f {z | 1/M < ‖z‖ ∧ ‖z‖ < M} ∧
       (∀ z, 1/M < ‖z‖ → ‖z‖ < M → f z ≠ 0) ∧ f 1 = 1 ∧
       (0 : ℂ) ∈ TauCeti.filledHull ((fun z : ({0}ᶜ : Set ℂ) => f z) '' K)) ∧
      ¬ ∀ z ∈ K, (1 : ℝ)/2 < ‖f z‖ ∧ ‖f z‖ < 2 := by
    intro M hM
    by_contra hh
    apply h
    refine ⟨M, hM, ?_⟩
    intro f hf hi hne hnorm hsep
    by_contra hfail
    exact hh ⟨f, ⟨hf, hi, hne, hnorm, hsep⟩, hfail⟩
  let m : ℕ → ℝ := fun n => (n : ℝ) + 5
  have hm : ∀ n, 4 < m n := fun n => by dsimp [m]; linarith [Nat.cast_nonneg (α := ℝ) n]
  choose f hprop hfail using fun n => hbad (m n) (hm n)
  let r : ℕ → ℝ := fun n => 1 / m n
  let a : ℕ → ℝ := fun n => 2 / m n
  let b : ℕ → ℝ := fun n => m n / 2
  have hmp : ∀ n, 0 < m n := fun n => lt_trans (by norm_num) (hm n)
  have hra : ∀ n, r n < a n := fun n =>
    (div_lt_div_iff_of_pos_right (hmp n)).mpr (by norm_num)
  have hap : ∀ n, 0 < a n := fun n => div_pos (by norm_num) (hmp n)
  have hab : ∀ n, a n ≤ b n := by
    intro n
    change 2 / m n ≤ m n / 2
    apply (div_le_div_iff₀ (hmp n) (by norm_num : (0 : ℝ) < 2)).mpr
    nlinarith [hm n]
  have hbR : ∀ n, b n < m n := fun n => by dsimp [b]; linarith [hmp n]
  have hmt : Tendsto m atTop atTop := tendsto_atTop_add_const_right atTop 5 tendsto_natCast_atTop_atTop
  have hat : Tendsto a atTop (𝓝 0) := hmt.const_div_atTop 2
  have hbt : Tendsto b atTop atTop := hmt.atTop_div_const (by norm_num : (0 : ℝ) < 2)
  obtain ⟨φ, g, hφ, hconv⟩ := exists_spherical_limit_expanding_annuli
    f r a b m hra hap hab hbR hat hbt
    (fun n => (hprop n).1) (fun n => (hprop n).2.1) (fun n => (hprop n).2.2.1)
  have hclass := normalized_spherical_limit_expanding_annuli
    (fun n => f (φ n)) (fun n => r (φ n)) (fun n => a (φ n))
    (fun n => b (φ n)) (fun n => m (φ n))
    (fun n => hra (φ n)) (fun n => hbR (φ n))
    (hat.comp hφ.tendsto_atTop) (hbt.comp hφ.tendsto_atTop)
    (fun n => (hprop (φ n)).1) (fun n => (hprop (φ n)).2.1)
    (fun n => (hprop (φ n)).2.2.1) (fun n => (hprop (φ n)).2.2.2.1)
    g hconv hK hKne (.of_forall fun n => (hprop (φ n)).2.2.2.2)
  have hevent := eventually_unit_circle_bounds_of_classified_annular_limit
    g hconv hclass hK hunit
  obtain ⟨n, hn⟩ := hevent.exists
  exact hfail (φ n) hn

end MCWDClassification

