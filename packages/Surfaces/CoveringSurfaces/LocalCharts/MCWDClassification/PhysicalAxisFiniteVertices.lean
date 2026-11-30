module
public import MCWDClassification.AnalyticAxisChartTransition
public import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
@[expose] public section
noncomputable section
open Set Function MeasureTheory
open scoped ENNReal
namespace MCWDClassification
/-- A finite physical vertex set has a genuinely finite parameter preimage
on the actual inverse-axis chart, so deleting those vertices changes NO
nonnegative parameter integral. No interval or weight regularity is needed. -/
theorem inverse_axis_finite_vertices_lintegral_invariant
    (c : OpenPartialHomeomorph ℂ ℂ) {V : Set ℂ} (hV : V.Finite) :
    let α : ℝ → ℂ := fun t => c.symm ((t : ℂ)*Complex.I)
    let J := {t : ℝ | (t : ℂ)*Complex.I ∈ c.target}
    (J ∩ α ⁻¹' V).Finite ∧ ∀ T : Set ℝ,T ⊆ J → ∀ ψ : ℝ → ℝ≥0∞,
      (∫⁻ t in T,ψ t) = ∫⁻ t in T \ α ⁻¹' V,ψ t := by
  let α : ℝ → ℂ := fun t => c.symm ((t : ℂ)*Complex.I)
  let J := {t : ℝ | (t : ℂ)*Complex.I ∈ c.target}
  have hi : InjOn α J := by
    intro t ht u hu heq
    have hh := c.symm.injOn ht hu heq
    simpa using congrArg Complex.im hh
  have hmap : MapsTo α (J ∩ α ⁻¹' V) V := fun _ ht => ht.2
  have hfinite : (J ∩ α ⁻¹' V).Finite :=
    Set.Finite.of_injOn hmap (hi.mono inter_subset_left) hV
  refine ⟨hfinite,?_⟩
  intro T hTJ ψ
  apply setLIntegral_congr
  filter_upwards [hfinite.countable.ae_notMem (volume : Measure ℝ)] with t ht
  apply propext
  constructor
  · intro hT
    exact ⟨hT,fun htv => ht ⟨hTJ hT,htv⟩⟩
  · exact fun h => h.1
/-- A physical piece retained inside the original chart interval has
EXACTLY that interval's preimage, even when written using the full valid
inverse-axis domain. This matches the original countable atlas literally. -/
theorem inverse_axis_physical_piece_parameter_domain_eq
    (c : OpenPartialHomeomorph ℂ ℂ) (I : Set ℝ) (D : Set ℂ)
    (hI : ∀ u ∈ I,(u : ℂ)*Complex.I ∈ c.target)
    (hD : D ⊆ c.source ∩ (fun w => (c w).im) ⁻¹' I) :
    let α : ℝ → ℂ := fun u => c.symm ((u : ℂ)*Complex.I)
    {u : ℝ | (u : ℂ)*Complex.I ∈ c.target} ∩ α ⁻¹' D = I ∩ α ⁻¹' D := by
  let α : ℝ → ℂ := fun u => c.symm ((u : ℂ)*Complex.I)
  ext u
  constructor
  · intro hu
    refine ⟨?_,hu.2⟩
    have hh := (hD hu.2).2
    change (c (c.symm ((u : ℂ)*Complex.I))).im ∈ I at hh
    rw [c.right_inv hu.1] at hh
    simpa using hh
  · exact fun hu => ⟨hI u hu.1,hu.2⟩
end MCWDClassification
