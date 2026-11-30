module
public import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
public import Mathlib.Topology.Instances.ENNReal.Lemmas
@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter MeasureTheory
open scoped Topology ENNReal
namespace MCWDClassification
/-- Weighted set-integral convergence from ACTUAL eventual pointwise
membership, with the original measure and density retained. No assertion
that the changing physical boundary has measure zero is needed. -/
theorem tendsto_weighted_setIntegral_of_eventual_mem_iff
    {X : Type*} [MeasurableSpace X] (μ : Measure X) {Ω W : Set X} {A : ℕ → Set X}
    (hΩ : MeasurableSet Ω) (hW : MeasurableSet W) (hA : ∀ n,MeasurableSet (A n))
    (_hWΩ : W ⊆ Ω) (hAΩ : ∀ n,A n ⊆ Ω) (g : X → ℝ≥0∞) (hg : Measurable g)
    (hfinite : (∫⁻ x in Ω,g x ∂μ) ≠ ∞)
    (hevent : ∀ x,∀ᶠ n in atTop,x ∈ A n ↔ x ∈ W) :
    Tendsto (fun n => ∫⁻ x in A n,g x ∂μ) atTop (𝓝 (∫⁻ x in W,g x ∂μ)) := by
  have hdom : ∀ n,(A n).indicator g ≤ᵐ[μ] Ω.indicator g := by
    intro n
    apply ae_of_all
    intro x
    by_cases hx : x ∈ A n
    · simp only [indicator_of_mem hx,indicator_of_mem (hAΩ n hx),le_refl]
    · simp only [indicator_of_notMem hx]
      exact bot_le
  have hlim : ∀ᵐ x ∂μ,Tendsto (fun n => (A n).indicator g x) atTop (𝓝 (W.indicator g x)) := by
    apply ae_of_all
    intro x
    apply tendsto_const_nhds.congr'
    filter_upwards [hevent x] with n hn
    by_cases hx : x ∈ W
    · simp only [indicator_of_mem hx,indicator_of_mem (hn.mpr hx)]
    · simp only [indicator_of_notMem hx,indicator_of_notMem (fun h => hx (hn.mp h))]
  have ht := tendsto_lintegral_of_dominated_convergence (Ω.indicator g)
    (fun n => hg.indicator (hA n)) hdom
    (by rwa [lintegral_indicator hΩ]) hlim
  simpa only [lintegral_indicator (hA _),lintegral_indicator hW] using ht

/-- Inner approximants with relative closure INSIDE the occupied side and
compact-cofinal containment give eventual membership on BOTH separated
sides. Points of an omitted slit stay in the outer side even if the fixed
trace runs along the slit. No trace-null assertion for that slit is made. -/
theorem inner_approximation_both_sides_eventual_mem_iff
    {X : Type*} [TopologicalSpace X] {Ω W : Set X} {A : ℕ → Set X}
    (hAΩ : ∀ n,A n ⊆ Ω) (hcl : ∀ n,closure (A n) ∩ Ω ⊆ W)
    (hcore : ∀ K : Set X,IsCompact K → K ⊆ W → ∀ᶠ n in atTop,K ⊆ A n) :
    (∀ x,∀ᶠ n in atTop,x ∈ A n ↔ x ∈ W) ∧
      ∀ x,∀ᶠ n in atTop,x ∈ Ω \ closure (A n) ↔ x ∈ Ω \ W := by
  have hAW (n : ℕ) : A n ⊆ W := fun x hx => hcl n ⟨subset_closure hx,hAΩ n hx⟩
  have hev (x : X) (hx : x ∈ W) : ∀ᶠ n in atTop,x ∈ A n := by
    filter_upwards [hcore {x} isCompact_singleton (singleton_subset_iff.mpr hx)] with n hn
    exact hn (mem_singleton x)
  constructor
  · intro x
    by_cases hx : x ∈ W
    · filter_upwards [hev x hx] with n hn
      exact ⟨fun _ => hx,fun _ => hn⟩
    · exact Eventually.of_forall (fun n => ⟨fun hn => hAW n hn,fun h => False.elim (hx h)⟩)
  · intro x
    by_cases hxW : x ∈ W
    · filter_upwards [hev x hxW] with n hn
      simp only [Set.mem_sdiff,hxW,not_true_eq_false,and_false,iff_false,not_and]
      intro _
      exact not_not.mpr (subset_closure hn)
    · exact Eventually.of_forall (fun n => by
        constructor
        · intro hx
          exact ⟨hx.1,hxW⟩
        · intro hx
          exact ⟨hx.1,fun hxcl => hxW (hcl n ⟨hxcl,hx.1⟩)⟩)
end MCWDClassification
