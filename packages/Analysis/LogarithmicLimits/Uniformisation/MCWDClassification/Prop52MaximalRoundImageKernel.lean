module
public import MCWDClassification.Prop52ActualPlaneImageKernel
public import MCWDClassification.Prop52ExactMaximalInnerRadius

@[expose] public section
open Set Function Filter Metric AreaDeficit.Surfaces
open scoped Topology Manifold
noncomputable section
namespace MCWDClassification

/-- Physical compact exhaustion implies compact exhaustion by the ONE
actual maximal centred round component through1, not by annuli chosen
separately for individual coordinate sets. -/
theorem prop52_compact_kernel_maximal_round_regions
    (Ω : ℕ → Set ℂ)
    (hkernel : ∀ L : Set ℂ, IsCompact L → L ⊆ ({0}ᶜ : Set ℂ) →
      ∀ᶠ n in atTop, L ⊆ Ω n)
    (K : Set ℂ) (hK : IsCompact K) (hKU : K ⊆ ({0}ᶜ : Set ℂ)) :
    ∀ᶠ n in atTop, K ⊆ prop52MaximalRoundRegion (Ω n) := by
  rcases K.eq_empty_or_nonempty with he | hne
  · simp only [he, empty_subset, eventually_true]
  obtain ⟨p, hp, hmin⟩ := hK.exists_isMinOn hne continuous_norm.continuousOn
  obtain ⟨q, hq, hmax⟩ := hK.exists_isMaxOn hne continuous_norm.continuousOn
  let a : ℝ := min ‖p‖ (1/2)
  let b : ℝ := max ‖q‖ 2
  have ha : 0 < a := lt_min (norm_pos_iff.mpr (hKU hp)) (by norm_num)
  have hb : 0 < b := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2) (le_max_right _ _)
  let Q : Set ℂ := {ζ | a ≤ ‖ζ‖ ∧ ‖ζ‖ ≤ b}
  have hQ : IsCompact Q := isCompact_closed_radial_band a b
  have hQU : Q ⊆ ({0}ᶜ : Set ℂ) := fun ζ hζ => norm_ne_zero_iff.mp
    (ne_of_gt (ha.trans_le hζ.1))
  have h1Q : (1 : ℂ) ∈ Q := by
    change a ≤ ‖(1 : ℂ)‖ ∧ ‖(1 : ℂ)‖ ≤ b
    rw [norm_one]
    exact ⟨(min_le_right _ _).trans (by norm_num), (by norm_num : (1 : ℝ) ≤ 2).trans (le_max_right _ _)⟩
  have hKQ : K ⊆ Q := fun ζ hζ =>
    ⟨(min_le_left _ _).trans (hmin hζ), (hmax hζ).trans (le_max_left _ _)⟩
  filter_upwards [hkernel Q hQ hQU] with n hn
  apply hKQ.trans
  apply prop52_maximalRoundRegion_maximal (Ω n) Q
    (isPreconnected_closed_round_annulus a b ha hb) h1Q
  intro ζ hζ w hw
  exact hn ⟨hw ▸ hζ.1, hw ▸ hζ.2⟩

/-- The source's EXACT minimal radius tends to zero under the proved
physical compact kernel. No replacement comparable-radius sequence is used. -/
theorem prop52_exact_inner_radius_tendsto_zero_of_compact_kernel
    (Ω : ℕ → Set ℂ)
    (hkernel : ∀ L : Set ℂ, IsCompact L → L ⊆ ({0}ᶜ : Set ℂ) →
      ∀ᶠ n in atTop, L ⊆ Ω n) :
    Tendsto (fun n => prop52InnerRadius (Ω n)) atTop (𝓝 0) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    exact .of_forall fun n => ha.trans_le (prop52_inner_radius_is_minimum (Ω n)).1.1.1
  · intro ε hε
    let a : ℝ := min (ε/2) (1/2)
    have ha : 0 < a := lt_min (half_pos hε) (by norm_num)
    have ha1 : a ≤ 1 := (min_le_right _ _).trans (by norm_num)
    have haε : a < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
    let Q : Set ℂ := {ζ | a ≤ ‖ζ‖ ∧ ‖ζ‖ ≤ 1}
    have hQ : IsCompact Q := isCompact_closed_radial_band a 1
    have hQU : Q ⊆ ({0}ᶜ : Set ℂ) := fun ζ hζ => norm_ne_zero_iff.mp
      (ne_of_gt (ha.trans_le hζ.1))
    filter_upwards [hkernel Q hQ hQU] with n hn
    have hbound : prop52InnerRadius (Ω n) ≤ a :=
      (prop52_inner_radius_is_minimum (Ω n)).2 a ⟨⟨ha.le, ha1⟩,
        fun ζ hζ => hn ⟨hζ.1.le, hζ.2.le⟩⟩
    exact hbound.trans_lt haε
end MCWDClassification
