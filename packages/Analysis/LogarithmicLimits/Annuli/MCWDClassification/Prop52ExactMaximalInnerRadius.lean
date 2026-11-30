module
public import MCWDClassification.Prop52CenteredRoundComponents

@[expose] public section
open Set Function Filter Metric
open scoped Topology
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace MCWDClassification

/-- Every point strictly outside the manuscript's ACTUAL minimal inner
radius and at norm at most1 lies in the constructed maximal round region. -/
theorem prop52_inner_round_band_subset_maximal
    (Ω : Set ℂ) (h1 : (1 : ℂ) ∈ prop52RoundEnvelope Ω) :
    {w : ℂ | prop52InnerRadius Ω < ‖w‖ ∧ ‖w‖ ≤ 1} ⊆ prop52MaximalRoundRegion Ω := by
  intro w hw
  have hmin := (prop52_inner_radius_is_minimum Ω).1
  have hwpos : 0 < ‖w‖ := hmin.1.1.trans_lt hw.1
  let V : Set ℂ := {v | ‖w‖ ≤ ‖v‖ ∧ ‖v‖ ≤ 1}
  have hV : IsPreconnected V := isPreconnected_closed_round_annulus ‖w‖ 1 hwpos zero_lt_one
  have h1V : (1 : ℂ) ∈ V := by
    change ‖w‖ ≤ ‖(1 : ℂ)‖ ∧ ‖(1 : ℂ)‖ ≤ 1
    simpa only [norm_one] using And.intro hw.2 (le_refl (1 : ℝ))
  have hfull : ∀ z ∈ V, ∀ v : ℂ, ‖v‖ = ‖z‖ → v ∈ Ω := by
    intro z hz v hv
    have hvle : ‖v‖ ≤ 1 := hv ▸ hz.2
    by_cases hv1 : ‖v‖ = 1
    · exact (prop52_roundEnvelope_norm_iff Ω 1).mp h1 v (by simpa only [norm_one] using hv1)
    · exact hmin.2 ⟨hw.1.trans_le (hv ▸ hz.1), lt_of_le_of_ne hvle hv1⟩
  have hVC := prop52_maximalRoundRegion_maximal Ω V hV h1V hfull
  exact hVC ⟨le_refl _, hw.2⟩

/-- No radius below the source infimum can occur in the maximal region.
Connectedness of its norm image gives all intermediate circles, so such a
radius would itself be source-admissible. -/
theorem prop52_inner_radius_le_norm_in_maximal
    (Ω : Set ℂ) (h1 : (1 : ℂ) ∈ prop52RoundEnvelope Ω)
    {w : ℂ} (hw : w ∈ prop52MaximalRoundRegion Ω) : prop52InnerRadius Ω ≤ ‖w‖ := by
  have hmin := prop52_inner_radius_is_minimum Ω
  by_cases hw1 : 1 < ‖w‖
  · exact hmin.1.1.2.trans hw1.le
  · have hwle : ‖w‖ ≤ 1 := le_of_not_gt hw1
    have hnorm : IsPreconnected (norm '' prop52MaximalRoundRegion Ω) :=
      isPreconnected_connectedComponentIn.image norm continuous_norm.continuousOn
    have hOC : OrdConnected (norm '' prop52MaximalRoundRegion Ω) := isPreconnected_iff_ordConnected.mp hnorm
    have hleft : ‖w‖ ∈ norm '' prop52MaximalRoundRegion Ω := ⟨w, hw, rfl⟩
    have hright : (1 : ℝ) ∈ norm '' prop52MaximalRoundRegion Ω :=
      ⟨1, mem_connectedComponentIn h1, norm_one⟩
    apply hmin.2 ‖w‖
    refine ⟨⟨norm_nonneg _, hwle⟩, ?_⟩
    intro v hv
    have hvnorm : ‖v‖ ∈ norm '' prop52MaximalRoundRegion Ω :=
      hOC.out hleft hright ⟨hv.1.le, hv.2.le⟩
    obtain ⟨z, hz, hznorm⟩ := hvnorm
    exact prop52_maximalRoundRegion_subset Ω
      (prop52_maximalRoundRegion_equal_norm Ω hz hznorm.symm)

/-- Openness makes the actual inner-radius inequality strict. In particular
no extra boundary circle is added to the largest open round annulus. -/
theorem prop52_inner_radius_lt_norm_in_maximal
    (Ω : Set ℂ) (hΩ : IsOpen Ω) (h0 : (0 : ℂ) ∉ Ω)
    (h1 : (1 : ℂ) ∈ prop52RoundEnvelope Ω) {w : ℂ}
    (hw : w ∈ prop52MaximalRoundRegion Ω) : prop52InnerRadius Ω < ‖w‖ := by
  have hw0 : w ≠ 0 := by
    intro heq
    exact h0 (heq ▸ prop52_maximalRoundRegion_subset Ω hw)
  let f : ℝ → ℂ := fun s => (s : ℂ) * w
  have hf : Continuous f := Complex.continuous_ofReal.mul_const w
  have hpre : IsOpen (f ⁻¹' prop52MaximalRoundRegion Ω) :=
    (prop52_maximalRoundRegion_open Ω hΩ).preimage hf
  have hmem : (1 : ℝ) ∈ f ⁻¹' prop52MaximalRoundRegion Ω := by
    simpa only [f, mem_preimage, Complex.ofReal_one, one_mul] using hw
  obtain ⟨δ, hδ, hδsub⟩ := Metric.isOpen_iff.mp hpre 1 hmem
  let ε := min (δ / 2) (1 / 2)
  have hε : 0 < ε := lt_min (half_pos hδ) (by norm_num)
  have hεδ : ε < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
  let s := 1 - ε
  have hspos : 0 < s := by dsimp [s]; have := min_le_right (δ / 2) (1 / 2); dsimp [ε]; linarith
  have hs1 : s < 1 := by dsimp [s]; linarith
  have hsnear : s ∈ ball (1 : ℝ) δ := by
    rw [mem_ball, Real.dist_eq]
    have heq : s - 1 = -ε := by dsimp [s]; ring
    rw [heq, abs_neg, abs_of_pos hε]
    exact hεδ
  have hfs : f s ∈ prop52MaximalRoundRegion Ω := hδsub hsnear
  have hbound := prop52_inner_radius_le_norm_in_maximal Ω h1 hfs
  have hnorm : ‖f s‖ = s * ‖w‖ := by
    simp only [f, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hspos]
  exact hbound.trans_lt (hnorm.trans_lt (mul_lt_of_lt_one_left (norm_pos_iff.mpr hw0) hs1))

/-- Exact lower-boundary identification with the source r_n, not an
arbitrary comparable radius. This is conditional only on the explicit
full-unit-circle containment, whose eventual proof remains geometric work. -/
theorem prop52_maximal_round_inner_boundary_exact
    (Ω : Set ℂ) (hΩ : IsOpen Ω) (h0 : (0 : ℂ) ∉ Ω)
    (h1 : (1 : ℂ) ∈ prop52RoundEnvelope Ω) (w : ℂ) (hw1 : ‖w‖ ≤ 1) :
    w ∈ prop52MaximalRoundRegion Ω ↔ prop52InnerRadius Ω < ‖w‖ :=
  ⟨prop52_inner_radius_lt_norm_in_maximal Ω hΩ h0 h1,
    fun hw => prop52_inner_round_band_subset_maximal Ω h1 ⟨hw, hw1⟩⟩
end MCWDClassification

