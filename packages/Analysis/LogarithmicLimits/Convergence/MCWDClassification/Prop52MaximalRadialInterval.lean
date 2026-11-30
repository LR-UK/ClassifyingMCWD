module
public import MCWDClassification.Prop52ExactMaximalInnerRadius
public import MCWDClassification.Prop52RoundExponentialPreimages

@[expose] public section
open Set Function Filter Metric
open scoped Topology
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace MCWDClassification

/-- The constructed maximal round region is exactly a positive open radial
interval. The interval may have no finite upper endpoint, as in the parabolic
case; no artificial finite outer-radius hypothesis is introduced. -/
theorem prop52_maximal_round_radial_interval
    (Ω : Set ℂ) (hΩ : IsOpen Ω) (h0 : (0 : ℂ) ∉ Ω)
    (h1 : (1 : ℂ) ∈ prop52RoundEnvelope Ω) :
    ∃ J : Set ℝ, IsOpen J ∧ OrdConnected J ∧ J ⊆ Ioi 0 ∧ (1 : ℝ) ∈ J ∧
      prop52MaximalRoundRegion Ω = norm ⁻¹' J ∧
      J ∩ Iic 1 = Ioc (prop52InnerRadius Ω) 1 := by
  let J := norm '' prop52MaximalRoundRegion Ω
  have hpos : J ⊆ Ioi 0 := by
    rintro r ⟨w, hw, rfl⟩
    apply norm_pos_iff.mpr
    intro hw0
    exact h0 (hw0 ▸ prop52_maximalRoundRegion_subset Ω hw)
  have hOC : OrdConnected J := isPreconnected_iff_ordConnected.mp
    (isPreconnected_connectedComponentIn.image norm continuous_norm.continuousOn)
  have hpre : prop52MaximalRoundRegion Ω = norm ⁻¹' J := by
    ext w
    constructor
    · intro hw
      exact ⟨w, hw, rfl⟩
    · rintro ⟨v, hv, hvw⟩
      exact prop52_maximalRoundRegion_equal_norm Ω hv hvw.symm
  have hJo : IsOpen J := by
    apply isOpen_iff_mem_nhds.mpr
    intro r hr
    have hrpos : 0 < r := hpos hr
    have hrC : (r : ℂ) ∈ prop52MaximalRoundRegion Ω := by
      obtain ⟨w, hw, hwr⟩ := hr
      apply prop52_maximalRoundRegion_equal_norm Ω hw
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hrpos, hwr]
    let U : Set ℝ := Complex.ofReal ⁻¹' prop52MaximalRoundRegion Ω ∩ Ioi 0
    have hU : IsOpen U :=
      ((prop52_maximalRoundRegion_open Ω hΩ).preimage Complex.continuous_ofReal).inter isOpen_Ioi
    have hUr : r ∈ U := ⟨hrC, hrpos⟩
    apply mem_of_superset (hU.mem_nhds hUr)
    intro s hs
    refine ⟨(s : ℂ), hs.1, ?_⟩
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs.2]
  refine ⟨J, hJo, hOC, hpos, ⟨1, mem_connectedComponentIn h1, norm_one⟩, hpre, ?_⟩
  ext r
  constructor
  · rintro ⟨hr, hr1⟩
    obtain ⟨w, hw, hwr⟩ := hr
    exact ⟨hwr ▸ prop52_inner_radius_lt_norm_in_maximal Ω hΩ h0 h1 hw, hr1⟩
  · intro hr
    have hrpos : 0 < r := (prop52_inner_radius_is_minimum Ω).1.1.1.trans_lt hr.1
    refine ⟨⟨(r : ℂ), ?_, ?_⟩, hr.2⟩
    · apply prop52_inner_round_band_subset_maximal Ω h1
      change prop52InnerRadius Ω < ‖(r : ℂ)‖ ∧ ‖(r : ℂ)‖ ≤ 1
      simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hrpos] using And.intro hr.1 hr.2
    · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hrpos]

/-- A full unit circle in the open actual domain forces the ACTUAL source
inner radius strictly below1. Positivity of that inner radius is separate. -/
theorem prop52_inner_radius_lt_one_of_full_circle
    (Ω : Set ℂ) (hΩ : IsOpen Ω) (h0 : (0 : ℂ) ∉ Ω)
    (h1 : (1 : ℂ) ∈ prop52RoundEnvelope Ω) : prop52InnerRadius Ω < 1 := by
  simpa only [norm_one] using prop52_inner_radius_lt_norm_in_maximal Ω hΩ h0 h1 (mem_connectedComponentIn h1)

/-- The EXACT author's exponential preimage of the constructed maximal round
region is convex: a horizontal strip or half-plane, with no assumed kernel
convergence and no finite-upper-bound restriction. -/
theorem prop52_maximal_round_negative_exponential_preimage_convex
    (Ω : Set ℂ) (hΩ : IsOpen Ω) (h0 : (0 : ℂ) ∉ Ω)
    (h1 : (1 : ℂ) ∈ prop52RoundEnvelope Ω) (t : ℝ) (ht : 0 < t) :
    Convex ℝ ((fun ζ : ℂ => translationExp t (-ζ)) ⁻¹' prop52MaximalRoundRegion Ω) := by
  obtain ⟨J, hJo, hOC, _, _, hpre, _⟩ := prop52_maximal_round_radial_interval Ω hΩ h0 h1
  have hk : 0 ≤ 2 * Real.pi / t := (div_pos Real.two_pi_pos ht).le
  have hm : Monotone (fun s : ℝ => Real.exp ((2 * Real.pi / t) * s)) :=
    fun _ _ hxy => Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hxy hk)
  have hI : Convex ℝ {s : ℝ | Real.exp ((2 * Real.pi / t) * s) ∈ J} :=
    (hOC.preimage_mono hm).convex
  have heq : (fun ζ : ℂ => translationExp t (-ζ)) ⁻¹' prop52MaximalRoundRegion Ω =
      Complex.im ⁻¹' {s : ℝ | Real.exp ((2 * Real.pi / t) * s) ∈ J} := by
    rw [hpre]
    ext ζ
    simp only [mem_preimage, mem_ofPred_eq, norm_translationExp, Complex.neg_im, neg_mul_neg]
  rw [heq]
  exact hI.linear_preimage Complex.imCLM.toLinearMap

/-- The actual exponential preimage covers this maximal region exactly. -/
theorem prop52_maximal_round_negative_exponential_image
    (Ω : Set ℂ) (h0 : (0 : ℂ) ∉ Ω) (t : ℝ) (ht : t ≠ 0) :
    (fun ζ : ℂ => translationExp t (-ζ)) ''
      ((fun ζ : ℂ => translationExp t (-ζ)) ⁻¹' prop52MaximalRoundRegion Ω) = prop52MaximalRoundRegion Ω := by
  apply image_preimage_eq_of_subset
  intro w hw
  have hw0 : w ≠ 0 := by
    intro heq
    exact h0 (heq ▸ prop52_maximalRoundRegion_subset Ω hw)
  obtain ⟨ζ, hζ⟩ := exists_translationExp_preimage t ht w hw0
  exact ⟨-ζ, by simpa only [neg_neg] using hζ⟩

/-- The actual exponential preimage is simply connected, as required for
comparing it to the universal preimage of the same round annulus. -/
theorem prop52_maximal_round_negative_exponential_preimage_simplyConnected
    (Ω : Set ℂ) (hΩ : IsOpen Ω) (h0 : (0 : ℂ) ∉ Ω)
    (h1 : (1 : ℂ) ∈ prop52RoundEnvelope Ω) (t : ℝ) (ht : 0 < t) :
    SimplyConnectedSpace ((fun ζ : ℂ => translationExp t (-ζ)) ⁻¹' prop52MaximalRoundRegion Ω) := by
  have hconv := prop52_maximal_round_negative_exponential_preimage_convex Ω hΩ h0 h1 t ht
  have hnon : ((fun ζ : ℂ => translationExp t (-ζ)) ⁻¹' prop52MaximalRoundRegion Ω).Nonempty := by
    refine ⟨0, ?_⟩
    have heq : translationExp t (-(0 : ℂ)) = 1 := by simp [translationExp]
    change translationExp t (-(0 : ℂ)) ∈ prop52MaximalRoundRegion Ω
    rw [heq]
    exact mem_connectedComponentIn h1
  let : ContractibleSpace ((fun ζ : ℂ => translationExp t (-ζ)) ⁻¹' prop52MaximalRoundRegion Ω) :=
    hconv.contractibleSpace hnon
  infer_instance
end MCWDClassification


