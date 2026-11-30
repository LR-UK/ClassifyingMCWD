module
public import MCWDClassification.AhlforsAttachedCapRemoval
public import MCWDClassification.AhlforsUniformPolygonalCaps

@[expose] public section
noncomputable section
open Set Metric
open scoped ENNReal NNReal
namespace MCWDClassification

/-- The actual inverse-chart closing chord is on the original domain boundary.
The metric smallness and local axis identity prove this, rather than assume it. -/
theorem chartCrosscut_closing_chord_subset_frontier {U V : Set ℂ}
    {e : ℂ ≃ₜ ℂ} {p q : ℂ} {γ : Path p q} {K : NNReal} {L R : ℝ}
    (hK : LipschitzWith K e.symm) (hL : 0 ≤ L)
    (hvar : eVariationOn (γ.map e.continuous) univ ≤ ENNReal.ofReal L)
    (hp : (e p).im = 0) (hq : (e q).im = 0)
    (hsmall : (K:ℝ)*L < R) (hwindow : ball p R ⊆ V)
    (haxis : ∀ z ∈ V,z ∈ frontier U ↔ (e z).im = 0) :
    e.symm '' range (Path.segment (e p) (e q)) ⊆ frontier U := by
  intro z hz
  have hzS : z ∈ chartCrosscutBoundary e γ := Or.inr hz
  have hzV : z ∈ V := hwindow (mem_ball.mpr
    ((mem_closedBall.mp (chartCrosscut_fill_subset_closedBall hK hL hvar
      (ComplexApproximation.subset_fill _ hzS))).trans_lt hsmall))
  apply (haxis z hzV).mpr
  rcases hz with ⟨w,⟨t,rfl⟩,rfl⟩
  rw [e.apply_symm_apply,Path.segment_apply,AffineMap.lineMap_apply_module]
  simp [hp,hq]

/-- For a genuine relative crosscut, the boundary portion in the domain is
exactly its open arc, once the actual closing chord is on the frontier. -/
theorem domain_inter_chartCrosscutBoundary_eq_open_arc {U : Set ℂ}
    {e : ℂ ≃ₜ ℂ} {p q : ℂ} {γ : Path p q}
    (hU : IsOpen U) (hp : p ∈ frontier U) (hq : q ∈ frontier U)
    (hγU : ∀ t : unitInterval,t ≠ 0 → t ≠ 1 → γ t ∈ U)
    (hchord : e.symm '' range (Path.segment (e p) (e q)) ⊆ frontier U) :
    U ∩ chartCrosscutBoundary e γ = γ '' Ioo (0:unitInterval) 1 := by
  have hnot : ∀ z ∈ frontier U,z ∉ U := by
    intro z hz
    simpa [hU.interior_eq] using hz.2
  ext z
  constructor
  · rintro ⟨hzU,hz⟩
    rcases hz with ⟨t,rfl⟩ | hz
    · have ht0 : t ≠ 0 := by intro ht; subst t; exact hnot p hp (by simpa using hzU)
      have ht1 : t ≠ 1 := by intro ht; subst t; exact hnot q hq (by simpa using hzU)
      exact ⟨t,⟨lt_of_le_of_ne (show (0:unitInterval) ≤ t from bot_le) (Ne.symm ht0),
        lt_of_le_of_ne (show t ≤ (1:unitInterval) from le_top) ht1⟩,rfl⟩
    · exact (hnot z (hchord hz) hzU).elim
  · rintro ⟨t,ht,rfl⟩
    exact ⟨hγU t (ne_of_gt ht.1) (ne_of_lt ht.2),Or.inl ⟨t,rfl⟩⟩

/-- Removing the actual short chart cap leaves a preconnected remainder.
All relative-boundary connectedness and cap-location obligations are derived
from the same ordinary crosscut, chart and metric hypotheses. -/
theorem short_crosscut_cap_remainder_preconnected {U V : Set ℂ} {e : ℂ ≃ₜ ℂ}
    {K K' : NNReal} {δ L : ℝ} {p q : ℂ} {γ : Path p q}
    (hU : IsOpen U) (hcU : IsConnected U)
    (hK : LipschitzWith K e) (hKi : LipschitzWith K' e.symm)
    (haxis : ∀ z ∈ V,z ∈ frontier U ↔ (e z).im = 0)
    (hside : ∀ z ∈ V,z ∈ U ↔ 0 < (e z).im)
    (hp : p ∈ frontier U) (hq : q ∈ frontier U)
    (hγ : Function.Injective γ)
    (hγU : ∀ t : unitInterval,t ≠ 0 → t ≠ 1 → γ t ∈ U)
    (hL : 0 ≤ L) (hL1 : L ≤ 1) (hLδ : L < δ)
    (hvar : eVariationOn γ univ ≤ ENNReal.ofReal L)
    (hball : ball p δ ⊆ V) (hsmall : (K':ℝ)*((K:ℝ)*L) < δ) :
    IsPreconnected (U \ ComplexApproximation.fill (chartCrosscutBoundary e γ)) := by
  obtain ⟨hJordan,hcap,_⟩ := short_crosscut_cap_in_metric_window hK hKi haxis hside
    hp hq hγ hγU hL hL1 hLδ hvar hball hsmall
  have hrange := path_range_subset_of_variation_ball hL hLδ hvar hball
  have hp0 := (haxis p (hrange ⟨0,γ.source⟩)).mp hp
  have hq0 := (haxis q (hrange ⟨1,γ.target⟩)).mp hq
  have hchord := chartCrosscut_closing_chord_subset_frontier hKi
    (mul_nonneg K.coe_nonneg hL) (mapped_path_variation_le_of_lipschitz hK hvar)
    hp0 hq0 hsmall hball haxis
  apply isPreconnected_domain_sdiff_filled_jordan_cap hU hcU hJordan _ hcap
  rw [domain_inter_chartCrosscutBoundary_eq_open_arc hU hp hq hγU hchord]
  exact (isConnected_Ioo (show (0:unitInterval) < 1 from zero_lt_one)).image γ
    γ.continuous.continuousOn

end MCWDClassification
