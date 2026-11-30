module
public import MCWDClassification.AnalyticParallelBankMetricControl
@[expose] public section
noncomputable section
open Set Function Metric MeasureTheory
open scoped ENNReal
namespace MCWDClassification

/-- A compact genuine inverse-axis edge has arbitrarily close, pairwise
DISJOINT actual analytic parallel banks. Each bank's spherical variation is
at most the ORIGINAL edge speed integral plus an arbitrarily small explicit
error. Signed coordinates and regularity are derived, so two slit sides can
be realized separately without collapsing their physical multiplicity. -/
theorem inverse_axis_parallel_banks_variation_control
    (e : OpenPartialHomeomorph ℂ ℂ) (hei : AnalyticOnNhd ℂ e.symm e.target)
    {d a b : ℝ} (hd : d ≠ 0) (hab : a ≤ b)
    (htarget : ∀ t ∈ Icc a b,inverseAxisOffsetCoord d 0 t ∈ e.target)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ η : ℝ,0 < η ∧
      (∀ h : ℝ,|h| ≤ η → AnalyticOnNhd ℝ (inverseAxisBank e d h) (Icc a b) ∧
        InjOn (inverseAxisBank e d h) (Icc a b) ∧
        (∀ t ∈ Icc a b,inverseAxisBank e d h t ∈ e.source ∧
          deriv (inverseAxisBank e d h) t ≠ 0 ∧
          (e (inverseAxisBank e d h t)).re = h ∧
          dist (inverseAxisBank e d h t) (inverseAxisBank e d 0 t) < ε) ∧
        eVariationOn (fun t => NoWanderingDomains.stereoEmbed (inverseAxisBank e d h t : OnePoint ℂ))
          (Icc a b) ≤
          (∫⁻ t in Ioo a b,ENNReal.ofReal
            (2*‖deriv (inverseAxisBank e d 0) t‖/(1+‖inverseAxisBank e d 0 t‖^2))) +
            ENNReal.ofReal (ε*(b-a))) ∧
      ∀ h k : ℝ,|h| ≤ η → |k| ≤ η → h ≠ k →
        Disjoint ((inverseAxisBank e d h) '' Icc a b) ((inverseAxisBank e d k) '' Icc a b) := by
  obtain ⟨η,hη,htargetBank,hbanks,hdis⟩ :=
    inverse_axis_parallel_banks_uniform_spherical_control e hei hd htarget hε
  refine ⟨η,hη,?_,hdis⟩
  intro h hh
  obtain ⟨ha,hi,hdata⟩ := hbanks h hh
  refine ⟨ha,hi,?_,?_⟩
  · intro t ht
    obtain ⟨hd,hcoord,hclose,_⟩ := hdata t ht
    exact ⟨e.map_target (htargetBank h hh t ht),hd,
      by rw [hcoord];exact inverseAxisOffsetCoord_re d h t,hclose⟩
  · apply (analytic_spherical_edge_variation_le_speed_integral hab ha).trans
    let sh := fun t : ℝ => 2*‖deriv (inverseAxisBank e d h) t‖/(1+‖inverseAxisBank e d h t‖^2)
    let s₀ := fun t : ℝ => 2*‖deriv (inverseAxisBank e d 0) t‖/(1+‖inverseAxisBank e d 0 t‖^2)
    have hbound : ∀ t ∈ Ioo a b,ENNReal.ofReal (sh t) ≤ ENNReal.ofReal (s₀ t)+ENNReal.ofReal ε := by
      intro t ht
      have hs := (hdata t (Ioo_subset_Icc_self ht)).2.2.2
      have hs' : sh t ≤ s₀ t+ε := by
        have hlt := (abs_lt.mp hs).2
        dsimp only [sh,s₀]
        linarith
      rw [← ENNReal.ofReal_add (show 0 ≤ s₀ t by dsimp [s₀];positivity) hε.le]
      exact ENNReal.ofReal_le_ofReal hs'
    calc
      (∫⁻ t in Ioo a b,ENNReal.ofReal (sh t)) ≤
          ∫⁻ t in Ioo a b,(ENNReal.ofReal (s₀ t)+ENNReal.ofReal ε) :=
        setLIntegral_mono' measurableSet_Ioo hbound
      _ = (∫⁻ t in Ioo a b,ENNReal.ofReal (s₀ t))+ENNReal.ofReal (ε*(b-a)) := by
        rw [lintegral_add_right _ measurable_const,lintegral_const]
        simp only [Measure.restrict_apply_univ,Real.volume_Ioo,ENNReal.ofReal_mul hε.le]
end MCWDClassification
