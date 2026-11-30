module
public import MCWDClassification.DescendedRegularLeafCharts
public import Mathlib.Analysis.Real.Cardinality

@[expose] public section
open Set Function Metric
noncomputable section
namespace MCWDClassification

/-- A nonempty set with a real chart onto an open set is uncountable. -/
theorem not_countable_of_open_real_chart
    {X : Type*} [TopologicalSpace X] (S : Set X) (hne : S.Nonempty)
    (W : Set ℝ) (hW : IsOpen W) (e : S ≃ₜ W) : ¬ S.Countable := by
  intro hc
  let : Countable S := hc.to_subtype
  let : Countable W := e.surjective.countable
  have hcw : W.Countable := Set.to_countable W
  obtain ⟨x, hx⟩ := hne
  let a : W := e ⟨x, hx⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hW a.val a.property
  have hI : Icc (a.val - ε / 2) (a.val + ε / 2) ⊆ W := by
    intro t ht
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [ht.1, ht.2]
  have hle := Cardinal.Real.Icc_countable_iff.mp (hcw.mono hI)
  linarith

/-- Regular descended coordinate leaves are uncountable, via the existing
local real chart. This permits exclusion of countable orbit-coincidence
classes without assuming that distinct points remain distinct. -/
theorem descended_regular_levelComponent_not_countable
    {Y : Type*} [TopologicalSpace Y] (e : OpenPartialHomeomorph ℂ Y)
    (q : ℂ → ℂ) (u : Y → ℝ) (z : ℂ) (hz : z ∈ e.source)
    (hq : AnalyticAt ℂ q z) (hd : deriv q z ≠ 0)
    (hrel : ∀ a ∈ e.source, u (e a) = (q a).im) :
    ¬ (levelComponent u (e z)).Countable := by
  obtain ⟨V, _, hzV, W, hW, ⟨H⟩⟩ :=
    exists_descended_regular_leaf_real_chart e q u z hz hq hd hrel
  intro hc
  exact not_countable_of_open_real_chart (levelComponent u (e z) ∩ V)
    ⟨e z, mem_levelComponent u (e z), hzV⟩
    W hW H (hc.mono inter_subset_left)

end MCWDClassification
