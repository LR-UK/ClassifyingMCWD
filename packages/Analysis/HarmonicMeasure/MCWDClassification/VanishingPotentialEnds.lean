module
public import MCWDClassification.EscapingCurveEnds
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

@[expose] public section
open Set Filter MeasureTheory
open scoped Topology
namespace MCWDClassification

/-- A positive continuous observable tending to zero forces escape from
 every compact set. The statement works along any parameter filter. -/
theorem escapes_compacts_of_positive_tendsto_zero
    {A X : Type*} [TopologicalSpace X] (v : X → ℝ)
    (hv : Continuous v) (hpos : ∀ x, 0 < v x)
    (γ : A → X) (l : Filter A)
    (hlim : Tendsto (v ∘ γ) l (𝓝 0)) :
    ∀ K, IsCompact K → ∀ᶠ a in l, γ a ∉ K := by
  intro K hK
  rcases K.eq_empty_or_nonempty with rfl | hne
  · simp
  · obtain ⟨x, hx, hmin⟩ := hK.exists_isMinOn hne hv.continuousOn
    have he : ∀ᶠ a in l, v (γ a) < v x := hlim.eventually (gt_mem_nhds (hpos x))
    filter_upwards [he] with a ha
    intro haK
    exact (not_lt_of_ge (hmin haK)) ha

/-- A continuous curve along which a positive continuous observable vanishes
 determines a unique component-based end. -/
theorem existsUnique_end_of_positive_tendsto_zero
    {X : Type*} [TopologicalSpace X] (v : X → ℝ)
    (hv : Continuous v) (hpos : ∀ x, 0 < v x)
    (γ : C(ℝ, X)) (hlim : Tendsto (v ∘ γ) atTop (𝓝 0)) :
    ∃! e : SurfaceEnd X, SurfaceEnd.TendsToEnd γ e := by
  exact SurfaceEnd.existsUnique_end_of_escaping_curve γ
    (escapes_compacts_of_positive_tendsto_zero v hv hpos γ atTop hlim)

/-- Almost-everywhere scalar vanishing yields almost-everywhere end approach
 for continuous curves. This is a transfer theorem, not a claim that the
 analytic vanishing hypothesis has been established. -/
theorem ae_unique_end_of_positive_tendsto_zero
    {B X : Type*} [MeasurableSpace B] [TopologicalSpace X]
    (μ : Measure B) (v : X → ℝ) (hv : Continuous v)
    (hpos : ∀ x, 0 < v x) (γ : B → C(ℝ, X))
    (hlim : ∀ᵐ b ∂μ, Tendsto (v ∘ γ b) atTop (𝓝 0)) :
    ∀ᵐ b ∂μ, ∃! e : SurfaceEnd X, SurfaceEnd.TendsToEnd (γ b) e := by
  filter_upwards [hlim] with b hb
  exact existsUnique_end_of_positive_tendsto_zero v hv hpos (γ b) hb

end MCWDClassification
