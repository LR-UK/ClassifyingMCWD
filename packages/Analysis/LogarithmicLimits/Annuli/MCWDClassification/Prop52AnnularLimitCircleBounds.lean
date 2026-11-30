module
public import MCWDClassification.Prop52NormalizedAnnularLimitClassification

/-! The compact-circle consequence of the classified annular limit.
The subsequent universal-collar argument uses this on its actual bad
sequence; no circle estimate is added as an assumption there. -/
@[expose] public section
open Set Filter Metric Complex OnePoint
open scoped Topology
noncomputable section
namespace MCWDClassification
open NoWanderingDomains

/-- A complex locally uniform limit whose modulus is one on a compact
marked set gives uniform fixed radial bounds on that set eventually. -/
theorem eventually_norm_bounds_on_compact_unit_limit
    {X : Type*} [TopologicalSpace X] {F : ℕ → X → ℂ} {G : X → ℂ}
    (hconv : TendstoLocallyUniformly F G atTop) {K : Set X} (hK : IsCompact K)
    (hunit : ∀ z ∈ K, ‖G z‖ = 1) :
    ∀ᶠ n in atTop, ∀ z ∈ K, (1 : ℝ)/2 < ‖F n z‖ ∧ ‖F n z‖ < 2 := by
  have hu : TendstoUniformlyOn F G atTop K :=
    (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK).mp
      hconv.tendstoLocallyUniformlyOn
  filter_upwards [(Metric.tendstoUniformlyOn_iff.mp hu) ((1 : ℝ)/2) (by norm_num)] with n hn
  intro z hz
  have hd := hn z hz
  have hlo := norm_sub_norm_le (G z) (F n z)
  have hhi := norm_sub_norm_le (F n z) (G z)
  rw [← dist_eq_norm] at hlo hhi
  rw [hunit z hz] at hlo hhi
  rw [dist_comm (F n z) (G z)] at hhi
  constructor <;> linarith

/-- The identity/inversion alternatives both have unit modulus on the
unit circle, so they give the same eventual radial collar bound. -/
theorem eventually_unit_circle_bounds_of_classified_annular_limit
    {f : ℕ → ℂ → ℂ} (g : C(({0}ᶜ : Set ℂ), (OnePoint ℂ)))
    (hconv : TendstoLocallyUniformly (fun n (z : ({0}ᶜ : Set ℂ)) =>
      ((f n z : ℂ) : (OnePoint ℂ))) g atTop)
    (hclass : (∀ z : ({0}ᶜ : Set ℂ), g z = ((z : ℂ) : (OnePoint ℂ))) ∨
      (∀ z : ({0}ᶜ : Set ℂ), g z = (((z : ℂ)⁻¹ : ℂ) : (OnePoint ℂ))))
    {K : Set ({0}ᶜ : Set ℂ)} (hK : IsCompact K)
    (hunit : ∀ z ∈ K, ‖(z : ℂ)‖ = 1) :
    ∀ᶠ n in atTop, ∀ z ∈ K, (1 : ℝ)/2 < ‖f n z‖ ∧ ‖f n z‖ < 2 := by
  have hfinite : ∀ z, g z ≠ ∞ := by
    intro z
    rcases hclass with h | h
    · rw [h]; exact OnePoint.coe_ne_infty _
    · rw [h]; exact OnePoint.coe_ne_infty _
  have hc : TendstoLocallyUniformly (fun n (z : ({0}ᶜ : Set ℂ)) => f n z)
      (fun z => chartFiniteMap (g z)) atTop := by
    simpa only [chartFiniteMap] using finiteChart_locallyUniform_on_punctured_plane
      (F := fun n z => ((f n z : ℂ) : (OnePoint ℂ))) g hconv hfinite
  apply eventually_norm_bounds_on_compact_unit_limit hc hK
  intro z hz
  rcases hclass with h | h
  · simpa only [h, chartFiniteMap] using hunit z hz
  · simp only [h, chartFiniteMap, norm_inv, hunit z hz, inv_one]

end MCWDClassification

