module
public import MCWDClassification.DiscCoverBandCharts

@[expose] public section
open Set Function Filter Metric AreaDeficit.Surfaces
open scoped Topology Manifold
noncomputable section
namespace MCWDClassification

/-- One eventual index provides the regular lower and upper surface-band
charts at every projected point of a fixed smaller closed disc. The index
is independent of the band endpoints and the prescribed neighbourhood. -/
theorem eventually_projected_disc_band_charts
    {M : ℕ → Type*} [∀ n, TopologicalSpace (M n)]
    [∀ n, ChartedSpace ℂ (M n)] [∀ n, IsManifold 𝓘(ℂ) 1 (M n)]
    (p : ∀ n, DiscCover (M n)) (G : ℕ → unitDisc → unitDisc)
    (hG : ∀ n, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (G n))
    (hlim : TendstoLocallyUniformly G id atTop)
    (φ : ℂ → ℂ) (hφ : DifferentiableOn ℂ φ (ball (0 : ℂ) 1))
    (hi : InjOn φ (ball (0 : ℂ) 1))
    (u : ∀ n, M n → ℝ)
    (hu : ∀ n a, u n ((p n).projection a) = (φ (G n a : ℂ)).im)
    {R : ℝ} (hR : R < 1) :
    ∀ᶠ n in atTop, ∀ x ∈ (p n).projection '' {a : unitDisc | ‖(a : ℂ)‖ ≤ R},
      ∀ l r : ℝ, l < r → ∀ U : Set (M n), IsOpen U → x ∈ U →
      (u n x = l → ∃ V : Set (M n), IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧
        ∃ W : Set ℂ, IsOpen W ∧
          ∃ H : ↥({y | l ≤ u n y ∧ u n y ≤ r} ∩ V) ≃ₜ ↥(W ∩ {w | l ≤ w.im}),
            ∀ y, (H y : ℂ).im = u n y) ∧
      (u n x = r → ∃ V : Set (M n), IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧
        ∃ W : Set ℂ, IsOpen W ∧
          ∃ H : ↥({y | l ≤ u n y ∧ u n y ≤ r} ∩ V) ≃ₜ ↥(W ∩ {w | w.im ≤ r}),
            ∀ y, (H y : ℂ).im = u n y) := by
  let g : ℕ → ℂ → ℂ := fun n => planeExtension (fun a => (G n a : ℂ))
  have hg : ∀ n, DifferentiableOn ℂ (g n) (ball (0 : ℂ) 1) := fun n =>
    planeExtension_differentiableOn ((mdifferentiable_subtype_val unitDisc).comp (hG n))
  have ht : TendstoLocallyUniformlyOn g id atTop (ball (0 : ℂ) 1) := by
    apply ((locallyUniform_disc_iff_planeExtension G id).mp hlim).congr_right
    intro x hx
    exact planeExtension_coe (fun a : unitDisc => (a : ℂ)) ⟨x, hx⟩
  have hm : ∀ n, MapsTo (g n) (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := by
    intro n x hx
    have heq := planeExtension_coe (fun a : unitDisc => (G n a : ℂ)) (⟨x, hx⟩ : unitDisc)
    change planeExtension (fun a : unitDisc => (G n a : ℂ)) (⟨x, hx⟩ : unitDisc) ∈ ball (0 : ℂ) 1
    rw [heq]
    exact (G n ⟨x, hx⟩).property
  have hdescent : ∀ n a, u n ((p n).projection a) = ((φ ∘ g n) (a : ℂ)).im := by
    intro n a
    simpa only [Function.comp_apply, g, planeExtension_coe] using hu n a
  filter_upwards [eventually_coordinate_deriv_ne_zero_on_closedDisc g hg ht hm φ hφ hi hR]
    with n hn
  rintro x ⟨a, ha, rfl⟩ l r hlr U hU hxU
  have haR : (a : ℂ) ∈ closedBall (0 : ℂ) R := mem_closedBall_zero_iff.mpr ha
  have hq : AnalyticAt ℂ (φ ∘ g n) (a : ℂ) :=
    (hφ.comp (hg n) (hm n)).analyticAt (isOpen_ball.mem_nhds a.property)
  constructor
  · intro hlevel
    exact disc_cover_regular_lower_band_chart (p n) (φ ∘ g n) (u n) a hq
      (hn a haR) (hdescent n) hlr hlevel U hU hxU
  · intro hlevel
    exact disc_cover_regular_upper_band_chart (p n) (φ ∘ g n) (u n) a hq
      (hn a haR) (hdescent n) hlr hlevel U hU hxU

end MCWDClassification
