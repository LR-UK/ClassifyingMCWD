module
public import MCWDClassification.Prop52WindingStabilityReuse
public import MCWDClassification.Prop52NormalizedAnnularLimitClassification

/-! Riemann Dynamics winding stability applied to actual annular limits.
The index identification follows from the proved identity/inversion limit. -/
@[expose] public section
open Set Filter Metric Function Complex OnePoint unitInterval
open scoped Topology
noncomputable section
namespace MCWDClassification
open RiemannDynamics NoWanderingDomains

/-- Complex locally uniform convergence on C* to an integral exponential
core model preserves the actual continuous core loop's winding eventually. -/
theorem eventually_winding_eq_of_locallyUniform_circle_readings
    {f : ℕ → ℂ → ℂ} {G : ({0}ᶜ : Set ℂ) → ℂ}
    (hconv : TendstoLocallyUniformly (fun n (z : ({0}ᶜ : Set ℂ)) => f n z) G atTop)
    (γ : ℕ → C(I, ℂ))
    (hmodel : ∀ n t, γ n t = f n (Complex.exp (2*Real.pi*Complex.I*(t : ℝ))))
    (j : ℤ)
    (hGmodel : ∀ t : I, G ⟨Complex.exp (2*Real.pi*Complex.I*(t : ℝ)), Complex.exp_ne_zero _⟩ =
      Complex.exp (2*Real.pi*Complex.I*(j : ℂ)*(t : ℝ))) :
    ∀ᶠ n in atTop, windingNumber (γ n) 0 = j := by
  let E : I → ({0}ᶜ : Set ℂ) := fun t =>
    ⟨Complex.exp (2*Real.pi*Complex.I*(t : ℝ)), Complex.exp_ne_zero _⟩
  have hE : Continuous E := by fun_prop
  have hc := hconv.comp E hE
  have hu : TendstoUniformlyOn (fun n t => f n (E t)) (G ∘ E) atTop univ :=
    (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact isCompact_univ).mp
      hc.tendstoLocallyUniformlyOn
  filter_upwards [(Metric.tendstoUniformlyOn_iff.mp hu) 1 zero_lt_one] with n hn
  have he : Complex.exp (2*Real.pi*Complex.I) = 1 :=
    Complex.exp_eq_one_iff.mpr ⟨1, by simp⟩
  have hcl : γ n 0 = γ n 1 := by simp [hmodel, he]
  apply windingNumber_eq_integer_of_near_exponential_loop (γ n) hcl j
  intro t
  have hh := hn t (mem_univ t)
  change dist (G (E t)) (f n (E t)) < 1 at hh
  rw [dist_eq_norm, norm_sub_rev] at hh
  change ‖f n (Complex.exp (2*Real.pi*Complex.I*(t : ℝ))) -
    G ⟨Complex.exp (2*Real.pi*Complex.I*(t : ℝ)), Complex.exp_ne_zero _⟩‖ < 1 at hh
  rw [← hmodel n t, hGmodel t] at hh
  exact hh

/-- The actual classified identity/inversion limit makes the core winding
one or minus one eventually. This discharges nonzero winding from the
normalized separated maps rather than assuming it. -/
theorem eventually_winding_one_or_neg_one_of_classified_limit
    {f : ℕ → ℂ → ℂ} (g : C(({0}ᶜ : Set ℂ), (OnePoint ℂ)))
    (hconv : TendstoLocallyUniformly (fun n (z : ({0}ᶜ : Set ℂ)) =>
      ((f n z : ℂ) : (OnePoint ℂ))) g atTop)
    (hclass : (∀ z : ({0}ᶜ : Set ℂ), g z = ((z : ℂ) : (OnePoint ℂ))) ∨
      (∀ z : ({0}ᶜ : Set ℂ), g z = (((z : ℂ)⁻¹ : ℂ) : (OnePoint ℂ))))
    (γ : ℕ → C(I, ℂ))
    (hmodel : ∀ n t, γ n t = f n (Complex.exp (2*Real.pi*Complex.I*(t : ℝ)))) :
    (∀ᶠ n in atTop, windingNumber (γ n) 0 = 1) ∨
      (∀ᶠ n in atTop, windingNumber (γ n) 0 = -1) := by
  have hfinite : ∀ z, g z ≠ ∞ := by
    intro z
    rcases hclass with h | h
    · rw [h]; exact OnePoint.coe_ne_infty _
    · rw [h]; exact OnePoint.coe_ne_infty _
  have hc : TendstoLocallyUniformly (fun n (z : ({0}ᶜ : Set ℂ)) => f n z)
      (fun z => NoWanderingDomains.chartFiniteMap (g z)) atTop := by
    simpa only [NoWanderingDomains.chartFiniteMap] using finiteChart_locallyUniform_on_punctured_plane
      (F := fun n z => ((f n z : ℂ) : (OnePoint ℂ))) g hconv hfinite
  rcases hclass with h | h
  · apply Or.inl
    apply eventually_winding_eq_of_locallyUniform_circle_readings hc γ hmodel 1
    intro t
    simp only [h, NoWanderingDomains.chartFiniteMap, Int.cast_one, mul_one]
  · apply Or.inr
    apply eventually_winding_eq_of_locallyUniform_circle_readings hc γ hmodel (-1)
    intro t
    simp only [h, NoWanderingDomains.chartFiniteMap]
    rw [← Complex.exp_neg]
    congr 1
    push_cast
    ring

end MCWDClassification

