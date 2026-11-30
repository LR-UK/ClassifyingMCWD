module
public import MCWDClassification.Prop52VaryingImageStability
public import MCWDClassification.Prop52AnnularLimitCircleBounds

@[expose] public section
open Set Filter Function Metric Complex OnePoint
open scoped Topology
noncomputable section
namespace MCWDClassification
open NoWanderingDomains

/-- A classified identity/inversion limit exhausts every compact subset
of the actual punctured target plane by images of the varying domains.
This is proved by the existing Rouché inverse stability argument. -/
theorem prop52_compact_image_kernel_of_classified_limit
    (f : ℕ → ℂ → ℂ) (D : ℕ → Set ℂ)
    (hf : ∀ n, AnalyticOnNhd ℂ (f n) (D n))
    (hD : ∀ L : Set ℂ, IsCompact L → L ⊆ ({0}ᶜ : Set ℂ) →
      ∀ᶠ n in atTop, L ⊆ D n)
    (g : C(({0}ᶜ : Set ℂ), (OnePoint ℂ)))
    (hconv : TendstoLocallyUniformly (fun n (z : ({0}ᶜ : Set ℂ)) =>
      ((f n z : ℂ) : (OnePoint ℂ))) g atTop)
    (hclass : (∀ z : ({0}ᶜ : Set ℂ), g z = ((z : ℂ) : (OnePoint ℂ))) ∨
      (∀ z : ({0}ᶜ : Set ℂ), g z = (((z : ℂ)⁻¹ : ℂ) : (OnePoint ℂ))))
    (K : Set ℂ) (hK : IsCompact K) (hKU : K ⊆ ({0}ᶜ : Set ℂ)) :
    ∀ᶠ n in atTop, K ⊆ f n '' D n := by
  have hfinite : ∀ z, g z ≠ ∞ := by
    intro z
    rcases hclass with h | h
    · rw [h]; exact OnePoint.coe_ne_infty _
    · rw [h]; exact OnePoint.coe_ne_infty _
  have hc : TendstoLocallyUniformly (fun n (z : ({0}ᶜ : Set ℂ)) => f n z)
      (fun z => chartFiniteMap (g z)) atTop := by
    simpa only [chartFiniteMap] using finiteChart_locallyUniform_on_punctured_plane
      (F := fun n z => ((f n z : ℂ) : (OnePoint ℂ))) g hconv hfinite
  have hU : IsOpen ({0}ᶜ : Set ℂ) := isClosed_singleton.isOpen_compl
  rcases hclass with h | h
  · have hid : TendstoLocallyUniformlyOn f id atTop ({0}ᶜ : Set ℂ) := by
      rw [tendstoLocallyUniformlyOn_iff_tendstoLocallyUniformly_comp_coe]
      simpa only [h, chartFiniteMap, Function.comp_def, id_eq] using hc
    filter_upwards [prop52_compact_source_inverse_stability_varying_domains hU f id D hf hD
      analyticOnNhd_id (injective_id.injOn) hid K hK hKU 1 zero_lt_one] with n hn
    intro w hw
    obtain ⟨v, hv, heq, _⟩ := hn w hw
    exact ⟨v, hv, heq⟩
  · have hinv : TendstoLocallyUniformlyOn f (fun z : ℂ => z⁻¹) atTop ({0}ᶜ : Set ℂ) := by
      rw [tendstoLocallyUniformlyOn_iff_tendstoLocallyUniformly_comp_coe]
      simpa only [h, chartFiniteMap, Function.comp_def] using hc
    let L : Set ℂ := Inv.inv '' K
    have hL : IsCompact L := hK.image_of_continuousOn (continuousOn_inv₀.mono hKU)
    have hLU : L ⊆ ({0}ᶜ : Set ℂ) := by
      rintro w ⟨v, hv, rfl⟩
      exact inv_ne_zero (hKU hv)
    have hana : AnalyticOnNhd ℂ (fun z : ℂ => z⁻¹) ({0}ᶜ : Set ℂ) :=
      fun z hz => analyticAt_inv hz
    filter_upwards [prop52_compact_source_inverse_stability_varying_domains hU f
      (fun z : ℂ => z⁻¹) D hf hD hana (inv_injective.injOn) hinv L hL hLU 1 zero_lt_one]
      with n hn
    intro w hw
    obtain ⟨v, hv, heq, _⟩ := hn w⁻¹ ⟨w, hw, rfl⟩
    exact ⟨v, hv, by simpa only [inv_inv] using heq⟩
end MCWDClassification
