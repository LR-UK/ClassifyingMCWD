module
public import MCWDClassification.AnalyticAnnularArcs
public import MCWDClassification.TranslationModels

@[expose] public section
open Set Function Filter Metric AreaDeficit.Surfaces
open scoped Topology Manifold
noncomputable section
namespace MCWDClassification

/-- Joining arcs for actual deck transformations and the translation
model of the limit group. Their projections have equal endpoints, as in
Theorem 4.7, original lines 912--918. Simplicity of the projected leaf is
not asserted by this intermediate statement. -/
theorem exists_analytic_translation_deck_joining_arcs
    {M : ℕ → Type*} [∀ n, TopologicalSpace (M n)]
    [∀ n, ChartedSpace ℂ (M n)] [∀ n, IsManifold 𝓘(ℂ) 1 (M n)]
    (p : ∀ n, DiscCover (M n))
    (G : ℕ → unitDisc → unitDisc)
    (hhol : ∀ n, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (G n))
    (hG : TendstoLocallyUniformly G id atTop)
    (H : ClosedSubgroup DiscAut) (Ω : Set ℂ) (hΩ : Convex ℝ Ω)
    (hmodel : ConformallyConjugateToTranslations H Ω)
    (Ψ : ∀ n, discDeckGroup (p n) →* H)
    (hΨ : ∀ n γ z, G n (γ.val.val z) = (Ψ n γ).val.val (G n z))
    (e : ∀ n, discDeckGroup (p n))
    (he : Tendsto (fun n => (e n).val) atTop (𝓝 1))
    (hne : ∀ᶠ n in atTop, e n ≠ 1) :
    ∃ φ ψ : ℂ → ℂ,
      AnalyticOnNhd ℂ φ (ball (0 : ℂ) 1) ∧ AnalyticOnNhd ℂ ψ Ω ∧
      (∀ z ∈ ball (0 : ℂ) 1, ψ (φ z) = z) ∧
      ∀ (K : Set unitDisc), IsCompact K → ∀ r R : ℝ,
        0 ≤ r → r < R → R < 1 → (∀ z ∈ K, (z : ℂ) ∈ ball (0 : ℂ) r) →
        ∀ᶠ n in atTop, ∀ z ∈ K,
          ∃ β : C(Icc (0 : ℝ) 1, unitDisc), Injective β ∧
            β ⟨0, by simp⟩ = z ∧ β ⟨1, by simp⟩ = (e n).val.val z ∧
            (∀ t, ‖(β t : ℂ)‖ ≤ R) ∧
            (∀ t, (φ (G n (β t) : ℂ)).im = (φ (G n z : ℂ)).im) ∧
            (e n).val.val z ∈ levelComponent (fun a => (φ (G n a : ℂ)).im) z ∧
            (p n).projection (β ⟨0, by simp⟩) =
              (p n).projection (β ⟨1, by simp⟩) ∧
            AnalyticOn ℝ (fun s => (β (projIcc 0 1 (by norm_num) s) : ℂ))
              (Icc (0 : ℝ) 1) := by
  obtain ⟨φ, ψ, hφ, hψ, hmφ, hmψ, hl, hr, htrans, hfull⟩ := hmodel
  refine ⟨φ, ψ, hφ, hψ, hl, ?_⟩
  intro K hK r R hr0 hrR hR hKr
  have hfree : ∀ᶠ n in atTop, ∀ z : unitDisc, (e n).val.val z ≠ z :=
    hne.mono (fun n hn z => discDeckGroup_fixed_point_free (p n) (e n) hn z)
  have hlevel : ∀ᶠ n in atTop, ∀ z : unitDisc,
      (φ (G n z : ℂ)).im = (φ (G n ((e n).val.val z) : ℂ)).im :=
    Eventually.of_forall (fun n z => imaginary_level_eq_of_translation_equivariance
      H φ htrans (G n) (e n).val (Ψ n (e n)) (hΨ n (e n)) z)
  have ha := eventually_analytic_annular_coordinate_arcs G hhol hG (fun n => (e n).val) he
    hfree Ω hΩ φ ψ hφ.differentiableOn hψ.continuousOn hmφ hmψ hl hr
    Complex.imCLM.toLinearMap hlevel K hK hr0 hrR hR hKr
  filter_upwards [ha] with n hn
  intro z hz
  obtain ⟨β, hi, h0, h1, hb, hlev, hleaf, _, hanalytic⟩ := hn z hz
  refine ⟨β, hi, h0, h1, hb, hlev, hleaf, ?_, hanalytic⟩
  rw [h0, h1]
  exact ((e n).property z).symm

theorem exists_translation_deck_joining_arcs
    {M : ℕ → Type*} [∀ n, TopologicalSpace (M n)]
    [∀ n, ChartedSpace ℂ (M n)] [∀ n, IsManifold 𝓘(ℂ) 1 (M n)]
    (p : ∀ n, DiscCover (M n))
    (G : ℕ → unitDisc → unitDisc)
    (hhol : ∀ n, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (G n))
    (hG : TendstoLocallyUniformly G id atTop)
    (H : ClosedSubgroup DiscAut) (Ω : Set ℂ) (hΩ : Convex ℝ Ω)
    (hmodel : ConformallyConjugateToTranslations H Ω)
    (Ψ : ∀ n, discDeckGroup (p n) →* H)
    (hΨ : ∀ n γ z, G n (γ.val.val z) = (Ψ n γ).val.val (G n z))
    (e : ∀ n, discDeckGroup (p n))
    (he : Tendsto (fun n => (e n).val) atTop (𝓝 1))
    (hne : ∀ᶠ n in atTop, e n ≠ 1) :
    ∃ φ ψ : ℂ → ℂ,
      AnalyticOnNhd ℂ φ (ball (0 : ℂ) 1) ∧ AnalyticOnNhd ℂ ψ Ω ∧
      (∀ z ∈ ball (0 : ℂ) 1, ψ (φ z) = z) ∧
      ∀ (K : Set unitDisc), IsCompact K → ∀ r R : ℝ,
        0 ≤ r → r < R → R < 1 → (∀ z ∈ K, (z : ℂ) ∈ ball (0 : ℂ) r) →
        ∀ᶠ n in atTop, ∀ z ∈ K,
          ∃ β : C(Icc (0 : ℝ) 1, unitDisc), Injective β ∧
            β ⟨0, by simp⟩ = z ∧ β ⟨1, by simp⟩ = (e n).val.val z ∧
            (∀ t, ‖(β t : ℂ)‖ ≤ R) ∧
            (∀ t, (φ (G n (β t) : ℂ)).im = (φ (G n z : ℂ)).im) ∧
            (e n).val.val z ∈ levelComponent (fun a => (φ (G n a : ℂ)).im) z ∧
            (p n).projection (β ⟨0, by simp⟩) =
              (p n).projection (β ⟨1, by simp⟩) := by
  obtain ⟨φ, ψ, hφ, hψ, hl, ha⟩ := exists_analytic_translation_deck_joining_arcs
    p G hhol hG H Ω hΩ hmodel Ψ hΨ e he hne
  refine ⟨φ, ψ, hφ, hψ, hl, ?_⟩
  intro K hK r R hr hrR hR hKr
  filter_upwards [ha K hK r R hr hrR hR hKr] with n hn
  intro z hz
  obtain ⟨β, hi, h0, h1, hb, hlev, hleaf, hclosed, _⟩ := hn z hz
  exact ⟨β, hi, h0, h1, hb, hlev, hleaf, hclosed⟩
end MCWDClassification
