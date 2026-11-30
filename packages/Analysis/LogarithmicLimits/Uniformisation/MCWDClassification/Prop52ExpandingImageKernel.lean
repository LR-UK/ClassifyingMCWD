module
public import MCWDClassification.Prop52ClassifiedImageKernel
public import MCWDClassification.Prop52ExpandingAnnulusCompactness

@[expose] public section
open Set Filter Function Metric Complex OnePoint
open scoped Topology
noncomputable section
namespace MCWDClassification

/-- Every compact subset of the punctured plane is eventually in the
actual expanding annular source domains. -/
theorem prop52_eventual_compact_subset_expanding_annuli
    (r a b R : ℕ → ℝ) (hr : ∀ n, r n < a n) (hR : ∀ n, b n < R n)
    (hat : Tendsto a atTop (𝓝 0)) (hbt : Tendsto b atTop atTop)
    (K : Set ℂ) (hK : IsCompact K) (hKU : K ⊆ ({0}ᶜ : Set ℂ)) :
    ∀ᶠ n in atTop, K ⊆ {z : ℂ | r n < ‖z‖ ∧ ‖z‖ < R n} := by
  rcases K.eq_empty_or_nonempty with he | hne
  · simp only [he, empty_subset, eventually_true]
  obtain ⟨p, hp, hmin⟩ := hK.exists_isMinOn hne continuous_norm.continuousOn
  obtain ⟨q, hq, hmax⟩ := hK.exists_isMaxOn hne continuous_norm.continuousOn
  have hp0 : 0 < ‖p‖ := norm_pos_iff.mpr (hKU hp)
  filter_upwards [(tendsto_order.mp hat).2 ‖p‖ hp0,
    hbt.eventually (eventually_gt_atTop ‖q‖)] with n hn hn'
  intro z hz
  exact ⟨(hr n).trans (hn.trans_le (hmin hz)),
    (hmax hz).trans_lt (hn'.trans (hR n))⟩

/-- Normalized univalent nonvanishing annular embeddings whose marked
circle separates zero exhaust every compact subset of the actual punctured
target plane. Neither convergence of the full family nor an image-kernel
hypothesis is assumed. -/
theorem prop52_compact_image_kernel_expanding_annuli
    (f : ℕ → ℂ → ℂ) (r a b R : ℕ → ℝ)
    (hr : ∀ n, r n < a n) (ha : ∀ n, 0 < a n)
    (hab : ∀ n, a n ≤ b n) (hR : ∀ n, b n < R n)
    (hat : Tendsto a atTop (𝓝 0)) (hbt : Tendsto b atTop atTop)
    (hf : ∀ n, DifferentiableOn ℂ (f n) {z | r n < ‖z‖ ∧ ‖z‖ < R n})
    (hi : ∀ n, InjOn (f n) {z | r n < ‖z‖ ∧ ‖z‖ < R n})
    (hne : ∀ n z, r n < ‖z‖ → ‖z‖ < R n → f n z ≠ 0)
    (hnorm : ∀ n, f n 1 = 1)
    (J : Set ({0}ᶜ : Set ℂ)) (hJ : IsCompact J) (hJne : J.Nonempty)
    (hsep : ∀ᶠ n in atTop,
      (0 : ℂ) ∈ TauCeti.filledHull ((fun z : ({0}ᶜ : Set ℂ) => f n z) '' J))
    (K : Set ℂ) (hK : IsCompact K) (hKU : K ⊆ ({0}ᶜ : Set ℂ)) :
    ∀ᶠ n in atTop, K ⊆ f n '' {z : ℂ | r n < ‖z‖ ∧ ‖z‖ < R n} := by
  classical
  by_contra hh
  have hbad : ∃ᶠ n in atTop,
      ¬ K ⊆ f n '' {z : ℂ | r n < ‖z‖ ∧ ‖z‖ < R n} := by
    simpa only [Filter.Frequently, not_not] using hh
  obtain ⟨φ, hφ, hfail⟩ := extraction_of_frequently_atTop hbad
  obtain ⟨ψ, g, hψ, hconv⟩ := exists_spherical_limit_expanding_annuli
    (fun n => f (φ n)) (fun n => r (φ n)) (fun n => a (φ n))
    (fun n => b (φ n)) (fun n => R (φ n))
    (fun n => hr (φ n)) (fun n => ha (φ n)) (fun n => hab (φ n))
    (fun n => hR (φ n)) (hat.comp hφ.tendsto_atTop) (hbt.comp hφ.tendsto_atTop)
    (fun n => hf (φ n)) (fun n => hi (φ n)) (fun n => hne (φ n))
  let σ : ℕ → ℕ := fun n => φ (ψ n)
  have hσ : Tendsto σ atTop atTop := hφ.tendsto_atTop.comp hψ.tendsto_atTop
  have hclass := normalized_spherical_limit_expanding_annuli
    (fun n => f (σ n)) (fun n => r (σ n)) (fun n => a (σ n))
    (fun n => b (σ n)) (fun n => R (σ n))
    (fun n => hr (σ n)) (fun n => hR (σ n))
    (hat.comp hσ) (hbt.comp hσ) (fun n => hf (σ n))
    (fun n => hi (σ n)) (fun n => hne (σ n)) (fun n => hnorm (σ n))
    g hconv hJ hJne (hσ.eventually hsep)
  have hana (n : ℕ) : AnalyticOnNhd ℂ (f (σ n))
      {z | r (σ n) < ‖z‖ ∧ ‖z‖ < R (σ n)} := by
    have hO : IsOpen {z : ℂ | r (σ n) < ‖z‖ ∧ ‖z‖ < R (σ n)} :=
      (isOpen_lt continuous_const continuous_norm).inter
        (isOpen_lt continuous_norm continuous_const)
    exact (hf (σ n)).analyticOnNhd hO
  have hdom := fun L hL hLU => prop52_eventual_compact_subset_expanding_annuli
    (fun n => r (σ n)) (fun n => a (σ n)) (fun n => b (σ n)) (fun n => R (σ n))
    (fun n => hr (σ n)) (fun n => hR (σ n))
    (hat.comp hσ) (hbt.comp hσ) L hL hLU
  have hend := prop52_compact_image_kernel_of_classified_limit
    (fun n => f (σ n)) (fun n => {z | r (σ n) < ‖z‖ ∧ ‖z‖ < R (σ n)})
    hana hdom g hconv hclass K hK hKU
  obtain ⟨n, hn⟩ := hend.exists
  exact hfail (ψ n) hn
end MCWDClassification
