module
public import MCWDClassification.NoninjectiveCurveParameterLength
public import MCWDClassification.NoncriticalAnalyticArcPullback

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Function MeasureTheory
open scoped Topology ENNReal
namespace MCWDClassification

/-- A genuine regular source parameter and noncritical holomorphic map,
when mapped into an actual analytic target-axis germ, DERIVE the analytic
noncritical real parameter transition and exact inverse-axis factorization.
Neither real transition regularity nor a parameter partition is assumed. -/
theorem exists_nondegenerate_analytic_boundary_parameter_transition
    {γ : ℝ → ℂ} {F : ℂ → ℂ} {t₀ : ℝ}
    (hγ : AnalyticAt ℝ γ t₀) (hγd : deriv γ t₀ ≠ 0)
    (hF : AnalyticAt ℂ F (γ t₀)) (hFd : deriv F (γ t₀) ≠ 0)
    (e : OpenPartialHomeomorph ℂ ℂ) (he : AnalyticOnNhd ℂ e e.source)
    (hp : F (γ t₀) ∈ e.source)
    (haxis : ∀ᶠ t in 𝓝 t₀, (e (F (γ t))).re = 0) :
    let h : ℝ → ℝ := fun t => (e (F (γ t))).im
    ∃ I : Set ℝ, IsOpen I ∧ t₀ ∈ I ∧ AnalyticOnNhd ℝ h I ∧
      (∀ t ∈ I, deriv h t ≠ 0) ∧
      ∀ t ∈ I, F (γ t) ∈ e.source ∧ e (F (γ t)) = (h t : ℂ)*Complex.I ∧
        F (γ t) = e.symm ((h t : ℂ)*Complex.I) := by
  let v : ℝ → ℂ := fun t => e (F (γ t))
  let h : ℝ → ℝ := fun t => (v t).im
  have hv : AnalyticAt ℝ v t₀ :=
    (((he _ hp).comp hF).restrictScalars (𝕜 := ℝ)).comp hγ
  have hh : AnalyticAt ℝ h t₀ := (Complex.imCLM.analyticAt _).comp hv
  have hed : deriv e (F (γ t₀)) ≠ 0 :=
    TauCeti.deriv_ne_zero_of_injOn he.differentiableOn e.open_source e.injOn hp
  have h1 := hF.differentiableAt.hasDerivAt.scomp t₀ hγ.differentiableAt.hasDerivAt
  have h2 := (he _ hp).differentiableAt.hasDerivAt.scomp t₀ h1
  have hvd : deriv v t₀ ≠ 0 := by
    change deriv (e ∘ (F ∘ γ)) t₀ ≠ 0
    rw [h2.deriv]
    exact smul_ne_zero (smul_ne_zero hγd hFd) hed
  have hRe : HasDerivAt (fun t => (v t).re) ((deriv v t₀).re) t₀ :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt t₀ hv.differentiableAt.hasDerivAt
  have hIm : HasDerivAt h ((deriv v t₀).im) t₀ :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt t₀ hv.differentiableAt.hasDerivAt
  have hReZero : deriv (fun t => (v t).re) t₀ = 0 := by
    have heq : (fun t => (v t).re) =ᶠ[𝓝 t₀] fun _ => (0 : ℝ) := haxis
    rw [heq.deriv_eq, deriv_const]
  have hhd : deriv h t₀ ≠ 0 := by
    intro hzero
    apply hvd
    apply Complex.ext
    · change (deriv v t₀).re = 0
      exact hRe.deriv.symm.trans hReZero
    · change (deriv v t₀).im = 0
      exact hIm.deriv.symm.trans hzero
  have hsource : ∀ᶠ t in 𝓝 t₀, F (γ t) ∈ e.source :=
    (hF.continuousAt.comp hγ.continuousAt).preimage_mem_nhds (e.open_source.mem_nhds hp)
  have hall : ∀ᶠ t in 𝓝 t₀, AnalyticAt ℝ h t ∧ deriv h t ≠ 0 ∧
      F (γ t) ∈ e.source ∧ (v t).re = 0 := by
    filter_upwards [hh.eventually_analyticAt, hh.deriv.continuousAt.eventually_ne hhd,
      hsource, haxis] with t hta htd hts htaxis
    exact ⟨hta, htd, hts, htaxis⟩
  obtain ⟨I, hI, hIo, htI⟩ := mem_nhds_iff.mp hall
  refine ⟨I, hIo, htI, (fun t ht => (hI ht).1), (fun t ht => (hI ht).2.1), ?_⟩
  intro t ht
  have hcoord : e (F (γ t)) = (h t : ℂ)*Complex.I := by
    apply Complex.ext <;> simp [h, v, (hI ht).2.2.2]
  refine ⟨(hI ht).2.2.1, hcoord, ?_⟩
  rw [← hcoord, e.left_inv (hI ht).2.2.1]

/-- Actual local spherical-speed accounting along the analytic boundary
parameter, with the derived transition and TRUE real parameter fibres.
The local target-axis germ is genuine geometric data; no real regularity,
one-sheet equality, inverse partition, or final target-edge partition is
an input. The unit-sphere normalization remains the existing factor two. -/
theorem exists_local_spherical_boundary_parameter_accounting
    {γ : ℝ → ℂ} {F : ℂ → ℂ} {t₀ : ℝ}
    (hγ : AnalyticAt ℝ γ t₀) (hγd : deriv γ t₀ ≠ 0)
    (hF : AnalyticAt ℂ F (γ t₀)) (hFd : deriv F (γ t₀) ≠ 0)
    (e : OpenPartialHomeomorph ℂ ℂ) (he : AnalyticOnNhd ℂ e e.source)
    (hei : AnalyticOnNhd ℂ e.symm e.target) (hp : F (γ t₀) ∈ e.source)
    (haxis : ∀ᶠ t in 𝓝 t₀, (e (F (γ t))).re = 0) :
    let h : ℝ → ℝ := fun t => (e (F (γ t))).im
    let β : ℝ → ℂ := fun y => e.symm ((y : ℂ)*Complex.I)
    ∃ I : Set ℝ, IsOpen I ∧ t₀ ∈ I ∧ AnalyticOnNhd ℝ h I ∧
      (∀ t ∈ I, deriv h t ≠ 0) ∧
      (∀ t ∈ I, F (γ t) = β (h t)) ∧
      ∀ S : Set ℝ, MeasurableSet S → S ⊆ I →
        (∫⁻ t in S, ‖deriv (fun s => NoWanderingDomains.stereoEmbed (F (γ s) : OnePoint ℂ)) t‖ₑ) =
          ∫⁻ y, ({t ∈ S | h t = y}.encard : ℝ≥0∞) *
            ENNReal.ofReal (2 * ‖deriv β y‖ / (1 + ‖β y‖ ^ 2)) := by
  let h : ℝ → ℝ := fun t => (e (F (γ t))).im
  let β : ℝ → ℂ := fun y => e.symm ((y : ℂ)*Complex.I)
  obtain ⟨I, hIo, htI, hh, hd, hcoords⟩ :=
    exists_nondegenerate_analytic_boundary_parameter_transition hγ hγd hF hFd e he hp haxis
  refine ⟨I, hIo, htI, hh, hd, (fun t ht => (hcoords t ht).2.2), ?_⟩
  intro S hS hSI
  have hβ : ∀ t ∈ S, DifferentiableAt ℝ β (h t) := by
    intro t ht
    have hyt : (h t : ℂ)*Complex.I ∈ e.target :=
      (hcoords t (hSI ht)).2.1 ▸ e.map_source (hcoords t (hSI ht)).1
    have hline : AnalyticAt ℝ (fun y : ℝ => (y : ℂ)*Complex.I) (h t) :=
      (Complex.ofRealCLM.analyticAt _).mul analyticAt_const
    exact (((hei _ hyt).restrictScalars (𝕜 := ℝ)).comp
      (f := fun y : ℝ => (y : ℂ)*Complex.I) hline).differentiableAt
  have heq := spherical_curve_speed_lintegral_eq_parameter_fibre_count hS
    (hh.mono hSI) (fun t ht => hd t (hSI ht)) β hβ
  calc
    _ = ∫⁻ t in S, ‖deriv (fun s => NoWanderingDomains.stereoEmbed (β (h s) : OnePoint ℂ)) t‖ₑ := by
      apply setLIntegral_congr_fun hS
      intro t ht
      have hsame : (fun s => NoWanderingDomains.stereoEmbed (F (γ s) : OnePoint ℂ)) =ᶠ[𝓝 t]
          fun s => NoWanderingDomains.stereoEmbed (β (h s) : OnePoint ℂ) := by
        filter_upwards [hIo.mem_nhds (hSI ht)] with s hs
        rw [(hcoords s hs).2.2]
      exact congrArg (fun w => ‖w‖ₑ) hsame.deriv_eq
    _ = _ := heq

end MCWDClassification

