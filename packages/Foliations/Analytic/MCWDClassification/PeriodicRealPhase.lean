module
public import MCWDClassification.TranslationExponentialTopology
public import MCWDClassification.AnalyticFibreComponents
public import MCWDClassification.InvariantFunctionDescent

@[expose] public section
open Set Function Filter Metric AreaDeficit.Surfaces
open scoped Topology Manifold
noncomputable section
namespace MCWDClassification

/-- Equality of the circle-valued transverse phase is congruence of real
coordinates modulo the existing translation period. -/
theorem translationExp_real_eq_iff (t : ℝ) (ht : t ≠ 0) (x y : ℝ) :
    translationExp t (x : ℂ) = translationExp t (y : ℂ) ↔
      ∃ k : ℤ, x = y + (k : ℝ) * t := by
  rw [translationExp_eq_iff t ht]
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨k, by simpa only [Complex.add_re, Complex.ofReal_re, zsmul_eq_mul]
      using congrArg Complex.re hk⟩
  · rintro ⟨k, hk⟩
    exact ⟨k, by simpa only [Complex.ofReal_add, zsmul_eq_mul] using congrArg Complex.ofReal hk⟩

/-- Inside an interval shorter than a positive period the phase identifies
exactly equal real coordinates. -/
theorem translationExp_real_eq_iff_of_abs_sub_lt
    (t : ℝ) (ht : 0 < t) (x y : ℝ) (hxy : |x - y| < t) :
    translationExp t (x : ℂ) = translationExp t (y : ℂ) ↔ x = y := by
  constructor
  · intro he
    obtain ⟨k, hk⟩ := (translationExp_real_eq_iff t (ne_of_gt ht) x y).mp he
    have hd : x - y = (k : ℝ) * t := by linarith
    have hb : |(k : ℝ)| * t < t := by
      simpa only [hd, abs_mul, abs_of_pos ht] using hxy
    have hkabs : |(k : ℝ)| < 1 := by nlinarith
    have hi : |k| < (1 : ℤ) := by exact_mod_cast hkabs
    have hbetween := abs_lt.mp hi
    have hk0 : k = 0 := by omega
    simpa only [hk0, Int.cast_zero, zero_mul, add_zero] using hk
  · rintro rfl
    rfl

/-- The descended phase has precisely the required holomorphic fibre
models, including at critical points of the disc potential. Local inverse
covering sections and a real-coordinate interval shorter than the period
supply the models; no global real-valued transverse potential is assumed. -/
theorem local_holomorphic_models_of_descended_real_phase
    {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ) 1 M]
    (p : DiscCover M) (q : unitDisc → ℂ)
    (hq : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) q) (hn : ¬ ∃ c : ℂ, ∀ a, q a = c)
    (t : ℝ) (ht : 0 < t) (v : M → ℂ)
    (hv : ∀ a, v (p.projection a) = translationExp t ((q a).re : ℂ)) :
    ∀ a, ∃ (V : Set M) (r : M → ℂ), IsOpen V ∧ a ∈ V ∧
      MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) r V ∧
      (∀ x ∈ V, ¬ ∃ c : ℂ, r =ᶠ[𝓝 x] (fun _ => c)) ∧
      ∀ x ∈ V, ∀ y ∈ V, v x = v y ↔ (r x).im = (r y).im := by
  intro a
  obtain ⟨b, rfl⟩ := p.surjective a
  obtain ⟨e, hb, he⟩ := p.covering.isLocalHomeomorph b
  have heh : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) e e.source := by
    rw [← he]
    exact p.holomorphic.mdifferentiableOn
  have hei := AreaDeficit.Surfaces.mdifferentiableOn_symm heh
  let Q : unitDisc → ℂ := fun z => Complex.I * q z
  have hQ : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) Q :=
    ((show Differentiable ℂ (fun z : ℂ => Complex.I * z) from
      differentiable_id.const_mul Complex.I).mdifferentiable).comp hq
  have hQn : ¬ ∃ c : ℂ, ∀ z, Q z = c := by
    rintro ⟨c, hc⟩
    apply hn
    refine ⟨-Complex.I * c, ?_⟩
    intro z
    rw [← hc z]
    simp [Q, ← mul_assoc]
  let f : M → ℝ := fun x => (q (e.symm x)).re
  have haT : p.projection b ∈ e.target := by
    rw [he]
    exact e.map_source hb
  have hf : ContinuousAt f (p.projection b) :=
    Complex.continuous_re.continuousAt.comp
      (hq.continuous.continuousAt.comp (e.continuousAt_symm haT))
  have hnb : e.target ∩ f ⁻¹' ball (f (p.projection b)) (t / 3) ∈ 𝓝 (p.projection b) :=
    inter_mem (e.open_target.mem_nhds haT)
      (hf.preimage_mem_nhds (ball_mem_nhds _ (by positivity)))
  obtain ⟨V, hVS, hV, haV⟩ := mem_nhds_iff.mp hnb
  have hVT : V ⊆ e.target := fun x hx => (hVS hx).1
  have hp (x : M) (hx : x ∈ V) : p.projection (e.symm x) = x := by
    rw [he]
    exact e.right_inv (hVT hx)
  have hloc : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (Q ∘ e.symm) V := by
    intro x hx
    exact ((hQ (e.symm x)).comp x
      ((hei x (hVT hx)).mdifferentiableAt (e.open_target.mem_nhds (hVT hx)))).mdifferentiableWithinAt
  refine ⟨V, Q ∘ e.symm, hV, haV, hloc,
    (fun x hx => inverse_section_not_eventually_constant Q hQ hQn e x (hVT hx)), ?_⟩
  intro x hx y hy
  have hsmall : |f x - f y| < t := by
    have hxB := mem_ball.mp (hVS hx).2
    have hyB := mem_ball.mp (hVS hy).2
    have htri := dist_triangle (f x) (f (p.projection b)) (f y)
    rw [dist_comm (f (p.projection b)) (f y)] at htri
    simp only [Real.dist_eq] at hxB hyB htri
    linarith
  have hread (x : M) (hx : x ∈ V) : v x = translationExp t (f x : ℂ) := by
    simpa only [hp x hx] using hv (e.symm x)
  rw [hread x hx, hread y hy, translationExp_real_eq_iff_of_abs_sub_lt t ht (f x) (f y) hsmall]
  simp only [f, Function.comp_apply, Q, Complex.mul_im, Complex.I_re, Complex.I_im,
    zero_mul, one_mul, zero_add]

end MCWDClassification
