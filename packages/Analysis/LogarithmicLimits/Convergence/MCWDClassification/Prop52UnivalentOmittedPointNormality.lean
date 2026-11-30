module
public import FunctionTheory.NormalFamilies.ZalcmanMontel
public import MCWDClassification.External.RiemannDynamics.InjectiveEntireAffine

/-!
Classical normality input for McMullen's expanding-annulus argument.
The proof reuses FunctionTheory's verified Zalcman and spherical Hurwitz
endpoints, following its two-omitted-values Montel proof. Univalence passes
to the finite entire rescaling limit by TauCeti Hurwitz; the reused affine
classification then contradicts a single omitted finite point. No annular
inscription or precompactness conclusion is included as a hypothesis.
-/
@[expose] public section
open Set Filter Metric OnePoint Function Complex
open scoped Topology
noncomputable section
namespace MCWDClassification
open NoWanderingDomains FunctionTheory

/-- Spherical locally uniform convergence to an everywhere finite limit
is locally uniform convergence of the actual finite complex readings. -/
theorem locallyUniform_finiteChart_of_finite_spherical_limit
    {F : ℕ → ℂ → ℂ̂} {G : ℂ → ℂ̂}
    (hGc : Continuous G) (hFG : TendstoLocallyUniformlyOn F G atTop univ)
    (hfinite : ∀ z, G z ≠ ∞) :
    TendstoLocallyUniformlyOn (fun n z => chartFiniteMap (F n z))
      (fun z => chartFiniteMap (G z)) atTop univ := by
  intro V hV z _
  obtain ⟨r, hr, _, _, _, hu⟩ := exists_finite_chart_convergence
    isOpen_univ hGc.continuousOn hFG (mem_univ z) (hfinite z)
  refine ⟨closedBall z r, ?_, hu V hV⟩
  exact mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds z hr)

/-- Injective finite rescalings on every sufficiently late bounded disc
have an injective entire finite limit, provided that limit is nonconstant.
The common global domain is not assumed for the rescaled functions. -/
theorem injective_finite_limit_of_eventual_disc_univalence
    {F : ℕ → ℂ → ℂ̂} {G : ℂ → ℂ̂}
    (hG : SphereHolomorphicOn G univ) (hfinite : ∀ z, G z ≠ ∞)
    (hnc : ∀ p : ℂ̂, ¬ ∀ z, G z = p)
    (hFG : TendstoLocallyUniformlyOn F G atTop univ)
    (hF : ∀ R : ℝ, 0 < R → ∀ᶠ n in atTop,
      SphereHolomorphicOn (F n) (ball 0 R) ∧
      (∀ z ∈ ball 0 R, F n z ≠ ∞) ∧ InjOn (F n) (ball 0 R)) :
    Injective (fun z => chartFiniteMap (G z)) := by
  have hGc := continuousOn_univ.mp hG.continuousOn
  have hconv := locallyUniform_finiteChart_of_finite_spherical_limit hGc hFG hfinite
  have hd : Differentiable ℂ (fun z => chartFiniteMap (G z)) :=
    differentiableOn_univ.mp (hG.differentiableOn_chartFiniteMap (fun z _ => hfinite z))
  have hcoe (z : ℂ) : ((chartFiniteMap (G z) : ℂ) : ℂ̂) = G z := by
    cases hp : G z with
    | infty => exact False.elim (hfinite z hp)
    | coe a => rfl
  have hnotconst (R : ℝ) (hR : 0 < R) :
      ¬ ∃ v : ℂ, ∀ z ∈ ball (0 : ℂ) R, chartFiniteMap (G z) = v := by
    rintro ⟨v, hv⟩
    have hev : (fun z => chartFiniteMap (G z)) =ᶠ[𝓝 (0 : ℂ)] (fun _ => v) := by
      filter_upwards [show ∀ᶠ z in 𝓝 (0 : ℂ), z ∈ ball (0 : ℂ) R from ball_mem_nhds _ hR] with z hz
      exact hv z hz
    have hga : AnalyticOnNhd ℂ (fun z => chartFiniteMap (G z)) univ := fun z _ => hd.analyticAt z
    have heq := hga.eq_of_eventuallyEq analyticOnNhd_const hev
    apply hnc (v : ℂ̂)
    intro z
    rw [← hcoe z, congrFun heq z]
  intro a b hab
  let R : ℝ := max ‖a‖ ‖b‖ + 1
  have hR : 0 < R := by dsimp [R]; positivity
  have ha : a ∈ ball (0 : ℂ) R := by
    simpa only [mem_ball, dist_zero_right] using (show ‖a‖ < R by dsimp [R]; linarith [le_max_left ‖a‖ ‖b‖])
  have hb : b ∈ ball (0 : ℂ) R := by
    simpa only [mem_ball, dist_zero_right] using (show ‖b‖ < R by dsimp [R]; linarith [le_max_right ‖a‖ ‖b‖])
  have hev : ∀ᶠ n in atTop,
      DifferentiableOn ℂ (fun z => chartFiniteMap (F n z)) (ball 0 R) ∧
      InjOn (fun z => chartFiniteMap (F n z)) (ball 0 R) := by
    filter_upwards [hF R hR] with n hn
    refine ⟨hn.1.differentiableOn_chartFiniteMap hn.2.1, ?_⟩
    intro x hx y hy hxy
    apply hn.2.2 hx hy
    have hread (z : ℂ) (hz : z ∈ ball (0 : ℂ) R) :
        ((chartFiniteMap (F n z) : ℂ) : ℂ̂) = F n z := by
      cases hp : F n z with
      | infty => exact False.elim (hn.2.1 z hz hp)
      | coe a => rfl
    rw [← hread x hx, ← hread y hy]
    exact congrArg (fun z : ℂ => (z : ℂ̂)) hxy
  exact ((TauCeti.hurwitz_injOn isOpen_ball (convex_ball (0 : ℂ) R).isPreconnected
    (hev.mono fun _ h => h.1) (hconv.mono (subset_univ _))
    (hev.mono fun _ h => h.2)).resolve_right (hnotconst R hR)) ha hb hab

/-- A family of injective holomorphic plane maps omitting one fixed finite
value is spherically normal. Univalence, rather than a second omitted value,
excludes the Zalcman limit via the proved affine classification. -/
theorem isNormalAt_of_univalent_one_omitted_value
    {𝓕 : Set (ℂ → ℂ̂)} {U : Set ℂ} (hU : IsOpen U)
    (hol : ∀ F ∈ 𝓕, SphereHolomorphicOn F U)
    (hinj : ∀ F ∈ 𝓕, InjOn F U)
    (v : ℂ) (homit : ∀ F ∈ 𝓕, ∀ z ∈ U, F z ≠ (v : ℂ̂) ∧ F z ≠ ∞)
    {z₀ : ℂ} (hz₀ : z₀ ∈ U) : IsNormalAt 𝓕 z₀ := by
  classical
  by_contra hn
  obtain ⟨F, z, ρ, g, hF, hz, hρpos, hρ, hg, hgder, _, hconv⟩ :=
    exists_zalcman_rescale hU hol hz₀ hn
  have hnc : ∀ p : ℂ̂, ¬ ∀ w, g w = p := by
    intro p hp
    have he : g = fun _ => p := funext hp
    simp [he, sphericalDeriv] at hgder
  have hev : ∀ R : ℝ, 0 < R → ∀ᶠ n in atTop,
      SphereHolomorphicOn (fun w => F n (z n + (ρ n : ℂ) * w)) (ball 0 R) ∧
      (∀ w ∈ ball 0 R, F n (z n + (ρ n : ℂ) * w) ≠ (v : ℂ̂) ∧
        F n (z n + (ρ n : ℂ) * w) ≠ ∞) ∧
      InjOn (fun w => F n (z n + (ρ n : ℂ) * w)) (ball 0 R) := by
    intro R hR
    filter_upwards [eventually_rescaled_ball_subset hz hρ hρpos (hU.mem_nhds hz₀) hR] with n hn
    refine ⟨sphereHolomorphicOn_mono ((hol (F n) (hF n)).comp_affine (z n) (ρ n))
      isOpen_ball hn, (fun w hw => homit (F n) (hF n) _ (hn hw)), ?_⟩
    intro a ha b hb heq
    have h := hinj (F n) (hF n) (hn ha) (hn hb) heq
    have hρC : (ρ n : ℂ) ≠ 0 := by exact_mod_cast (hρpos n).ne'
    exact mul_left_cancel₀ hρC (add_left_cancel h)
  have hgc := continuousOn_univ.mp hg.continuousOn
  have hginf : ∀ w, g w ≠ ∞ := (spherical_hurwitz_infty hgc hconv
    (fun R hR => (hev R hR).mono fun _ h => ⟨h.1, fun w hw => (h.2.1 w hw).2⟩)).resolve_right (hnc ∞)
  have hgv : ∀ w, g w ≠ (v : ℂ̂) := (spherical_hurwitz_finite hgc hconv
    (fun R hR => (hev R hR).mono fun _ h => ⟨h.1, fun w hw => (h.2.1 w hw).1⟩)).resolve_right (hnc _)
  have hcoe (w : ℂ) : ((chartFiniteMap (g w) : ℂ) : ℂ̂) = g w := by
    cases hp : g w with
    | infty => exact False.elim (hginf w hp)
    | coe a => rfl
  have hd : Differentiable ℂ (fun w => chartFiniteMap (g w)) :=
    differentiableOn_univ.mp (hg.differentiableOn_chartFiniteMap (fun w _ => hginf w))
  have hgi := injective_finite_limit_of_eventual_disc_univalence hg hginf hnc hconv
    (fun R hR => (hev R hR).mono fun _ h => ⟨h.1, (fun w hw => (h.2.1 w hw).2), h.2.2⟩)
  obtain ⟨a, b, ha, hform⟩ := External.RiemannDynamics.eq_affine_of_differentiable_of_injective hd hgi
  apply hgv ((v - b) / a)
  rw [← hcoe, congrFun hform]
  congr 1
  field_simp
  ring

end MCWDClassification
