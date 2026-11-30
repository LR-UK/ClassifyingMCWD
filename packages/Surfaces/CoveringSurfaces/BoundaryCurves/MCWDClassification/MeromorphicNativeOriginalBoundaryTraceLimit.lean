module
public import MCWDClassification.MeromorphicNativeBoundaryMultiplicityEquality
public import MCWDClassification.FiniteJordanGlobalOccupiedGerms
public import MCWDClassification.BoundedMultiplicityExactTraceLimit
public import MCWDClassification.MeromorphicAnalyticMultiplicityArea
public import MCWDClassification.AffineFiniteCoverageTrace
@[expose] public section
noncomputable section
open Set Function Filter Metric MeasureTheory
open scoped Topology ENNReal
namespace WanderingDynamics.PlaneMeromorphicMap
/-- Exact inward ORIGINAL affine trace convergence for the SAME native
source piece and actual target cell. Its occupied sides are DERIVED from
ordinary finite Jordan boundary geometry; local valence equality comes
from actual original inverse branches and compact fibre upper bounds.
No boundary count, inward placement, trace limit or lambda is assumed. -/
theorem forwardComponent_native_original_boundary_trace_tendsto
    {ι : Type*} (f : PlaneMeromorphicMap) (hn : ¬ ∃ c,∀ w,f.representative w = c)
    {z : ℂ} (hz : z ∈ f.fatouSet) (n : ℕ)
    {Ω : Set ℂ} (hΩ : IsOpen Ω) (hΩk : IsCompact (closure Ω))
    (hΩV : closure Ω ⊆ f.forwardComponent z (n+1)) (a : ℂ) (R : ℝ)
    (A : ι → Set ℂ) (hA : IsClosed (⋃ j,A j)) (i : ι)
    (havoid : Disjoint (A i)
      (MCWDClassification.planeCriticalValues f.representative (f.forwardComponent z n))) :
    let U := (f.forwardComponent z n : Set ℂ)
    let C := connectedComponentIn ((U ∩ f.representative ⁻¹' Ω) ∩ ball 0 R) a
    let K := closure C ∩ f.representative ⁻¹' (⋃ j,A j)
    (f.representative '' (K ∩ frontier C)).Finite →
    ∀ x ∈ C \ K,
      let D := connectedComponentIn (C \ K) x
      let Δ := connectedComponentIn (Ω \ ⋃ j,A j) (f.representative x)
      ∀ (b : Finset (Set ℂ)),(∀ B ∈ b,TauCeti.IsJordanCurve B) →
        (∀ B ∈ b,∀ B' ∈ b,B ≠ B' → Disjoint B B') →
        frontier Δ = ⋃ B ∈ b,B →
      ∀ ζ d ν : ℂ,d ≠ 0 → ∀ r : ℝ,0 < r →
        (∀ s ∈ Icc (-r) r,ζ+s • d ∈ A i ∩ frontier Δ) →
        (∀ u ∈ Ioo (0 : ℝ) r,∀ s ∈ Icc (-r) r,ζ+u • ν+s • d ∈ Δ) →
      ∀ t : ℕ → ℝ,Tendsto t atTop (𝓝 0) → (∀ j,t j ∈ Ioo (0 : ℝ) r) →
      Tendsto (fun j =>
        (∫⁻ s in Icc (-r) r,
          (MCWDClassification.fibreMultiplicity f.representative D (ζ+t j • ν+s • d) : ℝ≥0∞) *
          ‖deriv (fun u : ℝ => NoWanderingDomains.stereoEmbed
            ((ζ+t j • ν+u • d : ℂ) : OnePoint ℂ)) s‖ₑ) /
        MCWDClassification.affineSphericalTrace (ζ+t j • ν) d (Icc (-r) r) Δ) atTop
        (𝓝 ((∫⁻ s in Icc (-r) r,
          ((closure D ∩ f.representative ⁻¹' {ζ+s • d}).encard : ℝ≥0∞) *
          ‖deriv (fun u : ℝ => NoWanderingDomains.stereoEmbed
            ((ζ+u • d : ℂ) : OnePoint ℂ)) s‖ₑ) /
          MCWDClassification.affineSphericalTrace ζ d (Icc (-r) r) univ)) := by
  classical
  dsimp only
  intro hE x hx
  let U := (f.forwardComponent z n : Set ℂ)
  let C := connectedComponentIn ((U ∩ f.representative ⁻¹' Ω) ∩ ball 0 R) a
  let K := closure C ∩ f.representative ⁻¹' (⋃ j,A j)
  let D := connectedComponentIn (C \ K) x
  let Δ := connectedComponentIn (Ω \ ⋃ j,A j) (f.representative x)
  intro b hJ hdis hfront ζ d ν hd r hr hbase hshift t ht htinside
  obtain ⟨DO,VO,hDO,hVO,_hDc,hVc,hDk,hDreg,_hDU,_hm⟩ :=
    f.forwardComponent_network_piece_compact_regular_trace_data hn hz n hΩ hΩk hΩV a R
      (⋃ j,A j) hA x hx
  have hΔ : IsOpen Δ := by simpa only [hVO,Δ] using VO.isOpen
  have hΔc : IsConnected Δ := by simpa only [hVO,Δ] using hVc
  let J := Icc (-r) r
  let μ := volume.restrict J
  let m : ℕ → ℝ → ℝ≥0∞ := fun j s =>
    (MCWDClassification.fibreMultiplicity f.representative D (ζ+t j • ν+s • d) : ℝ≥0∞)
  let B : ℝ → ℝ≥0∞ := fun s => ((closure D ∩ f.representative ⁻¹' {ζ+s • d}).encard : ℝ≥0∞)
  let σ : ℕ → ℝ → ℝ≥0∞ := fun j s => ‖deriv (fun u : ℝ => NoWanderingDomains.stereoEmbed
    ((ζ+t j • ν+u • d : ℂ) : OnePoint ℂ)) s‖ₑ
  let σ₀ : ℝ → ℝ≥0∞ := fun s => ‖deriv (fun u : ℝ => NoWanderingDomains.stereoEmbed
    ((ζ+u • d : ℂ) : OnePoint ℂ)) s‖ₑ
  obtain ⟨N,hN⟩ := f.exists_uniform_weighted_valence_compact_regular hn hDk hDreg
  let Vreg : TopologicalSpace.Opens ℂ := ⟨f.regularSet,f.isOpen_regularSet⟩
  have hcountmeas := f.measurable_analytic_fibreMultiplicity_on_regular_source hn Vreg Subset.rfl
    DO.isOpen.measurableSet (subset_closure.trans hDreg)
  have hmeas (j : ℕ) : Measurable (m j) := by
    have hh := hcountmeas.comp (show Measurable (fun s : ℝ => ζ+t j • ν+s • d) by fun_prop)
    simpa only [m,hDO,Function.comp_def] using hh
  have hσmeas (j : ℕ) : Measurable (σ j) := MCWDClassification.measurable_affine_spherical_speed (ζ+t j • ν) d
  have hNb (j : ℕ) (s : ℝ) : m j s ≤ (N : ℝ≥0∞) := by
    dsimp only [m]
    have hh := hN DO subset_closure (ζ+t j • ν+s • d)
    rw [hDO] at hh
    exact_mod_cast hh
  have hspeed (w : ℂ) (s : ℝ) :
      ‖deriv (fun u : ℝ => NoWanderingDomains.stereoEmbed ((w+u • d : ℂ) : OnePoint ℂ)) s‖ₑ =
        ENNReal.ofReal (2*‖d‖/(1+‖w+s • d‖^2)) := by
    have hh : HasDerivAt (fun u : ℝ => w+u • d) d s := by
      simpa using ((hasDerivAt_id s).smul_const d).const_add w
    rw [←ofReal_norm,MCWDClassification.norm_deriv_stereoEmbed_coe_curve hh.differentiableAt,hh.deriv]
  have hσb (j : ℕ) (s : ℝ) : σ j s ≤ ENNReal.ofReal (2*‖d‖) := by
    rw [show σ j s = ENNReal.ofReal (2*‖d‖/(1+‖ζ+t j • ν+s • d‖^2)) from hspeed _ _]
    exact ENNReal.ofReal_le_ofReal (div_le_self (by positivity) (by nlinarith [sq_nonneg ‖ζ+t j • ν+s • d‖]))
  have hμ : μ univ ≠ ∞ := by
    dsimp only [μ]
    rw [Measure.restrict_apply_univ]
    exact isCompact_Icc.measure_lt_top.ne
  let F : ℝ → ℂ := fun s => ζ+s • d
  have hFi : Injective F := by
    intro s u hsu
    have hz : (s-u) • d = 0 := by rw [sub_smul,add_left_cancel hsu,sub_self]
    rcases smul_eq_zero.mp hz with h | h
    · exact sub_eq_zero.mp h
    · exact False.elim (hd h)
  have hbad : (F ⁻¹' (f.representative '' (K ∩ frontier C))).Finite := hE.preimage hFi.injOn
  have heq : ∀ᵐ s ∂μ,∀ᶠ j in atTop,m j s = B s := by
    filter_upwards [hbad.countable.ae_notMem μ,ae_restrict_mem measurableSet_Icc] with s hsE hsJ
    obtain ⟨e,W,he0,hW,hyW,hside⟩ := MCWDClassification.finite_jordan_exists_global_positive_im_domain_germ
      hΔ hΔc b hJ hdis hfront (hbase s hsJ).2
    have he := f.forwardComponent_native_boundary_multiplicity_eq hn hz n hΩ hΩk hΩV a R A hA i havoid
      x hx (F s) (hbase s hsJ).1 hsE e W he0 hW hyW hside
    have hcont : Continuous (fun u : ℝ => ζ+u • ν+s • d) := by fun_prop
    have hpoint : Tendsto (fun j => ζ+t j • ν+s • d) atTop (𝓝 (F s)) := by
      simpa only [F,zero_smul,add_zero,Function.comp_def] using (hcont.tendsto 0).comp ht
    filter_upwards [hpoint.eventually he] with j hj
    dsimp only [m,B]
    exact_mod_cast hj (hshift (t j) (htinside j) s hsJ)
  have hσlim : ∀ᵐ s ∂μ,Tendsto (fun j => σ j s) atTop (𝓝 (σ₀ s)) := by
    apply ae_of_all
    intro s
    have hcont : Continuous (fun u : ℝ => ENNReal.ofReal (2*‖d‖/(1+‖ζ+u • ν+s • d‖^2))) := by
      apply ENNReal.continuous_ofReal.comp
      exact continuous_const.div (by fun_prop) (fun _ => by positivity)
    have hh := (hcont.tendsto 0).comp ht
    simpa only [σ,σ₀,hspeed,zero_smul,add_zero,Function.comp_def] using hh
  have hfull : (∫⁻ s,σ₀ s ∂μ) = MCWDClassification.affineSphericalTrace ζ d J univ := by
    unfold MCWDClassification.affineSphericalTrace
    simp only [mem_univ,ofPred_true,inter_univ]
    rfl
  obtain ⟨hpos,hfinite⟩ := MCWDClassification.affine_full_interval_trace_pos_finite ζ d hd hr
  have hlim := MCWDClassification.bounded_multiplicity_normalized_trace_tendsto_of_eventual_eq μ hμ
    m σ B σ₀ hmeas hσmeas N hNb (ENNReal.ofReal (2*‖d‖)) ENNReal.ofReal_ne_top hσb heq hσlim
    (hfull.symm ▸ hpos) (hfull.symm ▸ hfinite)
  have hdeneq (j : ℕ) : (∫⁻ s,σ j s ∂μ) = MCWDClassification.affineSphericalTrace (ζ+t j • ν) d J Δ := by
    unfold MCWDClassification.affineSphericalTrace
    rw [inter_eq_left.mpr (show J ⊆ {s : ℝ | ζ+t j • ν+s • d ∈ Δ} from
      fun s hs => hshift (t j) (htinside j) s hs)]
  simpa only [hdeneq,hfull,m,σ,B,σ₀,J,μ] using hlim
end WanderingDynamics.PlaneMeromorphicMap
