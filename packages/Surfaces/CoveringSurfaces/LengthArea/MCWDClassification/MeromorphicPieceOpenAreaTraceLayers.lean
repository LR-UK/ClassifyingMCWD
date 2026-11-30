module
public import MCWDClassification.MeromorphicFiniteMultiplicityLayerCake
public import MCWDClassification.MeromorphicOpenWeightedLayers
public import MCWDClassification.SphericalTraceSetLimits
public import MCWDClassification.MeromorphicNetworkPieceTraceData
@[expose] public section
noncomputable section
open Set Function Filter Metric MeasureTheory
open scoped Topology ENNReal BigOperators
namespace WanderingDynamics.PlaneMeromorphicMap
/-- ONE actual compact-source valence bound gives its canonical OPEN
analytic layers in the actual target and exact finite layer-cake identities
for BOTH source spherical area and ORIGINAL affine weighted trace. Critical
orders and original parameter multiplicity are retained. No layer/count/
area/trace identity or layer boundary certificate is an input. -/
theorem compact_regular_piece_open_area_and_original_trace_layers
    (f : PlaneMeromorphicMap) (hn : ¬ ∃ c,∀ w,f.representative w = c)
    (D Δ : TopologicalSpace.Opens ℂ) (hDk : IsCompact (closure (D : Set ℂ)))
    (hDreg : closure (D : Set ℂ) ⊆ f.regularSet) (hm : MapsTo f.representative D Δ) :
    ∃ N : ℕ,(∀ y,MCWDClassification.fibreMultiplicity f.representative D y ≤ (N : ℕ∞)) ∧
      (∀ j : ℕ,IsOpen {y ∈ (Δ : Set ℂ) | (j+1 : ℕ∞) ≤
        MCWDClassification.fibreMultiplicity f.representative D y}) ∧
      (∫⁻ z in (D : Set ℂ),ENNReal.ofReal ((NoWanderingDomains.sphericalDeriv
        (FunctionTheory.meromorphicSphereValue f.representative) z)^2)) =
        ∑ j ∈ Finset.range N,∫⁻ y in {y ∈ (Δ : Set ℂ) | (j+1 : ℕ∞) ≤
          MCWDClassification.fibreMultiplicity f.representative D y},
          ENNReal.ofReal (4/(1+‖y‖^2)^2) ∧
      ∀ ζ d : ℂ,∀ J : Set ℝ,
        (∫⁻ s in J,(MCWDClassification.fibreMultiplicity f.representative D (ζ+s • d) : ℝ≥0∞)*
          ‖deriv (fun u : ℝ => NoWanderingDomains.stereoEmbed ((ζ+u • d : ℂ) : OnePoint ℂ)) s‖ₑ) =
        ∑ j ∈ Finset.range N,MCWDClassification.affineSphericalTrace ζ d J
          {y ∈ (Δ : Set ℂ) | (j+1 : ℕ∞) ≤ MCWDClassification.fibreMultiplicity f.representative D y} := by
  classical
  obtain ⟨N,hN,hCake⟩ := f.compact_regular_analytic_multiplicity_finite_layer_cake hn hDk hDreg
  obtain ⟨hMeas,hArea⟩ := hCake D D.isOpen.measurableSet subset_closure
  obtain ⟨_hlsc,hOpen,_hlc,_hBound⟩ := f.weighted_fibre_layers_on_compact_regular_source hn D D.isOpen hDk hDreg
  have hlevel (j : ℕ) : {y : ℂ | (j+1 : ℕ∞) ≤ MCWDClassification.fibreMultiplicity f.representative D y} =
      {y ∈ (Δ : Set ℂ) | (j+1 : ℕ∞) ≤ MCWDClassification.fibreMultiplicity f.representative D y} := by
    ext y
    constructor
    · intro hy
      have hpos : (0 : ℕ∞) < (j+1 : ℕ∞) := by exact_mod_cast Nat.succ_pos j
      obtain ⟨p,hp,hpy⟩ := MCWDClassification.fibre_nonempty_of_fibreMultiplicity_ne_zero (hpos.trans_le hy).ne'
      exact ⟨hpy ▸ hm hp,hy⟩
    · exact fun hy => hy.2
  have hOpenLevel (j : ℕ) : IsOpen {y ∈ (Δ : Set ℂ) | (j+1 : ℕ∞) ≤
      MCWDClassification.fibreMultiplicity f.representative D y} := by
    rw [←hlevel j]
    exact hOpen (j+1)
  refine ⟨N,hN D subset_closure,hOpenLevel,?_,?_⟩
  · simpa only [hlevel] using hArea
  · intro ζ d J
    let U : TopologicalSpace.Opens ℂ := ⟨f.regularSet,f.isOpen_regularSet⟩
    have hmCount := f.measurable_analytic_fibreMultiplicity_on_regular_source hn U Subset.rfl
      D.isOpen.measurableSet (subset_closure.trans hDreg)
    let F := fun s : ℝ => ζ+s • d
    have hF : Measurable F := by dsimp [F];fun_prop
    have hcake := MCWDClassification.lintegral_bounded_enat_mul_eq_sum_superlevels (volume.restrict J)
      (fun s => MCWDClassification.fibreMultiplicity f.representative D (F s)) (hmCount.comp hF)
      N (fun s => hN D subset_closure (F s)) _ (MCWDClassification.measurable_affine_spherical_speed ζ d)
    calc
      _ = ∑ j ∈ Finset.range N,∫⁻ s in {s | (j+1 : ℕ∞) ≤
          MCWDClassification.fibreMultiplicity f.representative D (F s)},
          ‖deriv (fun u : ℝ => NoWanderingDomains.stereoEmbed ((ζ+u • d : ℂ) : OnePoint ℂ)) s‖ₑ ∂(volume.restrict J) := hcake
      _ = _ := by
        apply Finset.sum_congr rfl
        intro j _hj
        have heq : {s | (j+1 : ℕ∞) ≤ MCWDClassification.fibreMultiplicity f.representative D (F s)} =
            F ⁻¹' {y ∈ (Δ : Set ℂ) | (j+1 : ℕ∞) ≤ MCWDClassification.fibreMultiplicity f.representative D y} := by
          rw [←hlevel j]
          rfl
        rw [heq]
        exact (MCWDClassification.affineSphericalTrace_eq_parameter_setIntegral ζ d J (hOpenLevel j).measurableSet).symm

/-- SAME literal radial-network sourcepiece specialization: compact
regular closure and actual target assignment are DERIVED, not supplied.
The SINGLE source bound is used by both area and ORIGINAL trace sums. -/
theorem forwardComponent_native_piece_open_area_and_original_trace_layers
    (f : PlaneMeromorphicMap) (hn : ¬ ∃ c,∀ w,f.representative w = c)
    {z : ℂ} (hz : z ∈ f.fatouSet) (n : ℕ)
    {Ω : Set ℂ} (hΩ : IsOpen Ω) (hΩk : IsCompact (closure Ω))
    (hΩV : closure Ω ⊆ f.forwardComponent z (n+1)) (a : ℂ) (R : ℝ)
    (A : Set ℂ) (hA : IsClosed A) :
    let U := (f.forwardComponent z n : Set ℂ)
    let C := connectedComponentIn ((U ∩ f.representative ⁻¹' Ω) ∩ ball 0 R) a
    let K := closure C ∩ f.representative ⁻¹' A
    ∀ x ∈ C \ K,
      let D := connectedComponentIn (C \ K) x
      let Δ := connectedComponentIn (Ω \ A) (f.representative x)
      ∃ N : ℕ,(∀ y,MCWDClassification.fibreMultiplicity f.representative D y ≤ (N : ℕ∞)) ∧
        (∀ j : ℕ,IsOpen {y ∈ Δ | (j+1 : ℕ∞) ≤ MCWDClassification.fibreMultiplicity f.representative D y}) ∧
        (∫⁻ z in D,ENNReal.ofReal ((NoWanderingDomains.sphericalDeriv
          (FunctionTheory.meromorphicSphereValue f.representative) z)^2)) =
          ∑ j ∈ Finset.range N,∫⁻ y in {y ∈ Δ | (j+1 : ℕ∞) ≤
            MCWDClassification.fibreMultiplicity f.representative D y},ENNReal.ofReal (4/(1+‖y‖^2)^2) ∧
        ∀ ζ d : ℂ,∀ J : Set ℝ,
          (∫⁻ s in J,(MCWDClassification.fibreMultiplicity f.representative D (ζ+s • d) : ℝ≥0∞)*
            ‖deriv (fun u : ℝ => NoWanderingDomains.stereoEmbed ((ζ+u • d : ℂ) : OnePoint ℂ)) s‖ₑ) =
          ∑ j ∈ Finset.range N,MCWDClassification.affineSphericalTrace ζ d J
            {y ∈ Δ | (j+1 : ℕ∞) ≤ MCWDClassification.fibreMultiplicity f.representative D y} := by
  dsimp only
  intro x hx
  obtain ⟨DO,VO,hDO,hVO,_hDc,_hVc,hDk,hDreg,_hDU,hm⟩ :=
    f.forwardComponent_network_piece_compact_regular_trace_data hn hz n hΩ hΩk hΩV a R A hA x hx
  have hh := f.compact_regular_piece_open_area_and_original_trace_layers hn DO VO hDk hDreg hm
  simpa only [hDO,hVO] using hh
end WanderingDynamics.PlaneMeromorphicMap
