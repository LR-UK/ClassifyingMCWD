module
public import MCWDClassification.NamedPhysicalBoundaryFibreTransport
public import MCWDClassification.ActualRelativeTargetIntervalAccounting
public import MCWDClassification.ActualRelativeBoundaryFibre
@[expose] public section
noncomputable section
open Set Filter Function Metric MeasureTheory
open scoped Topology BigOperators ENNReal
namespace WanderingDynamics.PlaneMeromorphicMap

/-- Integrate the DERIVED local canonical side formula in ONE retained
physical chart. Compact residual exclusion transports the same named fibre
along a genuine interval; exact 1D substitution on the actual original
circle support then gives the local integral identity. This adapter consumes
already proved named local count data; the actual application constructs
them from the cut, not as extra mapping or target-partition hypotheses. -/
theorem relative_physical_chart_local_side_integral
    (f : PlaneMeromorphicMap) (hn : ¬ ∃ c,∀ w,f.representative w = c)
    {z : ℂ} (hz : z ∈ f.fatouSet) (n : ℕ)
    {Ω : Set ℂ} (hΩ : IsOpen Ω) (hΩk : IsCompact (closure Ω))
    (hΩV : closure Ω ⊆ f.forwardComponent z (n+1))
    (a : ℂ) {R : ℝ} (hR : 0 < R)
    (hcritical : ∀ p ∈ (f.forwardComponent z n : Set ℂ),‖p‖ = R → deriv f.representative p ≠ 0)
    (C : Set ℂ) (hCeq : C = connectedComponentIn
      (((f.forwardComponent z n : Set ℂ) ∩ f.representative ⁻¹' Ω) ∩ ball 0 R) a)
    (y₀ : ℂ) (_hyΩ : y₀ ∈ Ω) (hyseam : y₀ ≠ f.representative (circleMap 0 R Real.pi))
    (e : OpenPartialHomeomorph ℂ ℂ) (hye : y₀ ∈ e.source)
    (he : AnalyticOnNhd ℂ e e.source) (hei : AnalyticOnNhd ℂ e.symm e.target)
    (he0 : e y₀ = 0) (haxis : ∀ w ∈ e.source,w ∈ f.representative '' frontier C ↔ (e w).re = 0)
    (hB : (frontier C ∩ f.representative ⁻¹' {y₀}).Finite)
    (q : ↥(frontier C ∩ f.representative ⁻¹' {y₀}) → OpenPartialHomeomorph ℂ ℂ)
    (hq : ∀ p,(q p : ℂ → ℂ) = f.representative)
    (hpq : ∀ p : ↥(frontier C ∩ f.representative ⁻¹' {y₀}),p.val ∈ (q p).source)
    (hpair : Pairwise (fun p j => Disjoint (q p).source (q j).source))
    (hgerm : ∀ p,∀ᶠ w in 𝓝 y₀,w ∈ f.representative '' (frontier C ∩ (q p).source) ↔ w ∈ f.representative '' frontier C)
    (P : MCWDClassification.TwoSidedCurvePlaque (f.representative '' frontier C) y₀)
    (hPΩ : P.neighborhood ⊆ Ω) (N : ℕ)
    (hedge : ∀ w ∈ (f.representative '' frontier C) ∩ P.neighborhood,
      MCWDClassification.fibreMultiplicity f.representative C w = MCWDClassification.fibreMultiplicity f.representative C y₀)
    (hmass : ∀ l ∈ P.lower,∀ r ∈ P.upper,∀ speed : ℝ≥0∞,
      (∑ j ∈ Finset.range N,
        ((if ¬ (j+1 : ℕ∞) ≤ MCWDClassification.fibreMultiplicity f.representative C y₀ ∧
              (j+1 : ℕ∞) ≤ MCWDClassification.fibreMultiplicity f.representative C l then speed else 0) +
         (if ¬ (j+1 : ℕ∞) ≤ MCWDClassification.fibreMultiplicity f.representative C y₀ ∧
              (j+1 : ℕ∞) ≤ MCWDClassification.fibreMultiplicity f.representative C r then speed else 0))) =
        ((frontier C ∩ f.representative ⁻¹' {y₀}).encard : ℝ≥0∞) * speed) :
    let U := (f.forwardComponent z n : Set ℂ)
    let W := U ∩ f.representative ⁻¹' Ω
    let Θ := circleMap (0 : ℂ) R ⁻¹' (frontier C ∩ W) ∩ Ioo (-Real.pi) Real.pi
    let G := circleMap (0 : ℂ) R ⁻¹' (U ∩ f.representative ⁻¹' e.source)
    let h : ℝ → ℝ := fun θ => (e (f.representative (circleMap 0 R θ))).im
    let β : ℝ → ℂ := fun v => e.symm ((v : ℂ)*Complex.I)
    ∃ ε : ℝ, 0 < ε ∧
      (∀ v ∈ Ioo (-ε) ε,(v : ℂ)*Complex.I ∈ e.target ∧ β v ∈ P.neighborhood ∧ β v ≠ f.representative (circleMap 0 R Real.pi)) ∧
      let S := Θ ∩ (G ∩ h ⁻¹' Ioo (-ε) ε)
      MeasurableSet S ∧ S ⊆ Θ ∧
      (∀ v ∈ Ioo (-ε) ε,{p ∈ circleMap 0 R '' Θ | f.representative p = β v}.encard =
        (frontier C ∩ f.representative ⁻¹' {y₀}).encard) ∧
      ∀ l ∈ P.lower,∀ r ∈ P.upper,
        (∫⁻ θ in S,ENNReal.ofReal |R| * ENNReal.ofReal
          (NoWanderingDomains.sphericalDeriv (FunctionTheory.meromorphicSphereValue f.representative) (circleMap 0 R θ))) =
        ∫⁻ v in Ioo (-ε) ε,∑ j ∈ Finset.range N,
          ((if ¬ (j+1 : ℕ∞) ≤ MCWDClassification.fibreMultiplicity f.representative C (β v) ∧
                (j+1 : ℕ∞) ≤ MCWDClassification.fibreMultiplicity f.representative C l then
              ENNReal.ofReal (2 * ‖deriv β v‖ / (1+‖β v‖^2)) else 0) +
           (if ¬ (j+1 : ℕ∞) ≤ MCWDClassification.fibreMultiplicity f.representative C (β v) ∧
                (j+1 : ℕ∞) ≤ MCWDClassification.fibreMultiplicity f.representative C r then
              ENNReal.ofReal (2 * ‖deriv β v‖ / (1+‖β v‖^2)) else 0)) := by
  subst C
  let U := (f.forwardComponent z n : Set ℂ)
  let W := U ∩ f.representative ⁻¹' Ω
  let C := connectedComponentIn (W ∩ ball (0 : ℂ) R) a
  let Θ := circleMap (0 : ℂ) R ⁻¹' (frontier C ∩ W) ∩ Ioo (-Real.pi) Real.pi
  let β : ℝ → ℂ := fun v => e.symm ((v : ℂ)*Complex.I)
  obtain ⟨hcl,hreg,_⟩ := f.forwardComponent_compact_target_radial_cut_area hn hz n Ω hΩk hΩV a R
  have hK : IsCompact (frontier C) := hcl.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have hF : ContinuousOn f.representative (frontier C) :=
    (f.analyticOnNhd_regularSet.mono (frontier_subset_closure.trans hreg)).continuousOn
  have hcardnear := MCWDClassification.eventually_physical_boundary_fibre_encard_eq
    hK hF hB q hq hpq hpair hgerm
  have hzT : (0 : ℂ) ∈ e.target := he0 ▸ e.map_source hye
  have hβ0 : β 0 = y₀ := by simpa only [β,Complex.ofReal_zero,zero_mul,he0] using e.left_inv hye
  have hβt : Tendsto β (𝓝 0) (𝓝 y₀) := by
    rw [← hβ0]
    have hi : ContinuousAt e.symm (((0 : ℝ) : ℂ)*Complex.I) := by
      simpa only [Complex.ofReal_zero,zero_mul] using
        e.symm.continuousOn.continuousAt (e.open_target.mem_nhds hzT)
    exact hi.comp (f := fun v : ℝ => (v : ℂ)*Complex.I)
      (show ContinuousAt (fun v : ℝ => (v : ℂ)*Complex.I) 0 by fun_prop)
  have hline : ContinuousAt (fun v : ℝ => (v : ℂ)*Complex.I) 0 := by fun_prop
  have htargetnear : ∀ᶠ v : ℝ in 𝓝 0,(v : ℂ)*Complex.I ∈ e.target :=
    hline.preimage_mem_nhds (by
      simpa only [Complex.ofReal_zero,zero_mul] using e.open_target.mem_nhds hzT)
  have hall : ∀ᶠ v : ℝ in 𝓝 0,
      (v : ℂ)*Complex.I ∈ e.target ∧ β v ∈ P.neighborhood ∧
      β v ≠ f.representative (circleMap 0 R Real.pi) ∧
      (β v ∈ f.representative '' frontier C → {p ∈ frontier C | f.representative p = β v}.encard =
        (frontier C ∩ f.representative ⁻¹' {y₀}).encard) := by
    filter_upwards [htargetnear,
      hβt.eventually (P.neighborhood_open.mem_nhds P.mem_neighborhood),
      hβt.eventually (isClosed_singleton.isOpen_compl.mem_nhds (by simpa only [mem_compl_iff,mem_singleton_iff] using hyseam)),
      hβt.eventually hcardnear] with v hvT hvP hvS hvC
    exact ⟨hvT,hvP,hvS,hvC⟩
  obtain ⟨ε,hε,hεall⟩ := Metric.mem_nhds_iff.mp hall
  have hdata (v : ℝ) (hv : v ∈ Ioo (-ε) ε) := hεall
    (show v ∈ ball (0 : ℝ) ε from by simpa only [mem_ball,dist_zero_right,Real.norm_eq_abs,abs_lt,mem_Ioo] using hv)
  have hphys (v : ℝ) (hv : v ∈ Ioo (-ε) ε) : β v ∈ f.representative '' frontier C := by
    apply (haxis _ (e.map_target (hdata v hv).1)).mpr
    rw [e.right_inv (hdata v hv).1]
    simp
  have hcount (v : ℝ) (hv : v ∈ Ioo (-ε) ε) :
      {p ∈ circleMap 0 R '' Θ | f.representative p = β v}.encard =
      (frontier C ∩ f.representative ⁻¹' {y₀}).encard := by
    have hf := f.forwardComponent_relative_boundary_fibre_eq_original_angular_fibre
      hn hz n hΩ hΩk hΩV a hR (β v) (hPΩ (hdata v hv).2.1) (hdata v hv).2.2.1
    exact (congrArg Set.encard hf.2.symm).trans ((hdata v hv).2.2.2 (hphys v hv))
  obtain ⟨hSm,hSsub,haccount⟩ := f.forwardComponent_relative_target_interval_physical_accounting
    hz n hΩ a hR hcritical e he hei haxis (Ioo (-ε) ε) isOpen_Ioo (fun v hv => (hdata v hv).1)
  refine ⟨ε,hε,(fun v hv => ⟨(hdata v hv).1,(hdata v hv).2.1,(hdata v hv).2.2.1⟩),hSm,hSsub,hcount,?_⟩
  intro l hl r hr
  refine haccount.trans (setLIntegral_congr_fun measurableSet_Ioo ?_)
  intro v hv
  dsimp only
  rw [hcount v hv]
  have hc := hedge _ ⟨hphys v hv,(hdata v hv).2.1⟩
  dsimp only [C,W,U,β] at hc
  rw [hc]
  exact (hmass l hl r hr (ENNReal.ofReal (2 * ‖deriv β v‖ / (1+‖β v‖^2)))).symm

end WanderingDynamics.PlaneMeromorphicMap
