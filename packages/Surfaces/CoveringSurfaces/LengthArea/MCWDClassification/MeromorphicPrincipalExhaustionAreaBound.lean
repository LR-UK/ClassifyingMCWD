module
public import MCWDClassification.MeromorphicPrincipalAreaBound
public import MCWDClassification.FiniteSphericalPlaneArea

@[expose] public section
noncomputable section
open Set Function MeasureTheory Metric Filter
open scoped Topology ENNReal
namespace WanderingDynamics.PlaneMeromorphicMap

/-- The OUTER target-exhaustion limit in Bolsch's argument, applied to the
actual marked preimages and the ORIGINAL radial circleL. The uniform
coefficient B is independent of the target stage; q, h and the null set
may vary with that stage. The pointwise geometric principal estimate is
an EXPLICIT unproved input here. Neither area finiteness nor a radial
boundary-ratio limit is supplied: the already proved actual radial
selection and area exhaustion derive those consequences.

The structural target/source exhaustion premises are available from
forwardComponent_nonproper_q_exhaustion_both_cell_traces. This consumer
does not assert that the remaining geometric principal input is proved. -/
theorem forwardComponent_spherical_area_bound_of_principal_exhaustion
    (f : PlaneMeromorphicMap) (hn : ¬ ∃ c,∀ w,f.representative w = c)
    {z : ℂ} (hz : z ∈ f.fatouSet) (n : ℕ) {a : ℂ}
    (ha : a ∈ (f.forwardComponent z n : Set ℂ))
    (Ω : ℕ → Set ℂ) (hΩm : Monotone Ω)
    (hΩo : ∀ k,IsOpen (Ω k))
    (hΩk : ∀ k,IsCompact (closure (Ω k)))
    (hΩV : ∀ k,closure (Ω k) ⊆ (f.forwardComponent z (n+1) : Set ℂ))
    (haΩ : ∀ k,f.representative a ∈ Ω k)
    (hunion : (⋃ k,connectedComponentIn
      ((f.forwardComponent z n : Set ℂ) ∩ f.representative ⁻¹' Ω k) a) =
      (f.forwardComponent z n : Set ℂ))
    {B : ℝ} (hB : 0 ≤ B) :
    let U := (f.forwardComponent z n : Set ℂ)
    let δ := NoWanderingDomains.sphericalDeriv (FunctionTheory.meromorphicSphereValue f.representative)
    let ρ := U.indicator (fun w => ENNReal.ofReal (δ w))
    let σ := fun w : ℂ => ENNReal.ofReal (4/(1+‖w‖^2)^2)
    (∀ k,∃ (q h : ℝ) (N : Set ℝ),1 ≤ q ∧ volume N = 0 ∧
      let W := U ∩ f.representative ⁻¹' Ω k
      let cuts := fun R => connectedComponentIn (W ∩ ball (0 : ℂ) R) a
      let L := fun R : ℝ => TauCeti.circleLIntegral ((frontier (cuts R) ∩ W).indicator ρ) 0 R
      ∀ R,0 < R → R ∉ N → L R < ∞ →
        q * (∫ w in cuts R,δ w ^ 2) ≤ B * (∫⁻ w in Ω k,σ w).toReal + h * (L R).toReal) →
      (∫⁻ w in U,ENNReal.ofReal (δ w ^ 2)) ≤ ENNReal.ofReal (B * (∫⁻ w : ℂ,σ w).toReal) ∧
      (∫⁻ w in U,ENNReal.ofReal (δ w ^ 2)) < ∞ := by
  dsimp only
  intro hprincipal
  let U := (f.forwardComponent z n : Set ℂ)
  let δ := NoWanderingDomains.sphericalDeriv (FunctionTheory.meromorphicSphereValue f.representative)
  let σ := fun w : ℂ => ENNReal.ofReal (4/(1+‖w‖^2)^2)
  let G := fun k => connectedComponentIn (U ∩ f.representative ⁻¹' Ω k) a
  let T : ℝ := (∫⁻ w : ℂ,σ w).toReal
  have htotal : (∫⁻ w : ℂ,σ w) < ∞ := MCWDClassification.unit_spherical_plane_area_lt_top
  have hGm : Monotone G := by
    intro k l hkl
    exact connectedComponentIn_mono a (fun _ hw => ⟨hw.1,hΩm hkl hw.2⟩)
  have hstage (k : ℕ) : (∫⁻ w in G k,ENNReal.ofReal (δ w ^ 2)) ≤ ENNReal.ofReal (B*T) := by
    obtain ⟨q,h,N,hq,hN,hp⟩ := hprincipal k
    have hqpos : 0 < q := lt_of_lt_of_le zero_lt_one hq
    have hC : 0 ≤ B * (∫⁻ w in Ω k,σ w).toReal := mul_nonneg hB ENNReal.toReal_nonneg
    have hb := (f.forwardComponent_marked_area_bound_of_principal_estimate hn hz n
      (hΩo k) (hΩk k) (hΩV k) ⟨ha,haΩ k⟩ hqpos hC N hN hp).2
    have hΩle : (∫⁻ w in Ω k,σ w).toReal ≤ T :=
      ENNReal.toReal_mono htotal.ne (lintegral_mono' Measure.restrict_le_self le_rfl)
    apply hb.trans
    apply ENNReal.ofReal_le_ofReal
    exact (div_le_self hC hq).trans (mul_le_mul_of_nonneg_left hΩle hB)
  have hbound : (∫⁻ w in U,ENNReal.ofReal (δ w ^ 2)) ≤ ENNReal.ofReal (B*T) := by
    have hGunion : (⋃ k,G k) = U := hunion
    rw [← hGunion]
    exact (setLIntegral_iUnion_of_directed _ hGm.directed_le).trans_le (iSup_le hstage)
  exact ⟨hbound,lt_of_le_of_lt hbound ENNReal.ofReal_lt_top⟩

end WanderingDynamics.PlaneMeromorphicMap
