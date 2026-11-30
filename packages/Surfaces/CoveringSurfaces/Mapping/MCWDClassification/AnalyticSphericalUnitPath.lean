module
public import MCWDClassification.AnalyticSphericalEdgeVariation
public import MCWDClassification.EmbeddedSubarcUnitParameterisation
public import Mathlib.Topology.Path
@[expose] public section
noncomputable section
open Set Function Filter MeasureTheory
open scoped ENNReal Topology unitInterval
namespace MCWDClassification
/-- The increasing affine unit reparametrization preserves the entire
original metric variation, without differentiating either curve. -/
theorem affine_unit_interval_eVariationOn_eq
    {E : Type*} [TopologicalSpace E] [WeakPseudoEMetricSpace E]
    (f : ℝ → E) {a b : ℝ} (hab : a < b) :
    eVariationOn (fun t : I => f (a + (b-a)*(t : ℝ))) univ =
      eVariationOn f (Icc a b) := by
  let L : I → ℝ := fun t => a+(b-a)*(t : ℝ)
  have hLm : MonotoneOn L univ := by
    intro x _ y _ hxy
    change (x : ℝ) ≤ (y : ℝ) at hxy
    simpa only [L,add_comm] using
      add_le_add_left (mul_le_mul_of_nonneg_left hxy (sub_nonneg.mpr hab.le)) a
  have hLI : L '' univ = Icc a b := by
    ext x
    constructor
    · rintro ⟨t,_,rfl⟩
      rcases t.property with ⟨ht0,ht1⟩
      dsimp only [L]
      constructor
      · exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hab.le) ht0)
      · calc
          a+(b-a)*(t : ℝ) ≤ a+(b-a)*1 :=
            by simpa only [add_comm] using
              add_le_add_left (mul_le_mul_of_nonneg_left ht1 (sub_nonneg.mpr hab.le)) a
          _ = b := by ring
    · intro hx
      refine ⟨(iccHomeoI a b hab) ⟨x,hx⟩,mem_univ _,?_⟩
      have heq (t : I) : L t = ((iccHomeoI a b hab).symm t : ℝ) := by
        simp only [iccHomeoI_symm_apply_coe,L,add_comm]
      rw [heq]
      simp only [Homeomorph.symm_apply_apply]
  change eVariationOn (f ∘ L) univ = _
  rw [eVariationOn.comp_eq_of_monotoneOn f L hLm,hLI]

/-- A genuine embedded closed interval gives a literal unit path, retaining
both original closed and open carriers and its original endpoints. -/
theorem embedded_interval_unit_path
    {K : Type*} [TopologicalSpace K] (δ : ℝ → K) {a b : ℝ} (hab : a < b)
    (hc : ContinuousOn δ (Icc a b)) (hi : InjOn δ (Icc a b)) :
    ∃ γ : Path (δ a) (δ b),
      (∀ t : I,γ t = δ (a+(b-a)*(t : ℝ))) ∧ Injective γ ∧
      range γ = δ '' Icc a b ∧ γ '' Ioo (0 : I) 1 = δ '' Ioo a b := by
  obtain ⟨huc,hui,hu0,hu1,huclosed,huopen⟩ :=
    embedded_interval_unit_parameterisation δ a b hab hc hi
  let γ : Path (δ a) (δ b) := {
    toFun := fun t => δ (a+(b-a)*(t : ℝ))
    continuous_toFun := huc.comp_continuous continuous_subtype_val (fun t => t.property)
    source' := hu0
    target' := hu1 }
  refine ⟨γ,fun _ => rfl,?_,?_,?_⟩
  · intro s t hst
    apply Subtype.ext
    exact hui s.property t.property hst
  · rw [← huclosed]
    ext y
    constructor
    · rintro ⟨t,rfl⟩
      exact ⟨(t : ℝ),t.property,rfl⟩
    · rintro ⟨t,ht,rfl⟩
      exact ⟨⟨t,ht⟩,rfl⟩
  · rw [← huopen]
    ext y
    constructor
    · rintro ⟨t,ht,rfl⟩
      exact ⟨(t : ℝ),ht,rfl⟩
    · rintro ⟨t,ht,rfl⟩
      exact ⟨⟨t,⟨ht.1.le,ht.2.le⟩⟩,ht,rfl⟩

/-- Separator-ready actual complex unit path from the SAME retained
carrier and analytic ambient edge. The right-hand side remains the
original ambient-speed integral on (a,b); no clamp is differentiated. -/
theorem analytic_spherical_interval_unit_path
    {S : Set ℂ} (δ : ℝ → S) {β : ℝ → ℂ} {a b : ℝ} (hab : a < b)
    (hc : ContinuousOn δ (Icc a b)) (hi : InjOn δ (Icc a b))
    (hβ : AnalyticOnNhd ℝ β (Icc a b))
    (hsame : ∀ t ∈ Icc a b,β t = (δ t : ℂ)) :
    ∃ γ : Path (δ a : ℂ) (δ b : ℂ),
      (∀ t : I,γ t = (δ (a+(b-a)*(t : ℝ)) : ℂ)) ∧ Injective γ ∧
      range γ = (fun t => (δ t : ℂ)) '' Icc a b ∧
      γ '' Ioo (0 : I) 1 = (fun t => (δ t : ℂ)) '' Ioo a b ∧
      eVariationOn (fun t => NoWanderingDomains.stereoEmbed (γ t : OnePoint ℂ)) univ ≤
        ∫⁻ t in Ioo a b,ENNReal.ofReal (2*‖deriv β t‖/(1+‖β t‖^2)) := by
  have hdc : ContinuousOn (fun t => (δ t : ℂ)) (Icc a b) :=
    continuous_subtype_val.comp_continuousOn hc
  have hdi : InjOn (fun t => (δ t : ℂ)) (Icc a b) := by
    intro x hx y hy hxy
    exact hi hx hy (Subtype.ext hxy)
  obtain ⟨γ,hγ,hγi,hγclosed,hγopen⟩ :=
    embedded_interval_unit_path (fun t => (δ t : ℂ)) hab hdc hdi
  refine ⟨γ,hγ,hγi,hγclosed,hγopen,?_⟩
  have heq : (fun t : I => NoWanderingDomains.stereoEmbed (γ t : OnePoint ℂ)) =
      fun t : I => NoWanderingDomains.stereoEmbed
        ((δ (a+(b-a)*(t : ℝ)) : ℂ) : OnePoint ℂ) := by
    funext t
    rw [hγ t]
  rw [heq,affine_unit_interval_eVariationOn_eq
    (fun t => NoWanderingDomains.stereoEmbed ((δ t : ℂ) : OnePoint ℂ)) hab]
  exact subtype_carrier_spherical_variation_le_ambient_speed_integral hab.le hβ hsame
end MCWDClassification
