module
public import MCWDClassification.MeromorphicRadialCutArea
@[expose] public section
noncomputable section
open Set Function Filter Metric MeasureTheory
open scoped Topology ENNReal
namespace WanderingDynamics.PlaneMeromorphicMap
/-- The actual compact regular cut DERIVES integrability on every literal
native sourcepiece. Thus its squared spherical-derivative lintegral.toReal
is exactly the original Bochner area, before any boundary-mean application.
No source area identity or integrability certificate is an extra premise. -/
theorem forwardComponent_native_piece_spherical_lintegral_toReal_eq_integral
    (f : PlaneMeromorphicMap) (hn : ¬ ∃ c,∀ w,f.representative w = c)
    {z : ℂ} (hz : z ∈ f.fatouSet) (n : ℕ)
    {Ω : Set ℂ} (hΩk : IsCompact (closure Ω))
    (hΩV : closure Ω ⊆ f.forwardComponent z (n+1)) (a : ℂ) (R : ℝ) (A : Set ℂ) :
    let C := connectedComponentIn (((f.forwardComponent z n : Set ℂ) ∩ f.representative ⁻¹' Ω) ∩ ball 0 R) a
    let K := closure C ∩ f.representative ⁻¹' A
    let δ := NoWanderingDomains.sphericalDeriv (FunctionTheory.meromorphicSphereValue f.representative)
    ∀ x : ℂ,
      let D := connectedComponentIn (C \ K) x
      IntegrableOn (fun y => δ y^2) D ∧
        (∫⁻ y in D,ENNReal.ofReal (δ y^2)).toReal = ∫ y in D,δ y^2 := by
  dsimp only
  intro x
  let C := connectedComponentIn (((f.forwardComponent z n : Set ℂ) ∩ f.representative ⁻¹' Ω) ∩ ball 0 R) a
  let K := closure C ∩ f.representative ⁻¹' A
  let D := connectedComponentIn (C \ K) x
  let δ := NoWanderingDomains.sphericalDeriv (FunctionTheory.meromorphicSphereValue f.representative)
  have hInt := (f.forwardComponent_compact_target_radial_cut_area hn hz n Ω hΩk hΩV a R).2.2
  have hDcl : D ⊆ closure C := ((connectedComponentIn_subset _ _).trans sdiff_subset).trans subset_closure
  have hDint : IntegrableOn (fun y => δ y^2) D := hInt.mono_set hDcl
  refine ⟨hDint,?_⟩
  have heq := ofReal_integral_eq_lintegral_ofReal hDint (ae_of_all _ (fun _ => sq_nonneg _))
  rw [←heq,ENNReal.toReal_ofReal (integral_nonneg (fun _ => sq_nonneg _))]
end WanderingDynamics.PlaneMeromorphicMap
