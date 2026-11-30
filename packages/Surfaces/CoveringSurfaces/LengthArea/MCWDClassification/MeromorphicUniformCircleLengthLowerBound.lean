module
public import MCWDClassification.MeromorphicUniformCircularExitArcs
public import MCWDClassification.MeromorphicCircleArcDisplacement

@[expose] public section
noncomputable section
open Set Filter Function Metric MeasureTheory
open scoped Topology ENNReal
namespace WanderingDynamics.PlaneMeromorphicMap

/-- Noshiro's actual geometric lower bound on the ORIGINAL circular length:
under finite total area, actual nonproperness, finite source connectivity
and target>=3 derive one fixed positive lower bound on EVERY large circleL.
All arc, complement, target-margin, sphere-continuity and speed ingredients
are proved; no geometric length lower bound is an assumed input. -/
theorem nonproper_finite_connectivity_finite_area_circleL_lower_bound
    (f : PlaneMeromorphicMap) (hn : ¬ ∃ c, ∀ w, f.representative w = c)
    (htrans : ¬ FunctionTheory.IsRationalMeromorphic f.representative)
    {z : ℂ} (hz : z ∈ f.fatouSet) (n : ℕ)
    (hnp : ¬ IsProperMap (f.forwardComponentMap hn hz n))
    (hfinite : MCWDClassification.sphereConnectivity (f.forwardComponent z n : Set ℂ) < ⊤)
    (hthree : 3 ≤ MCWDClassification.sphereConnectivity (f.forwardComponent z (n+1) : Set ℂ))
    (harea : (∫⁻ x in (f.forwardComponent z n : Set ℂ), ENNReal.ofReal
      ((NoWanderingDomains.sphericalDeriv
        (FunctionTheory.meromorphicSphereValue f.representative) x)^2)) ≠ ⊤) :
    ∃ c : ℝ, 0 < c ∧ ∃ R₀ : ℝ, ∀ R : ℝ, R₀ < R →
      ENNReal.ofReal c < TauCeti.circleLIntegral
        ((f.forwardComponent z n : Set ℂ).indicator (fun w => ENNReal.ofReal
          (NoWanderingDomains.sphericalDeriv
            (FunctionTheory.meromorphicSphereValue f.representative) w))) 0 R := by
  obtain ⟨η,hη,R₀,hArcs⟩ :=
    f.nonproper_finite_connectivity_finite_area_uniform_circular_exit_arcs
      hn htrans hz n hnp hfinite hthree harea
  have hUreg : (f.forwardComponent z n : Set ℂ) ⊆ f.regularSet := fun x hx =>
    f.fatouSet_subset_validOrbitSet
      (f.fatouComponent_subset_fatouSet ((f.representative^[n]) z) hx) 0
  refine ⟨(η : ℝ),by exact_mod_cast hη,R₀,fun R hR => ?_⟩
  obtain ⟨hRpos,a,b,hab,hb,_,hinside,hsep⟩ := hArcs R hR
  have hdisp := f.circle_arc_spherical_displacement_le_supported_circleL
    (f.forwardComponent z n) hUreg hRpos hab hb hinside
  simpa only [ENNReal.ofReal_coe_nnreal] using hsep.trans_le hdisp

end WanderingDynamics.PlaneMeromorphicMap
