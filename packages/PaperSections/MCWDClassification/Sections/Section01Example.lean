module
public import MCWDClassification.BlaschkeModelLocalIsometry
public import MCWDClassification.BlaschkeModelRealisedConnectivity
public import MCWDClassification.GlobalIsometryInjectivity
public import MCWDClassification.MeromorphicGlobalBehaviour

@[expose] public section
open Set Function
noncomputable section
namespace MCWDClassification
namespace BlaschkeModelRealisation
variable {D : ModelInfiniteHoleData}

/-- The same actual degree-two restrictions prevent a single eventual time
threshold for every noncoalescing pair in the original wandering domain. -/
theorem wanderingNotGloballyEventuallyIsometric (R : BlaschkeModelRealisation D) :
    ¬ R.map.WanderingGloballyEventuallyIsometric (R.isWanderingDomain_domain 0) := by
  intro h
  apply HyperbolicSystem.not_globallyEventuallyIsometric_of_noninjective_coverings
    (R.map.wanderingModel (R.isWanderingDomain_domain 0))
    (fun n => R.forwardComponentMap_surjective
      (R.map.wanderingBasePoint (R.isWanderingDomain_domain 0)).property n)
    (fun n => R.forwardComponentMap_not_injective
      (R.map.wanderingBasePoint (R.isWanderingDomain_domain 0)).property n)
  exact (R.map.wanderingGloballyEventuallyIsometric_iff (R.isWanderingDomain_domain 0)).mp h

end BlaschkeModelRealisation

/--Source: source/MCWD.pdf.                    
                                                                          
                                                                        
                                                                       
                                                                         
                                                                         
                                                                             -/
theorem theorem_1_6 :
    ∃ g : WanderingDynamics.PlaneMeromorphicMap,
      ¬ FunctionTheory.IsRationalMeromorphic g.representative ∧
      ∃ U : Set ℂ, ∃ hU : g.IsWanderingDomain U,
        g.WanderingLocallyEventuallyIsometric hU ∧
        ¬ g.WanderingGloballyEventuallyIsometric hU := by
  obtain ⟨D⟩ := ModelInfiniteHoleData.nonempty
  obtain ⟨R⟩ := BlaschkeModelRealisation.nonempty D
  exact ⟨R.map, R.nonrational, R.domain 0, R.isWanderingDomain_domain 0,
    R.wanderingLocallyEventuallyIsometric, R.wanderingNotGloballyEventuallyIsometric⟩

end MCWDClassification
