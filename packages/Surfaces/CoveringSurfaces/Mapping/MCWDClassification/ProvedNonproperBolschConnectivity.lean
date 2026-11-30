module
public import MCWDClassification.MeromorphicStrongQTargetPrincipal
public import MCWDClassification.MeromorphicStrongQPrincipalContradiction
public import MCWDClassification.ConditionalBolschConnectivity
@[expose] public section
noncomputable section
open Set Function Filter Metric MeasureTheory Schoenflies MCWDClassification
open scoped Topology ENNReal
namespace WanderingDynamics.PlaneMeromorphicMap

/-- Supply the actual strong-q exhaustion callback from the UNCONDITIONAL
local metric mean and target principal estimate. No mean, principal bound,
source-area conclusion or external Bolsch assertion is a hypothesis. -/
theorem forwardComponent_strong_q_target_principal_estimate
    (f : PlaneMeromorphicMap) (hn : ¬ ∃ c,∀ w,f.representative w = c)
    {z : ℂ} (hz : z ∈ f.fatouSet) (n : ℕ)
    (hfinite : sphereConnectivity (f.forwardComponent z n : Set ℂ) < ⊤)
    {a : ℂ} (ha : a ∈ (f.forwardComponent z n : Set ℂ)) :
    f.ForwardStrongQTargetPrincipalEstimate z n a := by
  classical
  dsimp only [ForwardStrongQTargetPrincipalEstimate]
  intro Ω ho hc hk hV haΩ hQ
  obtain ⟨s,T,A,p,q,hJ,hPoly,hDis,hFront,h3,hTcard,_hImages,hAΩ,hpoly,harc,hEnds,
    hInterior,_hAFront,hPair,hCritical,hReg,l,hl,u,hu,hne,hCells,_hSC,hTraces⟩ := hQ
  have hAvoidBoundary : Disjoint (frontier Ω)
      (planeCriticalValues f.representative (f.forwardComponent z n)) :=
    hCritical.mono_left subset_union_left
  have hAvoidCuts (i : T) : Disjoint (A i)
      (planeCriticalValues f.representative (f.forwardComponent z n)) :=
    hCritical.mono_left (fun y hy => Or.inr (mem_iUnion.mpr ⟨i,hy⟩))
  have hq : 2 < Fintype.card T := by
    rw [Fintype.card_coe,hTcard]
    omega
  obtain ⟨h,N,hN,hPrincipal⟩ := f.forwardComponent_strong_q_target_principal
    hn hz n ho hc hk hV s hJ hDis hFront hPoly hAvoidBoundary A p q hAΩ hpoly harc
    hInterior (fun i => (hEnds i).2) hPair hAvoidCuts l u hl hu hne hTraces hCells a
    ⟨ha,haΩ⟩ hReg hfinite hq
  exact ⟨h,N,hN,fun R hR hRN haR _hLength => hPrincipal R hR hRN haR⟩
end WanderingDynamics.PlaneMeromorphicMap

namespace MCWDClassification
/-- The nonproper connectivity branch of Bolsch for actual transcendental
meromorphic forward Fatou maps. The original q-cut principal estimate,
source/target exhaustions and infinite-area contradiction are all proved;
no external Bolsch, properness or local metric assertion is assumed. -/
theorem nonproper_bolsch_connectivity : NonproperBolschConnectivity := by
  intro f htrans hn z hz n hnp hthree
  exact f.forwardComponent_connectivity_eq_top_of_strong_q_target_principal
    hn htrans hz n hnp hthree (fun hfinite a ha =>
      f.forwardComponent_strong_q_target_principal_estimate hn hz n hfinite ha)
end MCWDClassification
