module
public import MCWDClassification.MeromorphicInjectiveSphericalArea
public import MCWDClassification.HolomorphicRegularInjectivePartition

@[expose] public section
noncomputable section
open Set Function MeasureTheory
open scoped ENNReal
namespace WanderingDynamics.PlaneMeromorphicMap

/-- Critical points in the ACTUAL regular source have zero unit-sphere
speed. The critical source contributes zero weighted spherical area. -/
theorem sphericalDeriv_sphereValue_eq_zero_of_critical
    (f : PlaneMeromorphicMap) {z : ℂ} (hz : z ∈ f.regularSet)
    (hd : deriv f.representative z = 0) :
    NoWanderingDomains.sphericalDeriv
      (FunctionTheory.meromorphicSphereValue f.representative) z = 0 := by
  rw [f.sphericalDeriv_sphereValue_eq hz,hd]
  simp

/-- Delete the critical SOURCE from an actual weighted area integral.
No countability or measure-zero assertion about that source set is needed:
its spherical Jacobian is pointwise zero. The target weight is arbitrary. -/
theorem spherical_weighted_lintegral_eq_noncritical
    (f : PlaneMeromorphicMap) (U : TopologicalSpace.Opens ℂ)
    (hU : (U : Set ℂ) ⊆ f.regularSet)
    {S : Set ℂ} (hS : MeasurableSet S) (hSU : S ⊆ U) (g : ℂ → ℝ≥0∞) :
    (∫⁻ z in S, ENNReal.ofReal ((NoWanderingDomains.sphericalDeriv
      (FunctionTheory.meromorphicSphereValue f.representative) z)^2) * g (f.representative z)) =
    ∫⁻ z in {w ∈ S | deriv f.representative w ≠ 0},
      ENNReal.ofReal ((NoWanderingDomains.sphericalDeriv
        (FunctionTheory.meromorphicSphereValue f.representative) z)^2) * g (f.representative z) := by
  classical
  let G := {z ∈ (U : Set ℂ) | deriv f.representative z ≠ 0}
  let H := fun z => ENNReal.ofReal ((NoWanderingDomains.sphericalDeriv
      (FunctionTheory.meromorphicSphereValue f.representative) z)^2) * g (f.representative z)
  obtain ⟨A,hA,_,_,_,hcover⟩ :=
    MCWDClassification.exists_measurable_injective_partition_of_holomorphic_regular_set
      U.isOpen (f.analyticOnNhd_regularSet.mono hU).differentiableOn
  have hG : MeasurableSet G := by
    rw [show G = ⋃ n, A n from hcover.symm]
    exact MeasurableSet.iUnion hA
  have hzero : (∫⁻ z in S \ G, H z) = 0 := by
    calc
      _ = ∫⁻ z in S \ G, (0 : ℝ≥0∞) := by
        apply setLIntegral_congr_fun (hS.diff hG)
        intro z hz
        have hd : deriv f.representative z = 0 := by
          by_contra hd
          exact hz.2 ⟨hSU hz.1,hd⟩
        simp only [H,f.sphericalDeriv_sphereValue_eq_zero_of_critical (hU (hSU hz.1)) hd,
          zero_pow (by decide : (2 : ℕ) ≠ 0), ENNReal.ofReal_zero,zero_mul]
      _ = 0 := by simp
  have hsplit := lintegral_inter_add_sdiff (μ := volume) H S hG
  rw [hzero,add_zero] at hsplit
  have heq : S ∩ G = {z ∈ S | deriv f.representative z ≠ 0} := by
    ext z
    constructor
    · exact fun h => ⟨h.1,h.2.2⟩
    · exact fun h => ⟨h.1,hSU h.1,h.2⟩
  rw [heq] at hsplit
  exact hsplit.symm

end WanderingDynamics.PlaneMeromorphicMap
