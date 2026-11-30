module
public import MCWDClassification.MeromorphicSphericalMultiplicityArea
public import MCWDClassification.MeromorphicNetworkPieceTraceData
@[expose] public section
noncomputable section
open Set Function MeasureTheory Metric
open scoped Topology ENNReal
namespace WanderingDynamics.PlaneMeromorphicMap
/-- The CHECKED noninjective spherical area formula derives zero weighted
source area when the actual image is contained in a planar-null set. This
retains arbitrary critical points and does not assume a null pullback. -/
theorem spherical_area_zero_of_image_subset_null
    (f : PlaneMeromorphicMap) (hn : ¬ ∃ c,∀ w,f.representative w = c)
    (U : TopologicalSpace.Opens ℂ) (hU : (U : Set ℂ) ⊆ f.regularSet)
    {S A : Set ℂ} (hS : MeasurableSet S) (hSU : S ⊆ U)
    (him : f.representative '' S ⊆ A) (hA : volume A = 0) :
    (∫⁻ z in S,ENNReal.ofReal ((NoWanderingDomains.sphericalDeriv
      (FunctionTheory.meromorphicSphereValue f.representative) z)^2)) = 0 := by
  rw [f.spherical_area_eq_integral_fibre_count hn U hU hS hSU]
  suffices hzero : (fun y : ℂ => ({z ∈ S | f.representative z = y}.encard : ℝ≥0∞) *
      ENNReal.ofReal (4/(1+‖y‖^2)^2)) =ᵐ[volume] fun _ => 0 by
    rw [lintegral_congr_ae hzero,lintegral_zero]
  have hnot : ∀ᵐ y : ℂ ∂volume,y ∉ A := by
    rw [ae_iff]
    convert hA using 1
    congr 1
    ext y
    exact not_not
  filter_upwards [hnot] with y hy
  have he : {z ∈ S | f.representative z = y} = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro z hz
    exact hy (him ⟨z,hz.1,hz.2⟩)
  rw [he,encard_empty,ENat.toENNReal_zero,zero_mul]

/-- The SAME compact lifted cut network K has zero spherical weighted
area, derived from its actual image in the null target network. Compact
regularity and source measurability are supplied by the actual Fatou cut. -/
theorem forwardComponent_compact_network_spherical_area_zero
    (f : PlaneMeromorphicMap) (hn : ¬ ∃ c,∀ w,f.representative w = c)
    {z : ℂ} (hz : z ∈ f.fatouSet) (n : ℕ)
    {Ω : Set ℂ} (hΩk : IsCompact (closure Ω))
    (hΩV : closure Ω ⊆ f.forwardComponent z (n+1)) (a : ℂ) (R : ℝ)
    (A : Set ℂ) (hA : IsClosed A) (hAnull : volume A = 0) :
    let C := connectedComponentIn (((f.forwardComponent z n : Set ℂ) ∩ f.representative ⁻¹' Ω) ∩ ball 0 R) a
    let K := closure C ∩ f.representative ⁻¹' A
    (∫⁻ z in K,ENNReal.ofReal ((NoWanderingDomains.sphericalDeriv
      (FunctionTheory.meromorphicSphereValue f.representative) z)^2)) = 0 := by
  dsimp only
  let C := connectedComponentIn (((f.forwardComponent z n : Set ℂ) ∩ f.representative ⁻¹' Ω) ∩ ball 0 R) a
  let K := closure C ∩ f.representative ⁻¹' A
  have hreg : closure C ⊆ f.regularSet :=
    (f.forwardComponent_compact_target_radial_cut_area hn hz n Ω hΩk hΩV a R).2.1
  have hK : IsClosed K := (f.analyticOnNhd_regularSet.continuousOn.mono hreg).preimage_isClosed_of_isClosed isClosed_closure hA
  let U : TopologicalSpace.Opens ℂ := ⟨f.regularSet,f.isOpen_regularSet⟩
  exact f.spherical_area_zero_of_image_subset_null hn U Subset.rfl hK.measurableSet
    (inter_subset_left.trans hreg) (by rintro y ⟨p,hp,rfl⟩;exact hp.2) hAnull
end WanderingDynamics.PlaneMeromorphicMap
