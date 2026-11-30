module
public import MCWDClassification.MeromorphicInfinityRational
public import MCWDClassification.MeromorphicNonproperInfinityCluster
@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Function Filter
open scoped Topology
namespace WanderingDynamics.PlaneMeromorphicMap
/-- The actual normal meromorphic plane convention has precisely the
classical rational/meromorphic-at-infinity equivalence. Arbitrary values
at poles are handled through the existing germ-based rationality notion. -/
theorem rational_iff_meromorphic_at_infinity (f : PlaneMeromorphicMap) :
    FunctionTheory.IsRationalMeromorphic f.representative ↔
      MeromorphicAt (fun z : ℂ => f.representative z⁻¹) 0 :=
  MCWDClassification.normal_meromorphic_rational_iff_meromorphic_inverse_zero f.normal

/-- The manuscript's ACTUAL transcendental hypothesis rules out meromorphic
extension at infinity. Great Picard and cluster infinite-valence inputs
remain separate; no such theorem is inferred from this classification. -/
theorem not_meromorphic_at_infinity_of_transcendental (f : PlaneMeromorphicMap)
    (htrans : ¬ FunctionTheory.IsRationalMeromorphic f.representative) :
    ¬ MeromorphicAt (fun z : ℂ => f.representative z⁻¹) 0 :=
  fun hInf => htrans (f.rational_iff_meromorphic_at_infinity.mpr hInf)
end WanderingDynamics.PlaneMeromorphicMap
