module
public import MCWDClassification.ProperHolomorphicDegreeConstancy

@[expose] public section
open Set Function
open scoped BigOperators Topology Manifold
noncomputable section
namespace MCWDClassification

/-- On a finite set the retained-infinity total ramification is the
actual finite sum of local critical multiplicities. -/
theorem totalRamification_eq_sum_of_finite {f : ℂ → ℂ} {K : Set ℂ} (hK : K.Finite) :
    totalRamification f K = ∑ z ∈ hK.toFinset, ramificationMultiplicity f z := by
  classical
  let := hK.fintype
  have he : (∑ z : K, ramificationMultiplicity f z) =
      ∑ z ∈ hK.toFinset, ramificationMultiplicity f z :=
    (Finset.sum_subtype hK.toFinset (fun _ => Set.mem_toFinset)
      (ramificationMultiplicity f)).symm
  rw [← he]
  apply le_antisymm
  · apply iSup_le
    intro s
    exact Finset.sum_le_sum_of_subset (Finset.subset_univ s)
  · exact le_iSup (fun s : Finset K => ∑ z ∈ s, ramificationMultiplicity f z) Finset.univ

/-- A finite fibre's weighted degree is its number of distinct points
plus its actual ramification defect. This is the local correction term
used by Riemann–Hurwitz, not the global surface-connectivity identity. -/
theorem fibreMultiplicity_eq_encard_add_ramification {f : ℂ → ℂ} {U : Set ℂ} {y : ℂ}
    (hf : AnalyticOnNhd ℂ f U) (hfin : (U ∩ f ⁻¹' {y}).Finite) :
    fibreMultiplicity f U y = (U ∩ f ⁻¹' {y}).encard +
      totalRamification f (U ∩ f ⁻¹' {y}) := by
  classical
  have hcard : (hfin.toFinset.card : ℕ∞) = (U ∩ f ⁻¹' {y}).encard :=
    (Set.encard_coe_eq_coe_finsetCard hfin.toFinset).symm.trans
      (congrArg Set.encard hfin.coe_toFinset)
  rw [fibreMultiplicity_eq_sum_of_finite hfin, totalRamification_eq_sum_of_finite hfin]
  calc
    (∑ z ∈ hfin.toFinset, localMultiplicity f z) =
        (∑ z ∈ hfin.toFinset, ramificationMultiplicity f z) + ∑ _z ∈ hfin.toFinset, (1 : ℕ∞) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun z hz =>
        (ramificationMultiplicity_add_one (hf z (hfin.mem_toFinset.mp hz).1)).symm)
    _ = (U ∩ f ⁻¹' {y}).encard + ∑ z ∈ hfin.toFinset, ramificationMultiplicity f z := by
      simp only [Finset.sum_const, nsmul_one, hcard, add_comm]

/-- The actual common positive finite degree bounds and counts the
ramification defect at every target value of the proper map. No local or
global Riemann–Hurwitz equation is supplied as a hypothesis. -/
theorem exists_finite_degree_with_fibre_ramification_defects
    {f : ℂ → ℂ} (U V : TopologicalSpace.Opens ℂ)
    [Nonempty U] [PreconnectedSpace V] (hm : MapsTo f U V)
    (hf : DifferentiableOn ℂ f U) (hp : IsProperMap (hm.restrict f U V))
    (ho : IsOpenMap (hm.restrict f U V)) :
    ∃ d : ℕ, 0 < d ∧ ∀ y : V,
      ((U : Set ℂ) ∩ f ⁻¹' {(y : ℂ)}).encard +
        totalRamification f ((U : Set ℂ) ∩ f ⁻¹' {(y : ℂ)}) = (d : ℕ∞) := by
  obtain ⟨d, hd, hc⟩ := exists_finite_analytic_degree_of_proper_open U V hm hf hp ho
  refine ⟨d, hd, fun y => ?_⟩
  rw [← fibreMultiplicity_eq_encard_add_ramification (hf.analyticOnNhd U.isOpen)
    (plane_fibre_finite_of_proper_open U V hm hf hp ho y)]
  exact hc y

end MCWDClassification
