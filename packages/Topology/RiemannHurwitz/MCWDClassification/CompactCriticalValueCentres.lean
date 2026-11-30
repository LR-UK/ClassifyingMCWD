module
public import MCWDClassification.ProperHolomorphicCriticalValues

@[expose] public section
open Set Function Topology
open scoped Topology
noncomputable section
namespace MCWDClassification

/-- Ambient-plane form of the checked compact-target critical-value
finiteness theorem. The compact set is contained in the actual target. -/
theorem finite_plane_criticalValues_over_compact
    {f : ℂ → ℂ} (U V : TopologicalSpace.Opens ℂ) (hm : MapsTo f U V)
    (hf : DifferentiableOn ℂ f U) (hp : IsProperMap (hm.restrict f U V))
    (ho : IsOpenMap (hm.restrict f U V)) {K : Set ℂ}
    (hK : IsCompact K) (hKV : K ⊆ V) : (K ∩ planeCriticalValues f U).Finite := by
  let L : Set V := (Subtype.val : V → ℂ) ⁻¹' K
  have hLK : (Subtype.val : V → ℂ) '' L = K := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact hw
    · intro hz
      exact ⟨⟨z, hKV hz⟩, hz, rfl⟩
  have hL : IsCompact L := IsEmbedding.subtypeVal.isCompact_iff.mpr (hLK.symm ▸ hK)
  have hfin := (finite_criticalValues_over_compact_of_proper_open U V hm hf hp ho hL).image
    (Subtype.val : V → ℂ)
  apply hfin.subset
  rintro z ⟨hzK, hzc⟩
  exact ⟨⟨z, hKV hzK⟩, ⟨hzK, hzc⟩, rfl⟩

/-- For a relatively compact target region with regular frontier, all
critical values in its closure form an actual finite set in its interior.
This supplies the complete set of centres for the compact RH excision. -/
theorem finite_critical_values_inside_regular_frontier
    {f : ℂ → ℂ} (U V : TopologicalSpace.Opens ℂ) (hm : MapsTo f U V)
    (hf : DifferentiableOn ℂ f U) (hp : IsProperMap (hm.restrict f U V))
    (ho : IsOpenMap (hm.restrict f U V)) (Ω : Set ℂ) (hΩ : IsOpen Ω)
    (hΩc : IsCompact (closure Ω)) (hΩV : closure Ω ⊆ V)
    (hreg : ∀ z ∈ U, f z ∈ frontier Ω → deriv f z ≠ 0) :
    ∃ s : Finset ℂ, (s : Set ℂ) = closure Ω ∩ planeCriticalValues f U ∧
      (s : Set ℂ) ⊆ Ω := by
  classical
  have hfin := finite_plane_criticalValues_over_compact U V hm hf hp ho hΩc hΩV
  refine ⟨hfin.toFinset, hfin.coe_toFinset, ?_⟩
  intro y hy
  have hyc : y ∈ closure Ω ∩ planeCriticalValues f U := hfin.mem_toFinset.mp hy
  by_contra hyn
  have hyfront : y ∈ frontier Ω := by
    rw [hΩ.frontier_eq]
    exact ⟨hyc.1, hyn⟩
  obtain ⟨z, ⟨hzU, hzd⟩, hzy⟩ := hyc.2
  exact hreg z hzU (hzy.symm ▸ hyfront) hzd

end MCWDClassification