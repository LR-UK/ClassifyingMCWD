module
public import MCWDClassification.Sections.Section06Classification
public import MCWDClassification.MeromorphicLocalIsometry
public import MCWDClassification.MeromorphicGlobalBehaviour

@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace WanderingDynamics.PlaneMeromorphicMap

/-- The complete six dynamical alternatives of manuscript Theorem1.5,
update5 lines223–237, before adding the meromorphic connectivity conclusions.
This uses the proved system classification ingredients and retains the actual
meromorphic orbit predicates. Infinitesimal types are retained in the thick
branches to support the subsequent connectivity assembly. -/
theorem wandering_dynamical_six_cases (f : PlaneMeromorphicMap)
    {U : Set ℂ} (hU : f.IsWanderingDomain U) :
    (f.WanderingInfinitesimallyContracting hU ∧ f.WanderingGloballyContracting hU) ∨
    (f.WanderingEssentiallyThick hU ∧ f.WanderingInfinitesimallySemiContracting hU ∧
      f.WanderingGloballySemiContracting hU) ∨
    (f.WanderingEssentiallyThin hU ∧ f.WanderingInfinitesimallySemiContracting hU ∧
      (f.wanderingModel hU).Bimodal ∧
      ∀ z : U, Tendsto (fun n => f.wanderingDelta hU n z) atTop (𝓝 0)) ∨
    (f.WanderingEssentiallyThick hU ∧ f.WanderingInfinitesimallyEventuallyIsometric hU ∧
      f.WanderingGloballyEventuallyIsometric hU) ∨
    (f.WanderingEssentiallyThick hU ∧ f.WanderingInfinitesimallyEventuallyIsometric hU ∧
      f.WanderingLocallyEventuallyIsometric hU ∧ ¬ f.WanderingGloballyEventuallyIsometric hU) ∨
    (f.WanderingEssentiallyThin hU ∧ f.WanderingInfinitesimallyEventuallyIsometric hU ∧
      (f.wanderingModel hU).Trimodal ∧
      (∃ N : ℕ, ∀ n ≥ N, MCWDClassification.IsDoublyConnected ((f.wanderingModel hU).U n)) ∧
      ∀ z : U, Tendsto (fun n => f.wanderingDelta hU n z) atTop (𝓝 0)) := by
  let F := f.wanderingModel hU
  have hradius (hz : ∀ z : F.U 0,
      Tendsto (fun n => F.orbitInjectivityRadius n z) atTop (𝓝 0)) :
      ∀ z : U, Tendsto (fun n => f.wanderingDelta hU n z) atTop (𝓝 0) := by
    intro z
    exact hz (f.wanderingPointEquiv hU (f.wanderingBasePoint hU) z)
  rcases F.infinitesimal_cases with hc | hs | hi
  · exact Or.inl ⟨(f.wanderingInfinitesimallyContracting_iff hU).mpr hc,
      (f.wanderingGloballyContracting_iff hU).mpr
        (F.globallyContracting_of_infinitesimallyContracting hc)⟩
  · have hsU := (f.wanderingInfinitesimallySemiContracting_iff hU).mpr hs
    by_cases ht : F.EssentiallyThin
    · obtain ⟨hb, hr⟩ := F.bimodal_and_radius_zero_of_thin_semicontracting ht hs
      exact Or.inr (Or.inr (Or.inl
        ⟨(f.wanderingEssentiallyThin_iff hU).mpr ht, hsU, hb, hradius hr⟩))
    · exact Or.inr (Or.inl ⟨(f.wanderingEssentiallyThick_iff hU).mpr ht, hsU,
        (f.wanderingGloballySemiContracting_iff hU).mpr
          (F.globallySemiContracting_of_thick hs ht)⟩)
  · have hiU := (f.wanderingInfinitesimallyEventuallyIsometric_iff hU).mpr hi
    by_cases ht : F.EssentiallyThin
    · obtain ⟨hm, hr⟩ := F.trimodal_and_radius_zero_of_thin_eventuallyIsometric ht hi
      obtain ⟨N, hN⟩ := MCWDClassification.corollary_4_4 F hi ht
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        ⟨(f.wanderingEssentiallyThin_iff hU).mpr ht, hiU, hm,
          ⟨N, fun n hn => (hN n hn).1⟩, hradius hr⟩))))
    · have htU := (f.wanderingEssentiallyThick_iff hU).mpr ht
      by_cases hg : f.WanderingGloballyEventuallyIsometric hU
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨htU, hiU, hg⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨htU, hiU, f.wanderingLocallyEventuallyIsometric_of_thick hU hiU htU, hg⟩))))

end WanderingDynamics.PlaneMeromorphicMap
