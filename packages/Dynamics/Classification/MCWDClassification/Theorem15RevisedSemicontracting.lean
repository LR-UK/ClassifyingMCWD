module
public import MCWDClassification.ConditionalTheorem15ConnectivityConsequences
@[expose] public section
noncomputable section
open Set Function Filter
open scoped Topology
namespace WanderingDynamics.PlaneMeromorphicMap

/-- The author removed the exclusion of eventual connectivity TWO from the
semi-contracting cases on 7 November2026. Finite connectivity >=3 is still
excluded by the proved equal-connectivity RH route, relative ONLY to Bolsch.
No annular properness input is used. -/
theorem conditional15_not_eventual_connectivity_ge_three
    (f : PlaneMeromorphicMap) (hBolsch : MCWDClassification.NonproperBolschConnectivity)
    (htrans : ¬ FunctionTheory.IsRationalMeromorphic f.representative)
    {U : Set ℂ} (hU : f.IsWanderingDomain U)
    (hnot : ¬ f.WanderingInfinitesimallyEventuallyIsometric hU)
    (k : ℕ) (hk : 3 ≤ k) : ¬ f.HasEventualConnectivity hU k := by
  intro hc
  exact hnot (f.wanderingInfinitesimallyEventuallyIsometric_of_eventualConnectivity_ge_three
    hBolsch htrans hU k hk hc)

/-- Revised semi-contracting connectivity alternatives. TWO is retained;
this proof does not use the disputed annular properness application. -/
theorem conditional15_connectivity_one_two_infinite_or_none
    (f : PlaneMeromorphicMap) (hBolsch : MCWDClassification.NonproperBolschConnectivity)
    (htrans : ¬ FunctionTheory.IsRationalMeromorphic f.representative)
    {U : Set ℂ} (hU : f.IsWanderingDomain U)
    (hnot : ¬ f.WanderingInfinitesimallyEventuallyIsometric hU) :
    f.HasEventualConnectivity hU 1 ∨ f.HasEventualConnectivity hU 2 ∨
      f.HasEventualConnectivity hU ⊤ ∨ ¬ ∃ c : ℕ∞,f.HasEventualConnectivity hU c := by
  by_cases hex : ∃ c : ℕ∞,f.HasEventualConnectivity hU c
  · obtain ⟨c,hc⟩ := hex
    by_cases ht : c = ⊤
    · exact Or.inr (Or.inr (Or.inl (ht ▸ hc)))
    obtain ⟨k,rfl⟩ := ENat.ne_top_iff_exists.mp ht
    have hpos : 1 ≤ k := by
      obtain ⟨N,hN⟩ := hc
      have h := f.one_le_wanderingConnectivity hU N
      rw [hN N le_rfl] at h
      exact_mod_cast h
    by_cases h1 : k = 1
    · subst k;exact Or.inl hc
    by_cases h2 : k = 2
    · subst k;exact Or.inr (Or.inl hc)
    exact False.elim (f.conditional15_not_eventual_connectivity_ge_three
      hBolsch htrans hU hnot k (by omega) hc)
  · exact Or.inr (Or.inr (Or.inr hex))

/-- Vanishing radii exclude eventual simple connectivity; Bolsch's numerical
trichotomy and the >=3 RH branch leave TWO or infinity in the thin
semi-contracting case. Neither alternative is excluded by annular properness. -/
theorem conditional15_eventual_two_or_infinite_of_thin_semicontracting
    (f : PlaneMeromorphicMap) (hBolsch : MCWDClassification.NonproperBolschConnectivity)
    (htrans : ¬ FunctionTheory.IsRationalMeromorphic f.representative)
    {U : Set ℂ} (hU : f.IsWanderingDomain U)
    (hs : f.WanderingInfinitesimallySemiContracting hU)
    (ht : f.WanderingEssentiallyThin hU) :
    f.HasEventualConnectivity hU 2 ∨ f.HasEventualConnectivity hU ⊤ := by
  let F := f.wanderingModel hU
  have hsF := (f.wanderingInfinitesimallySemiContracting_iff hU).mp hs
  have hnot : ¬ f.WanderingInfinitesimallyEventuallyIsometric hU := by
    intro hi
    exact F.conditional15_not_semicontracting_of_eventuallyIsometric
      ((f.wanderingInfinitesimallyEventuallyIsometric_iff hU).mp hi) hsF
  rcases f.connectivity_trichotomy_of_nonproperBolsch hBolsch htrans hU with htop | hhigh | hsmall
  · exact Or.inr ⟨0,fun n _ => htop n⟩
  · obtain ⟨k,hk,hc⟩ := hhigh
    exact False.elim (f.conditional15_not_eventual_connectivity_ge_three hBolsch htrans hU hnot k hk hc)
  · let z : F.U 0 := f.wanderingPointEquiv hU (f.wanderingBasePoint hU) (f.wanderingBasePoint hU)
    have hr := (F.bimodal_and_radius_zero_of_thin_semicontracting
      ((f.wanderingEssentiallyThin_iff hU).mp ht) hsF).2 z
    have hnotSC := F.eventually_not_simplyConnected_of_radius_tendsto_zero z hr
    obtain ⟨N,hN⟩ := hsmall
    obtain ⟨M,hM⟩ := eventually_atTop.mp hnotSC
    left
    refine ⟨max N M,fun n hn => ?_⟩
    exact (hN n (by omega)).resolve_left (fun hc => hM n (by omega)
      (f.wanderingComponent_simplyConnected_of_connectivity_eq_one hU n hc))
end WanderingDynamics.PlaneMeromorphicMap
namespace MCWDClassification
/-- The revised Theorem 1.5. The contracting and thick semi-contracting
cases share the connectivity alternatives 1, 2, infinity, or none.
The thin semi-contracting case has eventual connectivity 2 or infinity. -/
theorem theorem_1_5_with_semicontracting_connectivity_two
    (hBolsch : NonproperBolschConnectivity)
    (hDeck : AnnularPlaneDeckCyclicity)
    (f : WanderingDynamics.PlaneMeromorphicMap)
    (htrans : ¬ FunctionTheory.IsRationalMeromorphic f.representative)
    {U : Set ℂ} (hU : f.IsWanderingDomain U) :
    (f.WanderingGloballyContracting hU ∧
      (f.HasEventualConnectivity hU 1 ∨ f.HasEventualConnectivity hU 2 ∨
        f.HasEventualConnectivity hU ⊤ ∨
        ¬ ∃ c : ℕ∞, f.HasEventualConnectivity hU c)) ∨
    (f.WanderingEssentiallyThick hU ∧ f.WanderingGloballySemiContracting hU ∧
      (f.HasEventualConnectivity hU 1 ∨ f.HasEventualConnectivity hU 2 ∨
        f.HasEventualConnectivity hU ⊤ ∨
        ¬ ∃ c : ℕ∞, f.HasEventualConnectivity hU c)) ∨
    (f.WanderingEssentiallyThin hU ∧ f.WanderingInfinitesimallySemiContracting hU ∧
      (f.wanderingModel hU).Bimodal ∧
      (f.HasEventualConnectivity hU 2 ∨ f.HasEventualConnectivity hU ⊤) ∧
      ∀ z : U, Tendsto (fun n => f.wanderingDelta hU n z) atTop (𝓝 0)) ∨
    (f.WanderingEssentiallyThick hU ∧ f.WanderingGloballyEventuallyIsometric hU ∧
      ∃ c : ℕ∞, f.HasEventualConnectivity hU c) ∨
    (f.WanderingEssentiallyThick hU ∧ f.WanderingLocallyEventuallyIsometric hU ∧
      ¬ f.WanderingGloballyEventuallyIsometric hU ∧ f.HasEventualConnectivity hU ⊤) ∨
    (f.WanderingEssentiallyThin hU ∧ f.WanderingInfinitesimallyEventuallyIsometric hU ∧
      (f.wanderingModel hU).Trimodal ∧ f.HasEventualConnectivity hU 2 ∧
      ∀ z : U, Tendsto (fun n => f.wanderingDelta hU n z) atTop (𝓝 0)) := by
  let F := f.wanderingModel hU
  rcases f.wandering_dynamical_six_cases hU with hc | hs | hb | hg | hl | ht
  · obtain ⟨hi,hc⟩ := hc
    have hnot : ¬ f.WanderingInfinitesimallyEventuallyIsometric hU := by
      intro hiso
      exact F.conditional15_not_contracting_of_eventuallyIsometric
        ((f.wanderingInfinitesimallyEventuallyIsometric_iff hU).mp hiso)
        ((f.wanderingInfinitesimallyContracting_iff hU).mp hi)
    exact Or.inl ⟨hc,f.conditional15_connectivity_one_two_infinite_or_none hBolsch htrans hU hnot⟩
  · obtain ⟨hth,hi,hs⟩ := hs
    have hnot : ¬ f.WanderingInfinitesimallyEventuallyIsometric hU := by
      intro hiso
      exact F.conditional15_not_semicontracting_of_eventuallyIsometric
        ((f.wanderingInfinitesimallyEventuallyIsometric_iff hU).mp hiso)
        ((f.wanderingInfinitesimallySemiContracting_iff hU).mp hi)
    exact Or.inr (Or.inl ⟨hth,hs,
      f.conditional15_connectivity_one_two_infinite_or_none hBolsch htrans hU hnot⟩)
  · obtain ⟨hthin,hi,hb,hr⟩ := hb
    exact Or.inr (Or.inr (Or.inl ⟨hthin,hi,hb,
      f.conditional15_eventual_two_or_infinite_of_thin_semicontracting hBolsch htrans hU hi hthin,hr⟩))
  · obtain ⟨hth,hi,hg⟩ := hg
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hth,hg,
      f.conditional15_eventual_connectivity_of_infinitesimallyEventuallyIsometric hBolsch htrans hU hi⟩)))
  · obtain ⟨hth,hi,hl,hng⟩ := hl
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hth,hl,hng,
      f.conditional15_eventual_infinite_of_local_not_global hBolsch hDeck htrans hU hi hth hng⟩))))
  · obtain ⟨hthin,hi,ht,⟨N,hN⟩,hr⟩ := ht
    have hc2 : f.HasEventualConnectivity hU 2 :=
      ⟨N,fun n hn => sphereConnectivity_eq_two_of_isDoublyConnected
        (f.forwardComponent (f.wanderingBasePoint hU : ℂ) n) (hN n hn)⟩
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hthin,hi,ht,hc2,hr⟩))))

end MCWDClassification
