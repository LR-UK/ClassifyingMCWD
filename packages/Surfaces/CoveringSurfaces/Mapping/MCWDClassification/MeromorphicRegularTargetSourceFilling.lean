module
public import MCWDClassification.RegularTargetOpenMapSourceFilling
public import MCWDClassification.MeromorphicOpenMapping
public import MCWDClassification.MeromorphicFatouPreimages
@[expose] public section
noncomputable section
open Set Function Topology
namespace WanderingDynamics.PlaneMeromorphicMap
/-- Actual nonproper Fatou-map compact source filling over a regular target.
Continuity and openness are derived on the genuine regular Fatou source,
never from the meromorphic representative's junk values at poles. -/
theorem forwardComponent_compact_source_filling_of_regular_target
    (f : PlaneMeromorphicMap) (hn : ¬ ∃ c,∀ w,f.representative w = c)
    {z : ℂ} (hz : z ∈ f.fatouSet) (n : ℕ) {Ω A : Set ℂ}
    (hreg : ∀ x ∈ MCWDClassification.sphereComplement Ω,
      ∃ y ∈ MCWDClassification.sphereComplement (f.forwardComponent z (n+1) : Set ℂ),
        y ∈ connectedComponentIn (MCWDClassification.sphereComplement Ω) x)
    (hAo : IsOpen A) (hAk : IsCompact (closure A))
    (hAU : closure A ⊆ (f.forwardComponent z n : Set ℂ))
    (hAF : MapsTo f.representative (frontier A) Ω) :
    MapsTo f.representative (closure A) Ω := by
  let U := f.forwardComponent z n
  let V := f.forwardComponent z (n+1)
  let g := f.forwardComponentMap hn hz n
  have hm : MapsTo f.representative U V := fun p hp => (g ⟨p,hp⟩).property
  have hUreg : (U : Set ℂ) ⊆ f.regularSet := by
    intro p hp
    exact f.fatouSet_subset_validOrbitSet
      (f.fatouComponent_subset_fatouSet ((f.representative^[n]) z) hp) 0
  have hf : ContinuousOn f.representative U := f.analyticOnNhd_regularSet.continuousOn.mono hUreg
  have ho : IsOpenMap (fun p : U => f.representative p) :=
    f.isOpenMap_restrict_regular hn U.isOpen hUreg
  exact MCWDClassification.regular_target_open_map_compact_source_filling U V hm hf ho
    hreg hAo hAk hAU hAF

/-- Every compact connected open region whose ORIGINAL boundary is in one
marked target-preimage component fills back into that SAME component, if
its closure is in the regular Fatou source. This is the source-regularity
filling property, derived without properness or a connectivity conclusion. -/
theorem forwardComponent_marked_preimage_compact_source_filling
    (f : PlaneMeromorphicMap) (hn : ¬ ∃ c,∀ w,f.representative w = c)
    {z : ℂ} (hz : z ∈ f.fatouSet) (n : ℕ) {Ω A : Set ℂ} (a : ℂ)
    (hreg : ∀ x ∈ MCWDClassification.sphereComplement Ω,
      ∃ y ∈ MCWDClassification.sphereComplement (f.forwardComponent z (n+1) : Set ℂ),
        y ∈ connectedComponentIn (MCWDClassification.sphereComplement Ω) x)
    (hAo : IsOpen A) (hAc : IsConnected A) (hAk : IsCompact (closure A))
    (hAU : closure A ⊆ (f.forwardComponent z n : Set ℂ))
    (hAF : frontier A ⊆ connectedComponentIn
      ((f.forwardComponent z n : Set ℂ) ∩ f.representative ⁻¹' Ω) a) :
    closure A ⊆ connectedComponentIn
      ((f.forwardComponent z n : Set ℂ) ∩ f.representative ⁻¹' Ω) a := by
  let W := (f.forwardComponent z n : Set ℂ) ∩ f.representative ⁻¹' Ω
  have hAmap : MapsTo f.representative (frontier A) Ω :=
    fun p hp => (connectedComponentIn_subset W a (hAF hp)).2
  have hfilled := f.forwardComponent_compact_source_filling_of_regular_target hn hz n
    hreg hAo hAk hAU hAmap
  have hclosureW : closure A ⊆ W := fun p hp => ⟨hAU hp,hfilled hp⟩
  have hAne : A ≠ univ := by
    intro h
    have hcompact : IsCompact (univ : Set ℂ) := by simpa only [h,closure_univ] using hAk
    exact noncompact_univ ℂ hcompact
  obtain ⟨p,hp⟩ := nonempty_frontier_iff.mpr ⟨hAc.nonempty,hAne⟩
  have heq := connectedComponentIn_eq (hAF hp)
  rw [heq]
  exact hAc.isPreconnected.closure.subset_connectedComponentIn (frontier_subset_closure hp) hclosureW
end WanderingDynamics.PlaneMeromorphicMap
