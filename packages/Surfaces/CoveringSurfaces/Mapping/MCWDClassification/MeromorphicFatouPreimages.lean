module
public import MCWDClassification.MeromorphicWanderingComponents
public import MCWDClassification.NormalityPrecomposition

@[expose] public section
open Set Function Filter
open scoped Topology
namespace WanderingDynamics.PlaneMeromorphicMap

/-- The genuine finite preimage excludes poles of the normal representative. -/
def regularPreimage (f : PlaneMeromorphicMap) (V : Set ℂ) : Set ℂ :=
  f.regularSet ∩ f.representative ⁻¹' V

theorem isOpen_regularPreimage (f : PlaneMeromorphicMap) {V : Set ℂ} (hV : IsOpen V) :
    IsOpen (f.regularPreimage V) :=
  f.analyticOnNhd_regularSet.continuousOn.isOpen_inter_preimage f.isOpen_regularSet hV

/-- Backward Fatou invariance at every regular point, including critical
points. Normality pulls back and the valid-orbit condition is checked at
all iterates; a pole's internal representative value is never used. -/
theorem mem_fatouSet_of_image (f : PlaneMeromorphicMap) {z : ℂ}
    (hreg : z ∈ f.regularSet) (hz : f.representative z ∈ f.fatouSet) :
    z ∈ f.fatouSet := by
  obtain ⟨V, hV, hzV, hvalid, hnormal⟩ := hz
  let W := f.regularPreimage V
  have hW : IsOpen W := f.isOpen_regularPreimage hV
  have hvalidW : W ⊆ f.validOrbitSet := by
    intro w hw n
    cases n with
    | zero => exact hw.1
    | succ n =>
        rw [Function.iterate_succ_apply]
        exact hvalid hw.2 n
  have hp : ContinuousOn f.representative W :=
    f.analyticOnNhd_regularSet.continuousOn.mono inter_subset_left
  have htail := MCWDClassification.normalSequenceOn_precomp f.representative hp
    (show MapsTo f.representative W V from fun _ hw => hw.2)
    (ComplexDynamics.sphericalIterate f.representative) hnormal
  have htail' : ComplexDynamics.IsNormalSequenceOn
      (fun n x => ComplexDynamics.sphericalIterate f.representative (n + 1) x) W := by
    simpa only [ComplexDynamics.sphericalIterate, Function.iterate_succ_apply] using htail
  exact ⟨W, hW, ⟨hreg, hzV⟩, hvalidW,
    MCWDClassification.normalSequenceOn_of_succ _ W htail'⟩

theorem regularPreimage_fatouComponent_subset_fatouSet
    (f : PlaneMeromorphicMap) (z : ℂ) :
    f.regularPreimage (f.fatouComponent z) ⊆ f.fatouSet := by
  intro w hw
  exact f.mem_fatouSet_of_image hw.1 (f.fatouComponent_subset_fatouSet z hw.2)

/-- The actual component restrictions meet Bolsch's component-of-preimage
hypothesis. The preimage is taken on regular points, not on arbitrary
finite values assigned to the normal representative at its poles. -/
theorem fatouComponent_eq_regularPreimageComponent (f : PlaneMeromorphicMap)
    (hn : ¬ ∃ c, ∀ w, f.representative w = c) {z : ℂ} (hz : z ∈ f.fatouSet) :
    f.fatouComponent z =
      connectedComponentIn (f.regularPreimage (f.fatouComponent (f.representative z))) z := by
  apply subset_antisymm
  · apply (f.isConnected_fatouComponent hz).isPreconnected.subset_connectedComponentIn
    · exact mem_connectedComponentIn hz
    · intro w hw
      refine ⟨f.fatouSet_subset_validOrbitSet (f.fatouComponent_subset_fatouSet z hw) 0, ?_⟩
      change f.representative w ∈ f.fatouComponent (f.representative z)
      have h := f.iterate_image_fatouComponent_subset hn hz 1 ⟨w, hw, rfl⟩
      simpa only [Function.iterate_one] using h
  · exact connectedComponentIn_mono z (f.regularPreimage_fatouComponent_subset_fatouSet _)

theorem forwardComponent_eq_regularPreimageComponent (f : PlaneMeromorphicMap)
    (hn : ¬ ∃ c, ∀ w, f.representative w = c) {z : ℂ} (hz : z ∈ f.fatouSet) (n : ℕ) :
    (f.forwardComponent z n : Set ℂ) =
      connectedComponentIn (f.regularPreimage (f.forwardComponent z (n + 1)))
        ((f.representative^[n]) z) := by
  change f.fatouComponent ((f.representative^[n]) z) =
    connectedComponentIn (f.regularPreimage (f.fatouComponent ((f.representative^[n + 1]) z)))
      ((f.representative^[n]) z)
  rw [Function.iterate_succ_apply']
  exact f.fatouComponent_eq_regularPreimageComponent hn (f.iterate_mem_fatouSet hn hz n)

end WanderingDynamics.PlaneMeromorphicMap
