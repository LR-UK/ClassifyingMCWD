module
public import MCWDClassification.TopologicalAxisCoordinateGerms
public import FunctionTheory.Conformal.CompactConformalInverse

@[expose] public section
noncomputable section
open Set Function
namespace MCWDClassification

/-- An actual noncritical holomorphic inverse transports an ambient
TOPOLOGICAL axis chart. This applies at target polygon corners too. -/
theorem exists_axis_coordinate_restricted_preimage_noncritical
    {f : ℂ → ℂ} {U S : Set ℂ} {z : ℂ} (hU : IsOpen U)
    (hf : AnalyticOnNhd ℂ f U) (hz : z ∈ U) (hd : deriv f z ≠ 0)
    (e : OpenPartialHomeomorph ℂ ℂ) (hfe : f z ∈ e.source) (hzero : e (f z) = 0)
    (haxis : ∀ w ∈ e.source, w ∈ S ↔ (e w).re = 0) :
    ∃ c : OpenPartialHomeomorph ℂ ℂ, z ∈ c.source ∧ c z = 0 ∧
      ∀ w ∈ c.source, w ∈ U ∩ f ⁻¹' S ↔ (c w).re = 0 := by
  have hfK : AnalyticOnNhd ℂ f {z} := by
    intro w hw
    simpa only [mem_singleton_iff.mp hw] using hf z hz
  have hi : InjOn f {z} := by
    intro x hx y hy _
    exact (mem_singleton_iff.mp hx).trans (mem_singleton_iff.mp hy).symm
  have hdK : ∀ w ∈ ({z} : Set ℂ), deriv f w ≠ 0 := by
    intro w hw
    simpa only [mem_singleton_iff.mp hw] using hd
  obtain ⟨q,hK,heq,_,_⟩ :=
    FunctionTheory.exists_conformal_neighbourhood_of_compact_injective
      isCompact_singleton hfK hi hdK
  let c := (OpenPartialHomeomorph.ofSet U hU).trans (q.trans e)
  have hqz : q z ∈ e.source := by simpa only [heq] using hfe
  refine ⟨c,⟨hz,hK (mem_singleton z),hqz⟩,?_,?_⟩
  · change e (q z) = 0
    simpa only [heq] using hzero
  · intro w hw
    change (w ∈ U ∧ f w ∈ S) ↔ (e (q w)).re = 0
    have ht : f w ∈ S ↔ (e (q w)).re = 0 := by
      simpa only [heq] using haxis (q w) hw.2.2
    exact (and_iff_right (show w ∈ U from hw.1)).trans ht

/-- Transport an arbitrary actual target-set coordinate through the
noncritical holomorphic inverse. This retains exact local membership,
so applies to one-sided domains as well as their boundary curves. -/
theorem exists_set_coordinate_restricted_preimage_noncritical
    {f : ℂ → ℂ} {U S T : Set ℂ} {z : ℂ} (hU : IsOpen U)
    (hf : AnalyticOnNhd ℂ f U) (hz : z ∈ U) (hd : deriv f z ≠ 0)
    (e : OpenPartialHomeomorph ℂ ℂ) (hfe : f z ∈ e.source) (hzero : e (f z) = 0)
    (himage : e.IsImage S T) :
    ∃ c : OpenPartialHomeomorph ℂ ℂ, z ∈ c.source ∧ c z = 0 ∧
      c.IsImage (U ∩ f ⁻¹' S) T := by
  have hfK : AnalyticOnNhd ℂ f {z} := by
    intro w hw
    simpa only [mem_singleton_iff.mp hw] using hf z hz
  have hi : InjOn f {z} := by
    intro x hx y hy _
    exact (mem_singleton_iff.mp hx).trans (mem_singleton_iff.mp hy).symm
  have hdK : ∀ w ∈ ({z} : Set ℂ), deriv f w ≠ 0 := by
    intro w hw
    simpa only [mem_singleton_iff.mp hw] using hd
  obtain ⟨q,hK,heq,_,_⟩ :=
    FunctionTheory.exists_conformal_neighbourhood_of_compact_injective
      isCompact_singleton hfK hi hdK
  let c := (OpenPartialHomeomorph.ofSet U hU).trans (q.trans e)
  have hqz : q z ∈ e.source := by simpa only [heq] using hfe
  refine ⟨c,⟨hz,hK (mem_singleton z),hqz⟩,?_,?_⟩
  · change e (q z) = 0
    simpa only [heq] using hzero
  · intro w hw
    have ht : e (q w) ∈ T ↔ q w ∈ S :=
      himage (show q w ∈ e.source from hw.2.2)
    change e (q w) ∈ T ↔ w ∈ U ∧ f w ∈ S
    simpa only [heq, show w ∈ U from hw.1, true_and] using ht

end MCWDClassification
