module
public import FunctionTheory.Conformal.RegularAnalyticArc
public import FunctionTheory.Conformal.CompactConformalInverse
public import FunctionTheory.Conformal.AnalyticCircleArc
public import Mathlib.Topology.OpenPartialHomeomorph.Composition

@[expose] public section
open Set Function
namespace MCWDClassification

/-- Local conformal coordinates preserve the existing regular-analytic-arc
predicate. No choice of an occupied side, or global properness, is assumed. -/
theorem hasRegularAnalyticArcAt_preimage_conformal_chart
    {e : OpenPartialHomeomorph ℂ ℂ} {S : Set ℂ} {z : ℂ}
    (hz : z ∈ e.source) (he : AnalyticOnNhd ℂ e e.source)
    (hei : AnalyticOnNhd ℂ e.symm e.target)
    (hS : FunctionTheory.HasRegularAnalyticArcAt S (e z)) :
    FunctionTheory.HasRegularAnalyticArcAt (e ⁻¹' S) z := by
  obtain ⟨a, hza, ha, hai, hzero, haxis⟩ := hS
  refine ⟨e.trans a, ⟨hz, hza⟩, ?_, ?_, hzero, ?_⟩
  · intro w hw
    exact (ha (e w) hw.2).comp (he w hw.1)
  · intro w hw
    exact (hei (a.symm w) hw.2).comp (hai w hw.1)
  · intro w hw
    exact haxis (e w) hw.2

/-- At a noncritical point, the full inverse image of a regular analytic
arc is a regular analytic arc. The conformal chart is constructed from
an actual singleton by the existing compact inverse theorem. -/
theorem hasRegularAnalyticArcAt_preimage_noncritical
    {f : ℂ → ℂ} {S : Set ℂ} {z : ℂ}
    (hf : AnalyticAt ℂ f z) (hd : deriv f z ≠ 0)
    (hS : FunctionTheory.HasRegularAnalyticArcAt S (f z)) :
    FunctionTheory.HasRegularAnalyticArcAt (f ⁻¹' S) z := by
  have hfK : AnalyticOnNhd ℂ f {z} := by
    intro w hw
    simpa only [mem_singleton_iff.mp hw] using hf
  have hi : InjOn f {z} := by
    intro x hx y hy _
    exact (mem_singleton_iff.mp hx).trans (mem_singleton_iff.mp hy).symm
  have hdK : ∀ w ∈ ({z} : Set ℂ), deriv f w ≠ 0 := by
    intro w hw
    simpa only [mem_singleton_iff.mp hw] using hd
  obtain ⟨e, hK, heq, he, hei⟩ :=
    FunctionTheory.exists_conformal_neighbourhood_of_compact_injective
      isCompact_singleton hfK hi hdK
  have hSe : FunctionTheory.HasRegularAnalyticArcAt S (e z) := by
    simpa only [heq] using hS
  simpa only [heq] using
    hasRegularAnalyticArcAt_preimage_conformal_chart (hK (mem_singleton z)) he hei hSe

/-- Restricting to an open neighbourhood changes no local analytic arc. -/
theorem hasRegularAnalyticArcAt_inter_open
    {S U : Set ℂ} {z : ℂ} (hS : FunctionTheory.HasRegularAnalyticArcAt S z)
    (hU : IsOpen U) (hz : z ∈ U) :
    FunctionTheory.HasRegularAnalyticArcAt (U ∩ S) z := by
  obtain ⟨e, hze, he, hei, hzero, haxis⟩ := hS
  let a := (OpenPartialHomeomorph.ofSet U hU).trans e
  refine ⟨a, ⟨hz, hze⟩, ?_, ?_, hzero, ?_⟩
  · intro w hw
    exact he w hw.2
  · intro w hw
    exact hei w hw.1
  · intro w hw
    exact and_iff_right hw.1 |>.trans (haxis w hw.2)

/-- The actual restricted inverse image in an open holomorphic source has
an analytic arc at every noncritical preimage of a target analytic arc. -/
theorem hasRegularAnalyticArcAt_restricted_preimage_noncritical
    {f : ℂ → ℂ} {S U : Set ℂ} {z : ℂ} (hU : IsOpen U)
    (hf : AnalyticOnNhd ℂ f U) (hz : z ∈ U) (hd : deriv f z ≠ 0)
    (hS : FunctionTheory.HasRegularAnalyticArcAt S (f z)) :
    FunctionTheory.HasRegularAnalyticArcAt (U ∩ f ⁻¹' S) z :=
  hasRegularAnalyticArcAt_inter_open
    (hasRegularAnalyticArcAt_preimage_noncritical (hf z hz) hd hS) hU hz

/-- In particular, noncritical inverse images of round-circle pieces are
analytic arcs, using the existing affine-Cayley circle coordinate. -/
theorem hasRegularAnalyticArcAt_restricted_circle_preimage
    {f : ℂ → ℂ} {U : Set ℂ} {z c : ℂ} {r : ℝ}
    (hU : IsOpen U) (hf : AnalyticOnNhd ℂ f U) (hz : z ∈ U)
    (hd : deriv f z ≠ 0) (hr : 0 < r) (hcircle : f z ∈ Metric.sphere c r) :
    FunctionTheory.HasRegularAnalyticArcAt (U ∩ f ⁻¹' Metric.sphere c r) z :=
  hasRegularAnalyticArcAt_restricted_preimage_noncritical hU hf hz hd
    (FunctionTheory.hasRegularAnalyticArcAt_sphere hr hcircle)

end MCWDClassification
