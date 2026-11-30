module
public import MCWDClassification.AnalyticArcRealCharts
public import Mathlib.Topology.OpenPartialHomeomorph.IsImage
public import Mathlib.Analysis.Complex.ReImTopology

@[expose] public section
noncomputable section
open Set Function
namespace MCWDClassification

/-- An exact local half-plane DOMAIN certificate supplies its actual frontier
line via Mathlib's local image-of-frontier theorem. No regularity or Jordan
property of the frontier is assumed. -/
theorem frontier_axis_of_local_lower_halfplane
    {X : Type*} [TopologicalSpace X] (e : OpenPartialHomeomorph X ℂ)
    (S : Set X) (hS : ∀ w ∈ e.source, w ∈ S ↔ (e w).im < 0) :
    ∀ w ∈ e.source, w ∈ frontier S ↔ (e w).im = 0 := by
  have hImage : e.IsImage S {z : ℂ | z.im < 0} := fun _ hw => (hS _ hw).symm
  have hfront := hImage.frontier
  rw [Complex.frontier_setOfPred_im_lt] at hfront
  intro w hw
  exact (hfront.apply_mem_iff hw).symm

/-- Rotate the constructed frontier line to the established re-axis interface,
retaining the marked zero. This composes directly with the root's component
frontier chart transfer. -/
theorem exists_frontier_axis_of_local_lower_halfplane
    {X : Type*} [TopologicalSpace X] (e : OpenPartialHomeomorph X ℂ)
    (S : Set X) (p : X) (hp : p ∈ e.source) (hzero : e p = 0)
    (hS : ∀ w ∈ e.source, w ∈ S ↔ (e w).im < 0) :
    ∃ c : OpenPartialHomeomorph X ℂ,
      p ∈ c.source ∧ c p = 0 ∧
      ∀ w ∈ c.source, w ∈ frontier S ↔ (c w).re = 0 := by
  let R := Homeomorph.mulLeft₀ Complex.I Complex.I_ne_zero
  let c := e.trans R.toOpenPartialHomeomorph
  refine ⟨c,⟨hp,mem_univ _⟩,?_,?_⟩
  · change Complex.I * e p = 0
    rw [hzero,mul_zero]
  · intro w hw
    change w ∈ frontier S ↔ (Complex.I * e w).re = 0
    simpa [Complex.mul_re] using frontier_axis_of_local_lower_halfplane e S hS w hw.1

/-- The same certificate already gives an actual real chart on the precise
frontier subtype, without a Jordan or manifold conclusion as an input. -/
theorem real_chart_on_frontier_of_local_lower_halfplane
    {X : Type*} [TopologicalSpace X] (e : OpenPartialHomeomorph X ℂ)
    (S : Set X) (p : frontier S) (hp : p.val ∈ e.source) (hzero : e p.val = 0)
    (hS : ∀ w ∈ e.source, w ∈ S ↔ (e w).im < 0) :
    ∃ c : OpenPartialHomeomorph (frontier S) ℝ, p ∈ c.source := by
  obtain ⟨c,hpc,_,haxis⟩ := exists_frontier_axis_of_local_lower_halfplane e S p hp hzero hS
  exact real_chart_on_subtype_of_axis_coordinate c (frontier S) p hpc haxis

end MCWDClassification
