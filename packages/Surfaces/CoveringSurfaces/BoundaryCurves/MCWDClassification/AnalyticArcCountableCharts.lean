module
public import MCWDClassification.NoncriticalAnalyticArcPullback
public import Mathlib.Topology.Compactness.Lindelof
public import Mathlib.Analysis.Analytic.Linear

@[expose] public section
noncomputable section
open Set Filter Function
open scoped Topology
namespace MCWDClassification

/-- The existing analytic-arc predicate depends only on the germ of the
actual set at the point. Its local coordinate can be restricted to the
neighbourhood on which the two sets agree. -/
theorem hasRegularAnalyticArcAt_congr_nhds {S T : Set ℂ} {z : ℂ}
    (hS : FunctionTheory.HasRegularAnalyticArcAt S z)
    (hST : ∀ᶠ w in 𝓝 z, w ∈ S ↔ w ∈ T) :
    FunctionTheory.HasRegularAnalyticArcAt T z := by
  obtain ⟨U, hUsub, hUo, hzU⟩ := mem_nhds_iff.mp hST
  obtain ⟨e, hze, he, hei, hzero, haxis⟩ := hS
  let a := (OpenPartialHomeomorph.ofSet U hUo).trans e
  refine ⟨a, ⟨hzU, hze⟩, ?_, ?_, hzero, ?_⟩
  · intro w hw
    exact he w hw.2
  · intro w hw
    exact hei w hw.1
  · intro w hw
    exact (hUsub hw.1).symm.trans (haxis w hw.2)

/-- Mathlib's countable-subcover theorem produces an actual countable
analytic-coordinate atlas on any set which is locally a regular analytic
arc. No countable-atlas hypothesis is introduced for the later Sard step. -/
theorem exists_countable_regular_analytic_arc_charts {S : Set ℂ}
    (hS : ∀ z ∈ S, FunctionTheory.HasRegularAnalyticArcAt S z) :
    ∃ C : Set (OpenPartialHomeomorph ℂ ℂ), C.Countable ∧
      S ⊆ ⋃ e ∈ C, e.source ∧
      ∀ e ∈ C, AnalyticOnNhd ℂ e e.source ∧
        AnalyticOnNhd ℂ e.symm e.target ∧
        ∀ w ∈ e.source, w ∈ S ↔ (e w).re = 0 := by
  classical
  choose e hxe he hei hz haxis using (fun x : S => hS x x.property)
  have hcover : S ⊆ ⋃ x : S, (e x).source := by
    intro z hzS
    exact mem_iUnion.mpr ⟨⟨z, hzS⟩, hxe ⟨z, hzS⟩⟩
  obtain ⟨t, ht, htc⟩ := (HereditarilyLindelofSpace.isLindelof S).elim_countable_subcover
    (fun x : S => (e x).source) (fun x => (e x).open_source) hcover
  refine ⟨e '' t, ht.image e, ?_, ?_⟩
  · intro z hzS
    obtain ⟨x, hxt, hzx⟩ := mem_iUnion₂.mp (htc hzS)
    exact mem_iUnion₂.mpr ⟨e x, mem_image_of_mem e hxt, hzx⟩
  · rintro a ⟨x, _, rfl⟩
    exact ⟨he x, hei x, haxis x⟩

/-- A retained analytic coordinate gives an actual analytic real
parameterisation of its imaginary-axis slice, taking values in the SAME
arc. This is the chart input for the one-dimensional Sard theorem. -/
theorem analytic_arc_chart_axis_parameterisation
    {S : Set ℂ} (e : OpenPartialHomeomorph ℂ ℂ)
    (hei : AnalyticOnNhd ℂ e.symm e.target)
    (haxis : ∀ w ∈ e.source, w ∈ S ↔ (e w).re = 0) :
    let T := {t : ℝ | (t : ℂ) * Complex.I ∈ e.target}
    let α := fun t : ℝ => e.symm ((t : ℂ) * Complex.I)
    AnalyticOnNhd ℝ α T ∧ MapsTo α T S ∧
      ∀ t ∈ T, e (α t) = (t : ℂ) * Complex.I := by
  refine ⟨?_, ?_, ?_⟩
  · intro t ht
    have hline : AnalyticAt ℝ (fun s : ℝ => (s : ℂ) * Complex.I) t := by
      exact (Complex.ofRealCLM.analyticAt t).mul analyticAt_const
    exact ((hei _ ht).restrictScalars (𝕜 := ℝ)).comp
      (f := fun s : ℝ => (s : ℂ) * Complex.I) hline
  · intro t ht
    apply (haxis _ (e.map_target ht)).mpr
    rw [e.right_inv ht]
    simp
  · intro t ht
    exact e.right_inv ht

end MCWDClassification
