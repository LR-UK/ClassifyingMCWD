module
public import MCWDClassification.Section5DiscFatouAdapters
public import Mathlib.Topology.ExtendFrom
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Tactic

@[expose] public section
open Set Filter Topology Function
open scoped unitInterval
noncomputable section
namespace MCWDClassification

/-- A continuous half-open unit-interval path with a finite endpoint limit
extends to an actual continuous closed-interval path. -/
theorem exists_closed_interval_extension_of_radial_limit
    {X : Type*} [TopologicalSpace X] [T3Space X]
    (g : Ico (0 : ℝ) 1 → X) (hg : Continuous g) (w : X)
    (hw : Tendsto g radialApproach (𝓝 w)) :
    ∃ G : C(I, X), G 1 = w ∧
      ∀ r : Ico (0 : ℝ) 1, G ⟨r, r.property.1, r.property.2.le⟩ = g r := by
  classical
  let f : ℝ → X := fun r => if h : r ∈ Ico (0 : ℝ) 1 then g ⟨r, h⟩ else w
  have hfg (r : Ico (0 : ℝ) 1) : f r = g r := by simp only [f, dite_eq_left r.property]
  have hf : ContinuousOn f (Ico (0 : ℝ) 1) := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    exact hg.congr (fun r => (hfg r).symm)
  have hlim : Tendsto f (𝓝[Ico (0 : ℝ) 1] 1) (𝓝 w) := by
    have hm : Tendsto f (Filter.map Subtype.val radialApproach) (𝓝 w) := by
      rw [tendsto_map'_iff]
      exact hw.congr' (Eventually.of_forall fun r => (hfg r).symm)
    simpa only [radialApproach, Filter.map_comap, Subtype.range_coe, nhdsWithin] using hm
  have hcl : Icc (0 : ℝ) 1 ⊆ closure (Ico (0 : ℝ) 1) := by
    rw [closure_Ico (by norm_num : (0 : ℝ) ≠ 1)]
  have hlimits : ∀ x ∈ Icc (0 : ℝ) 1, ∃ y, Tendsto f (𝓝[Ico (0 : ℝ) 1] x) (𝓝 y) := by
    intro x hx
    by_cases hx1 : x < 1
    · exact ⟨f x, hf x ⟨hx.1, hx1⟩⟩
    · have he : x = 1 := le_antisymm hx.2 (le_of_not_gt hx1)
      subst x
      exact ⟨w, hlim⟩
  have hc := continuousOn_extendFrom hcl hlimits
  refine ⟨⟨fun t => extendFrom (Ico (0 : ℝ) 1) f t,
    continuousOn_iff_continuous_domRestrict.mp hc⟩, ?_, ?_⟩
  · exact extendFrom_eq (hcl (by simp)) hlim
  · intro r
    change extendFrom (Ico (0 : ℝ) 1) f r = g r
    rw [extendFrom_extends hf r r.property]
    exact hfg r

end MCWDClassification
