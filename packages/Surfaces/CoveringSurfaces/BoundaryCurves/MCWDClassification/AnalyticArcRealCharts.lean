module
public import MCWDClassification.CoordinateFibreRealChart
public import MCWDClassification.LeafSubtypeRealCharts
public import MCWDClassification.AnalyticComponentFrontiers

@[expose] public section
noncomputable section
open Set Function
namespace MCWDClassification

/-- An actual ambient coordinate straightening a set to the imaginary axis
restricts to a real chart on that SAME set, without a Jordan assumption. -/
theorem real_chart_on_subtype_of_axis_coordinate
    {X : Type*} [TopologicalSpace X] (e : OpenPartialHomeomorph X ℂ)
    (S : Set X) (p : S) (hp : p.val ∈ e.source)
    (haxis : ∀ x ∈ e.source, x ∈ S ↔ (e x).re = 0) :
    ∃ c : OpenPartialHomeomorph S ℝ, p ∈ c.source := by
  let R := Homeomorph.mulLeft₀ Complex.I Complex.I_ne_zero
  let q := e.trans R.toOpenPartialHomeomorph
  have hpq : p.val ∈ q.source := ⟨hp, mem_univ _⟩
  have hslice : {x | (q x).im = 0} ∩ q.source = S ∩ q.source := by
    ext x
    constructor
    · rintro ⟨hx, hxs⟩
      refine ⟨(haxis x hxs.1).mpr ?_, hxs⟩
      change (Complex.I * e x).im = 0 at hx
      simpa [Complex.mul_im] using hx
    · rintro ⟨hx, hxs⟩
      refine ⟨?_, hxs⟩
      change (Complex.I * e x).im = 0
      simpa [Complex.mul_im] using (haxis x hxs.1).mp hx
  let W := {t : ℝ | (⟨t, 0⟩ : ℂ) ∈ q.target}
  let H : ↥(S ∩ q.source) ≃ₜ W :=
    (Homeomorph.setCongr hslice.symm).trans (coordinateFibreRealHomeomorph q 0)
  exact real_chart_on_subtype_of_slice_homeomorph q.open_source
    (isOpen_coordinate_real_target q 0) H p hpq

/-- The existing analytic-arc certificate gives an actual real chart on
its carrier subtype; it asserts neither compactness nor a finite subdivision. -/
theorem real_chart_on_subtype_of_regular_analytic_arc
    {S : Set ℂ} (p : S) (harc : FunctionTheory.HasRegularAnalyticArcAt S p.val) :
    ∃ c : OpenPartialHomeomorph S ℝ, p ∈ c.source := by
  obtain ⟨e, hp, _, _, _, haxis⟩ := harc
  exact real_chart_on_subtype_of_axis_coordinate e S p hp haxis

end MCWDClassification
