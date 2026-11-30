module
public import MCWDClassification.CanonicalOrientation.Topology.Homology.LocalCompactHomology
public import MCWDClassification.IntegralOrientationLocalRestriction

@[expose] public section
set_option autoImplicit false
noncomputable section
open Set Function CategoryTheory DifferentialGeometry.Topology

namespace MCWDClassification
universe u

/-- Local homology transported by a chart and translated to the model origin. -/
def normalizedIntegralChartIso
    {E X : Type u} [NormedAddCommGroup E] [TopologicalSpace X] [T1Space X]
    (n : ℕ) (e : OpenPartialHomeomorph X E) (x : X) (hx : x ∈ e.source) :
    integralLocalHomology n x ≅ integralLocalHomology n (0 : E) :=
  integralLocalHomologyOpenPartialHomeomorphIso n e x hx ≪≫
    integralRelativeHomologyHomeomorphIso n (Homeomorph.subRight (e x))
      ({e x}ᶜ : Set E) {0}ᶜ
      (fun _ hz => sub_ne_zero.mpr hz)
      (fun z hz heq => by
        apply hz
        change z + e x = e x at heq
        exact add_right_cancel (heq.trans (zero_add _).symm))

/-- A chart defines a local generator family on its entire source.
Values outside the source are zero and play no role. -/
def integralChartFamily
    {E X : Type u} [NormedAddCommGroup E] [TopologicalSpace X] [T1Space X]
    (n : ℕ) (e : OpenPartialHomeomorph X E)
    (c : integralLocalHomology n (0 : E)) :
    ∀ x : X, integralLocalHomology n x := by
  classical
  exact fun x => if hx : x ∈ e.source then
    (normalizedIntegralChartIso n e x hx).inv.hom c else 0

theorem integralChartFamily_is_generator
    {E X : Type u} [NormedAddCommGroup E] [TopologicalSpace X] [T1Space X]
    (n : ℕ) (e : OpenPartialHomeomorph X E)
    (c : integralLocalHomology n (0 : E))
    (hc : Bijective (fun k : ℤ => k • c))
    (x : X) (hx : x ∈ e.source) :
    Bijective (fun k : ℤ => k • integralChartFamily n e c x) := by
  have h := (normalizedIntegralChartIso n e x hx).symm.toLinearEquiv.bijective.comp hc
  change Bijective (fun k : ℤ => (normalizedIntegralChartIso n e x hx).inv.hom (k • c)) at h
  simpa only [integralChartFamily,dite_eq_left hx,map_zsmul] using h

/-- The chart family is realized by compact relative classes near
every point of that same source. No differentiability of the chart is needed. -/
theorem integralChartFamily_locally_realized
    {E X : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    [TopologicalSpace X] [T2Space X]
    (n : ℕ) (e : OpenPartialHomeomorph X E)
    (c : integralLocalHomology n (0 : E)) :
    LocallyRealizedIntegralClasses n (integralChartFamily n e c) e.source := by
  intro p hp
  obtain ⟨K,hKs,hK,hpK,a,ha,_hu⟩ :=
    exists_compact_chart_neighborhood_class n e p hp c
  refine ⟨K,hK,hpK,hKs,a,?_⟩
  intro x hx
  let I := normalizedIntegralChartIso n e x (hKs hx)
  have hI : I.hom.hom (I.inv.hom c) = c :=
    congrArg (fun f => f.hom c) I.inv_hom_id
  apply I.toLinearEquiv.injective
  change I.hom.hom (integralClassAt n K x hx a) =
    I.hom.hom (integralChartFamily n e c x)
  have hc : integralChartFamily n e c x = I.inv.hom c := by
    simp only [integralChartFamily,dite_eq_left (hKs hx)]
    rfl
  rw [hc,hI]
  exact ha x hx

end MCWDClassification
#print axioms MCWDClassification.normalizedIntegralChartIso
#print axioms MCWDClassification.integralChartFamily
#print axioms MCWDClassification.integralChartFamily_is_generator
#print axioms MCWDClassification.integralChartFamily_locally_realized
