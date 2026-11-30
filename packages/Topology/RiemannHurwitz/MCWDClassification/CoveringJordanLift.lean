module
public import MCWDClassification.FiniteCoveringClosedLift
public import MCWDClassification.LocallyInjectiveJordanSubcurve
public import MCWDClassification.JordanWholeRealSpace

@[expose] public section
open Set Function
noncomputable section
namespace MCWDClassification

/-- A locally injective base circuit whose monodromy fixes a lifted point
lifts to a closed locally injective path. Its range therefore contains a
Jordan curve. This is the geometric step after the finite-fibre return
argument; the choice of a circuit of the target circle is separate. -/
theorem jordan_curve_of_returning_lift
    {X Y : Type*} [TopologicalSpace X] [T2Space X] [TopologicalSpace Y]
    (p : X → Y) (hc : IsCoveringMap p) (y : Y) (γ : Path y y)
    (hi : IsLocallyInjective γ) (a : p ⁻¹' {y})
    (hr : hc.monodromy (Path.Homotopic.Quotient.mk γ) a = a) :
    ∃ (δ : Path a.val a.val) (J : Set X),
      (∀ t, p (δ t) = γ t) ∧ J ⊆ range δ ∧ TauCeti.IsJordanCurve J := by
  let β := hc.liftPath γ a.val (γ.source.trans a.property.symm)
  have h0 : β 0 = a.val := hc.liftPath_zero ..
  have h1 : β 1 = a.val := congrArg Subtype.val hr
  have hproj : p ∘ β = γ := hc.liftPath_lifts ..
  have hβ : IsLocallyInjective β := by
    intro t
    obtain ⟨V, hV, ht, hVI⟩ := hi t
    refine ⟨V, hV, ht, ?_⟩
    intro s hs r hr he
    apply hVI hs hr
    have h := congrArg p he
    simpa only [← congrFun hproj s, ← congrFun hproj r, comp_apply] using h
  let δ : Path a.val a.val := ⟨β, h0, h1⟩
  obtain ⟨J, hJ, hj⟩ := exists_jordan_subcurve_of_locallyInjective β hβ
    ⟨0, 1, by norm_num, h0.trans h1.symm⟩
  exact ⟨δ, J, fun t => congrFun hproj t, hJ, hj⟩

/-- A returning locally injective circuit identifies the entire connected
real-charted covering space as a circle, not merely a subset of it. -/
theorem jordan_univ_of_returning_lift
    {X Y : Type*} [TopologicalSpace X] [T2Space X] [PreconnectedSpace X]
    [TopologicalSpace Y]
    (p : X → Y) (hc : IsCoveringMap p) (y : Y) (γ : Path y y)
    (hi : IsLocallyInjective γ) (a : p ⁻¹' {y})
    (hr : hc.monodromy (Path.Homotopic.Quotient.mk γ) a = a)
    (hcharts : ∀ x : X, ∃ e : OpenPartialHomeomorph X ℝ, x ∈ e.source) :
    TauCeti.IsJordanCurve (univ : Set X) := by
  obtain ⟨δ, J, _, _, hj⟩ := jordan_curve_of_returning_lift p hc y γ hi a hr
  have he := jordan_curve_eq_univ_of_real_charts hj (fun x _ => hcharts x)
  exact he ▸ hj

end MCWDClassification
