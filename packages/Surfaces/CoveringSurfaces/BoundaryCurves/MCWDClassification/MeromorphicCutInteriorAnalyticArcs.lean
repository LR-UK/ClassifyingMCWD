module
public import MCWDClassification.ClosedCutLiftedArcCharts
public import MCWDClassification.MeromorphicSourcePieceDrawings

@[expose] public section
noncomputable section
open Set Metric Function Filter
open scoped Topology
namespace WanderingDynamics.PlaneMeromorphicMap

/-- Every interior point of the SAME closed-cut preimage carrier has a
regular analytic arc germ, directly from actual critical-value avoidance.
There is no source arc-chart hypothesis or new exceptional radius. -/
theorem forwardComponent_radial_arc_interior_regular
    (f : PlaneMeromorphicMap) {z : ℂ} (hz : z ∈ f.fatouSet) (n : ℕ)
    {Ω : Set ℂ} (hΩ : IsOpen Ω) (a : ℂ) (R : ℝ)
    (A P : Set ℂ) (hP : P.Finite)
    (harcs : ∀ y ∈ A \ P,FunctionTheory.HasRegularAnalyticArcAt (A \ P) y)
    (havoid : Disjoint A
      (MCWDClassification.planeCriticalValues f.representative (f.forwardComponent z n)))
    (hPfront : A ∩ P ⊆ frontier Ω) :
    let W := (f.forwardComponent z n : Set ℂ) ∩ f.representative ⁻¹' Ω
    let C := connectedComponentIn (W ∩ ball (0 : ℂ) R) a
    let K := closure C ∩ f.representative ⁻¹' A
    ∀ p ∈ K,p ∈ C → FunctionTheory.HasRegularAnalyticArcAt K p := by
  dsimp only
  intro p hp hpC
  have hC : IsOpen (connectedComponentIn
      (((f.forwardComponent z n : Set ℂ) ∩ f.representative ⁻¹' Ω) ∩ ball (0 : ℂ) R) a) :=
    ((f.forwardComponent_target_preimage_isOpen hz n hΩ).inter isOpen_ball).connectedComponentIn
  have hpW := (connectedComponentIn_subset _ _ hpC).1
  have hpP : f.representative p ∉ P := by
    intro he
    exact (hPfront ⟨hp.2,he⟩).2 (hΩ.interior_eq.symm ▸ hpW.2)
  have hd : deriv f.representative p ≠ 0 := by
    intro he
    exact disjoint_left.mp havoid hp.2 ⟨p,⟨hpW.1,he⟩,rfl⟩
  have hf : AnalyticAt ℂ f.representative p := f.fatouSet_subset_validOrbitSet
    (f.fatouComponent_subset_fatouSet ((f.representative^[n]) z) hpW.1) 0
  exact MCWDClassification.closed_cut_target_preimage_regular_at_interior hC hP hpC hf hd hpP
    (harcs _ ⟨hp.2,hpP⟩)

end WanderingDynamics.PlaneMeromorphicMap

