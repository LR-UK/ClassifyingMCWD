module
public import MCWDClassification.ConnectedHolomorphicCharts
public import MCWDClassification.ChartHolomorphicPlaques
public import MCWDClassification.FoliationPlaqueRestriction
public import MCWDClassification.FoliationPlaqueGlobalisation

@[expose] public section
open Set Function Filter Topology AreaDeficit.Surfaces
open scoped Manifold
noncomputable section
namespace MCWDClassification
variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
  [IsManifold 𝓘(ℂ) 1 M]

/-- An analytic foliation refining the connected levels of a scalar
function with nonconstant local holomorphic potentials equals that level
foliation. Local harmonic comparison, followed by connectedness of whole
leaves, proves equality rather than assuming maximality of the competitor. -/
theorem analytic_foliation_eq_levelComponents
    (C : SingularAnalyticFoliation M) (u : M → ℝ)
    (hmodels : ∀ a, ∃ (V : Set M) (q : M → ℂ), IsOpen V ∧ a ∈ V ∧
      MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) q V ∧
      (∀ x ∈ V, ¬ ∃ c : ℂ, q =ᶠ[𝓝 x] (fun _ => c)) ∧
      ∀ x ∈ V, u x = (q x).im)
    (hrefine : ∀ a, C.leaf a ⊆ levelComponent u a) :
    ∀ a, C.leaf a = levelComponent u a := by
  let D := levelComponentFoliation u hmodels
  apply foliation_leaf_eq_of_local_plaques C D hrefine
    (fun a => locallyConnectedSpace_surface_levelComponent u hmodels a)
  intro a
  obtain ⟨V, p, hV, haV, hp, hpn, hpmodel⟩ := C.local_model a
  obtain ⟨W, q, hW, haW, hq, hqn, hread⟩ := hmodels a
  obtain ⟨e, hae, hes, hec, hehol⟩ :=
    exists_connected_holomorphic_chart a (V ∩ W) (hV.inter hW) ⟨haV, haW⟩
  have heV : e.source ⊆ V := fun x hx => (hes hx).1
  have heW : e.source ⊆ W := fun x hx => (hes hx).2
  have hmodel := foliation_local_model_restrict C p V e.source heV hpmodel
  have hcompare := chart_holomorphic_plaques_eq e p q hec
    (analyticOnNhd_comp_inverse_holomorphic_chart e hehol p V hV hp heV)
    (analyticOnNhd_comp_inverse_holomorphic_chart e hehol q W hW hq heW)
    a hae (hpn a haV) (hqn a haW) (by
      intro x hx y hy
      have hyC : y ∈ connectedComponentIn (C.leaf x ∩ e.source) x := by
        rw [hmodel x hx]
        exact hy
      have hyLeaf := (connectedComponentIn_subset _ _ hyC).1
      have hyS := (connectedComponentIn_subset _ _ hyC).2
      have hu : u y = u x := levelComponent_subset u x (hrefine x hyLeaf)
      rw [hread y (heW hyS), hread x (heW hx)] at hu
      exact hu)
  refine ⟨e.source, e.open_source, hae, ?_⟩
  change connectedComponentIn (C.leaf a ∩ e.source) a =
    connectedComponentIn (levelComponent u a ∩ e.source) a
  rw [hmodel a hae, hcompare a hae, local_component_levelComponent u e.source a hae]
  congr 1
  ext y
  constructor
  · rintro ⟨hy, hys⟩
    refine ⟨?_, hys⟩
    change u y = u a
    rw [hread y (heW hys), hread a haW]
    exact hy
  · rintro ⟨hy, hys⟩
    refine ⟨?_, hys⟩
    change (q y).im = (q a).im
    rw [← hread y (heW hys), ← hread a haW]
    exact hy
end MCWDClassification
