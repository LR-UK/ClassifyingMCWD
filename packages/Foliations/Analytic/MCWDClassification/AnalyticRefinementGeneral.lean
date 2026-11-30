module
public import MCWDClassification.AnalyticFoliationRefinementRigidity

@[expose] public section
open Set Function Filter Topology AreaDeficit.Surfaces
open scoped Manifold
noncomputable section
namespace MCWDClassification

/-- The existing harmonic plaque comparison also applies to a target
analytic foliation with locally connected leaves, without requiring a
globally real-valued first integral. This is used for transverse levels
whose coordinate is defined modulo a covering period. -/
theorem analytic_foliations_eq_of_refinement
    {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ) 1 M]
    (C D : SingularAnalyticFoliation M)
    (hrefine : ∀ a, C.leaf a ⊆ D.leaf a)
    (hlc : ∀ a, LocallyConnectedSpace (D.leaf a)) :
    ∀ a, C.leaf a = D.leaf a := by
  apply foliation_leaf_eq_of_local_plaques C D hrefine hlc
  intro a
  obtain ⟨V, p, hV, haV, hp, hpn, hpmodel⟩ := C.local_model a
  obtain ⟨W, q, hW, haW, hq, hqn, hqmodel⟩ := D.local_model a
  obtain ⟨e, hae, hes, hec, hehol⟩ :=
    exists_connected_holomorphic_chart a (V ∩ W) (hV.inter hW) ⟨haV, haW⟩
  have heV : e.source ⊆ V := fun x hx => (hes hx).1
  have heW : e.source ⊆ W := fun x hx => (hes hx).2
  have hmodelC := foliation_local_model_restrict C p V e.source heV hpmodel
  have hmodelD := foliation_local_model_restrict D q W e.source heW hqmodel
  have hcompare := chart_holomorphic_plaques_eq e p q hec
    (analyticOnNhd_comp_inverse_holomorphic_chart e hehol p V hV hp heV)
    (analyticOnNhd_comp_inverse_holomorphic_chart e hehol q W hW hq heW)
    a hae (hpn a haV) (hqn a haW) (by
      intro x hx y hy
      have hyC : y ∈ connectedComponentIn (C.leaf x ∩ e.source) x := by
        rw [hmodelC x hx]
        exact hy
      have hyD : y ∈ connectedComponentIn (D.leaf x ∩ e.source) x :=
        connectedComponentIn_mono x (inter_subset_inter_left e.source (hrefine x)) hyC
      rw [hmodelD x hx] at hyD
      exact (connectedComponentIn_subset _ _ hyD).1)
  refine ⟨e.source, e.open_source, hae, ?_⟩
  rw [hmodelC a hae, hmodelD a hae]
  exact hcompare a hae

end MCWDClassification
