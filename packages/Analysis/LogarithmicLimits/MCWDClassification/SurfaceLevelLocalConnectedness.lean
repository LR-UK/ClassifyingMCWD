module
public import MCWDClassification.ChartLevelNeighbourhoods
public import MCWDClassification.AnalyticLevelLocalConnectedness
public import MCWDClassification.LocalLevelGerms
public import MCWDClassification.LevelComponents

@[expose] public section
open Set Function Filter Topology AreaDeficit.Surfaces
open scoped Topology Manifold
noncomputable section
namespace MCWDClassification

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
  [IsManifold 𝓘(ℂ) 1 M]

/-- Nonconstant local holomorphic potentials give connected surface-level
neighbourhoods, including points where the potential has zero derivative. -/
theorem surface_level_connected_neighbourhoods
    (u : M → ℝ)
    (hmodels : ∀ a, ∃ (V : Set M) (q : M → ℂ), IsOpen V ∧ a ∈ V ∧
      MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) q V ∧
      (∀ x ∈ V, ¬ ∃ c : ℂ, q =ᶠ[𝓝 x] (fun _ => c)) ∧
      ∀ x ∈ V, u x = (q x).im)
    (a : M) (U : Set M) (hU : IsOpen U) (haU : a ∈ U) :
    ∃ W : Set M, IsOpen W ∧ a ∈ W ∧ W ⊆ U ∧
      IsConnected ({x | u x = u a} ∩ W) := by
  obtain ⟨V, q, hV, haV, hq, hn, hread⟩ := hmodels a
  let E := (chartAt ℂ a).restr V
  have hEs : E.source = (chartAt ℂ a).source ∩ V :=
    (chartAt ℂ a).restr_source' V hV
  have haE : a ∈ E.source := by rw [hEs]; exact ⟨mem_chart_source ℂ a, haV⟩
  have hE : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) E E.source :=
    (mdifferentiable_chart (I := 𝓘(ℂ)) a).1.mono (fun x hx => (hEs ▸ hx).1)
  have hEi := AreaDeficit.Surfaces.mdifferentiableOn_symm hE
  have hd : DifferentiableOn ℂ (q ∘ E.symm) E.target := by
    intro t ht
    have hs := E.map_target ht
    have hsV : E.symm t ∈ V := (hEs ▸ hs).2
    have hdq := (hq _ hsV).mdifferentiableAt (hV.mem_nhds hsV)
    have hdi := (hEi t ht).mdifferentiableAt (E.open_target.mem_nhds ht)
    exact (hdq.comp t hdi).differentiableAt.differentiableWithinAt
  apply exists_connected_level_neighbourhood_in_chart u E a haE (q ∘ E.symm)
    (hd.analyticAt (E.open_target.mem_nhds (E.map_source haE)))
    (nonconstant_germ_comp_inverse_chart q E a haE (hn a haV)) _ U hU haU
  intro x hx
  simpa only [comp_apply, E.left_inv hx] using hread x (hEs ▸ hx).2

/-- Connected surface-level leaves are locally connected when their scalar
coordinate has nonconstant holomorphic local potentials. -/
theorem locallyConnectedSpace_surface_levelComponent
    (u : M → ℝ)
    (hmodels : ∀ a, ∃ (V : Set M) (q : M → ℂ), IsOpen V ∧ a ∈ V ∧
      MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) q V ∧
      (∀ x ∈ V, ¬ ∃ c : ℂ, q =ᶠ[𝓝 x] (fun _ => c)) ∧
      ∀ x ∈ V, u x = (q x).im) (a : M) :
    LocallyConnectedSpace (levelComponent u a) := by
  apply locallyConnectedSpace_component_of_connected_intersections
  intro b hb U hU hbU
  obtain ⟨W, hW, hbW, hWU, hc⟩ := surface_level_connected_neighbourhoods u hmodels b U hU hbU
  refine ⟨W, hW, hbW, hWU, ?_⟩
  have hba : u b = u a := hb
  simpa only [hba] using hc

/-- The actual covering-potential construction discharges the local-model
hypotheses, so its connected leaves are locally connected. -/
theorem locallyConnectedSpace_cover_levelComponent
    (p : DiscCover M) (h : unitDisc → ℂ)
    (hh : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) h) (hn : ¬ ∃ c : ℂ, ∀ x, h x = c)
    (u : M → ℝ) (hu : ∀ x, u (p.projection x) = (h x).im) (a : M) :
    LocallyConnectedSpace (levelComponent u a) :=
  locallyConnectedSpace_surface_levelComponent u
    (exists_local_holomorphic_level_model_germs p h hh hn u hu) a

end MCWDClassification
