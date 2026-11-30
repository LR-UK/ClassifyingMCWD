module
public import MCWDClassification.AnalyticRefinementGeneral
public import MCWDClassification.SurfaceLevelLocalConnectedness
public import MCWDClassification.ConnectedCountableLevels
public import Mathlib.Topology.MetricSpace.Pseudo.Constructions

@[expose] public section
open Set Function Filter Topology AreaDeficit.Surfaces
open scoped Topology Manifold
noncomputable section
namespace MCWDClassification

/-- A continuous metric-valued coordinate with countable image on a
connected set is constant. This is the real countable-image lemma applied
to distance from one image point. -/
theorem metric_eq_on_preconnected_of_countable_image
    {X Y : Type*} [TopologicalSpace X] [MetricSpace Y]
    (v : X → Y) (S : Set X) (hS : IsPreconnected S)
    (hv : ContinuousOn v S) (hc : (v '' S).Countable)
    {x y : X} (hx : x ∈ S) (hy : y ∈ S) : v x = v y := by
  have hcount : ((fun a => dist (v a) (v x)) '' S).Countable := by
    simpa only [image_image, Function.comp_def] using hc.image (fun b => dist b (v x))
  have he := eq_on_preconnected_of_countable_image (fun a => dist (v a) (v x)) S hS
    (continuous_dist.comp_continuousOn (hv.prodMk continuousOn_const)) hcount hx hy
  have hz : dist (v y) (v x) = 0 := by simpa only [dist_self] using he.symm
  exact (dist_eq_zero.mp hz).symm

variable {M Y : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
  [IsManifold 𝓘(ℂ) 1 M]

/-- A first integral whose fibres are locally holomorphic levels has
connected fibre neighbourhoods. The integral need not be globally real
valued: its local equality relation is what the plaque arguments use. -/
theorem analytic_fibre_connected_neighbourhoods
    (v : M → Y)
    (hmodels : ∀ a, ∃ (V : Set M) (q : M → ℂ), IsOpen V ∧ a ∈ V ∧
      MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) q V ∧
      (∀ x ∈ V, ¬ ∃ c : ℂ, q =ᶠ[𝓝 x] (fun _ => c)) ∧
      ∀ x ∈ V, ∀ y ∈ V, v x = v y ↔ (q x).im = (q y).im)
    (a : M) (U : Set M) (hU : IsOpen U) (haU : a ∈ U) :
    ∃ W : Set M, IsOpen W ∧ a ∈ W ∧ W ⊆ U ∧
      IsConnected ({x | v x = v a} ∩ W) := by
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
    exact (((hq _ hsV).mdifferentiableAt (hV.mem_nhds hsV)).comp t
      ((hEi t ht).mdifferentiableAt (E.open_target.mem_nhds ht))).differentiableAt.differentiableWithinAt
  obtain ⟨W, hW, haW, hWUV, hc⟩ := exists_connected_level_neighbourhood_in_chart
    (fun x => (q x).im) E a haE (q ∘ E.symm)
    (hd.analyticAt (E.open_target.mem_nhds (E.map_source haE)))
    (nonconstant_germ_comp_inverse_chart q E a haE (hn a haV))
    (by intro x hx; simp only [comp_apply, E.left_inv hx])
    (U ∩ V) (hU.inter hV) ⟨haU, haV⟩
  refine ⟨W, hW, haW, fun x hx => (hWUV hx).1, ?_⟩
  have heq : {x | v x = v a} ∩ W = {x | (q x).im = (q a).im} ∩ W := by
    ext x
    exact and_congr_left (fun hx => hread x (hWUV hx).2 a haV)
  rw [heq]
  exact hc

/-- Connected components of these fibres are locally connected, including
singular leaves. This discharges the global refinement lemma's topological
hypothesis for a circle-valued transverse first integral. -/
theorem locallyConnectedSpace_analytic_fibre_component
    (v : M → Y)
    (hmodels : ∀ a, ∃ (V : Set M) (q : M → ℂ), IsOpen V ∧ a ∈ V ∧
      MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) q V ∧
      (∀ x ∈ V, ¬ ∃ c : ℂ, q =ᶠ[𝓝 x] (fun _ => c)) ∧
      ∀ x ∈ V, ∀ y ∈ V, v x = v y ↔ (q x).im = (q y).im)
    (a : M) : LocallyConnectedSpace (levelComponent v a) := by
  apply locallyConnectedSpace_component_of_connected_intersections
  intro b hb U hU hbU
  obtain ⟨W, hW, hbW, hWU, hc⟩ := analytic_fibre_connected_neighbourhoods v hmodels b U hU hbU
  refine ⟨W, hW, hbW, hWU, ?_⟩
  have hba : v b = v a := hb
  simpa only [hba] using hc

omit [IsManifold 𝓘(ℂ) 1 M] in
/-- The fibre components form a singular analytic foliation when their
local equality relation is given by nonconstant holomorphic potentials. -/
theorem exists_analytic_fibre_component_foliation
    (v : M → Y)
    (hmodels : ∀ a, ∃ (V : Set M) (q : M → ℂ), IsOpen V ∧ a ∈ V ∧
      MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) q V ∧
      (∀ x ∈ V, ¬ ∃ c : ℂ, q =ᶠ[𝓝 x] (fun _ => c)) ∧
      ∀ x ∈ V, ∀ y ∈ V, v x = v y ↔ (q x).im = (q y).im) :
    ∃ D : SingularAnalyticFoliation M, ∀ a, D.leaf a = levelComponent v a := by
  refine ⟨{ leaf := levelComponent v
            point_mem := mem_levelComponent v
            connected := isConnected_levelComponent v
            leaf_eq := fun _ _ hy => levelComponent_eq_of_mem v hy
            local_model := ?_ }, fun _ => rfl⟩
  intro a
  obtain ⟨V, q, hV, haV, hq, hn, hread⟩ := hmodels a
  refine ⟨V, q, hV, haV, hq, hn, ?_⟩
  intro x hx
  rw [local_component_levelComponent v V x hx]
  apply congrArg (fun S => connectedComponentIn S x)
  ext y
  exact and_congr_left (fun hy => hread y hy x hx)

/-- The connected-component characterisation determines the analytic
foliation uniquely. This extends the existing real harmonic-level argument
to the circle-valued coordinate needed for eventually-isometric leaves. -/
theorem analytic_foliation_eq_fibre_components_of_constancy
    (D : SingularAnalyticFoliation M) (v : M → Y)
    (hmodels : ∀ a, ∃ (V : Set M) (q : M → ℂ), IsOpen V ∧ a ∈ V ∧
      MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) q V ∧
      (∀ x ∈ V, ¬ ∃ c : ℂ, q =ᶠ[𝓝 x] (fun _ => c)) ∧
      ∀ x ∈ V, ∀ y ∈ V, v x = v y ↔ (q x).im = (q y).im)
    (hconst : ∀ a y, y ∈ D.leaf a → v y = v a) :
    ∀ a, D.leaf a = levelComponent v a := by
  obtain ⟨C, hC⟩ := exists_analytic_fibre_component_foliation v hmodels
  have hrefine (a : M) : D.leaf a ⊆ C.leaf a := by
    rw [hC]
    exact (D.connected a).isPreconnected.subset_connectedComponentIn (D.point_mem a)
      (fun y hy => hconst a y hy)
  intro a
  rw [← hC]
  exact analytic_foliations_eq_of_refinement D C hrefine (fun b => by
    rw [hC b]
    exact locallyConnectedSpace_analytic_fibre_component v hmodels b) a

end MCWDClassification
