module
public import MCWDClassification.SurfaceLevelPathConnectedness
public import MCWDClassification.AnalyticFibreComponents
public import MCWDClassification.HarmonicProngedFoliations
public import MCWDClassification.ConnectedHolomorphicCharts

/-! # Topological foliations from local harmonic fibre coordinates

Source: source/MCWD.pdf, Sections 2 and 4. A circle-valued or other
first integral is used only through its local fibre relation. The
constructed leaves remain the original connected fibre components;
no globally real-valued transverse potential is assumed.
-/
@[expose] public section
open Set Function Filter Topology AreaDeficit.Surfaces
open scoped Topology Manifold
noncomputable section
namespace MCWDClassification
variable {M Y : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
  [IsManifold 𝓘(ℂ) 1 M]

theorem analytic_fibre_pathConnected_neighbourhoods
    (v : M → Y)
    (hmodels : ∀ a, ∃ (V : Set M) (q : M → ℂ), IsOpen V ∧ a ∈ V ∧
      MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) q V ∧
      (∀ x ∈ V, ¬ ∃ c : ℂ, q =ᶠ[𝓝 x] (fun _ => c)) ∧
      ∀ x ∈ V, ∀ y ∈ V, v x = v y ↔ (q x).im = (q y).im)
    (a : M) (U : Set M) (hU : IsOpen U) (haU : a ∈ U) :
    ∃ W : Set M, IsOpen W ∧ a ∈ W ∧ W ⊆ U ∧
      IsPathConnected ({x | v x = v a} ∩ W) := by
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
  obtain ⟨W, hW, haW, hWUV, hc⟩ := exists_pathConnected_level_neighbourhood_in_chart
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


theorem locallyPathConnectedSpace_analytic_fibre
    (v : M → Y)
    (hmodels : ∀ a, ∃ (V : Set M) (q : M → ℂ), IsOpen V ∧ a ∈ V ∧
      MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) q V ∧
      (∀ x ∈ V, ¬ ∃ c : ℂ, q =ᶠ[𝓝 x] (fun _ => c)) ∧
      ∀ x ∈ V, ∀ y ∈ V, v x = v y ↔ (q x).im = (q y).im)
    (c : Y) : LocallyPathConnectedSpace {x | v x = c} := by
  apply locallyPathConnectedSpace_of_pathConnected_intersections
  intro b hb U hU hbU
  obtain ⟨V, hV, hbV, hVU, hpc⟩ :=
    analytic_fibre_pathConnected_neighbourhoods v hmodels b U hU hbU
  refine ⟨V, hV, hbV, hVU, ?_⟩
  have hbc : v b = c := hb
  simpa only [hbc] using hpc

theorem locallyPathConnectedSpace_analytic_fibre_component
    (v : M → Y)
    (hmodels : ∀ a, ∃ (V : Set M) (q : M → ℂ), IsOpen V ∧ a ∈ V ∧
      MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) q V ∧
      (∀ x ∈ V, ¬ ∃ c : ℂ, q =ᶠ[𝓝 x] (fun _ => c)) ∧
      ∀ x ∈ V, ∀ y ∈ V, v x = v y ↔ (q x).im = (q y).im)
    (a : M) : LocallyPathConnectedSpace (levelComponent v a) := by
  apply locallyPathConnectedSpace_component_of_pathConnected_intersections
  intro b hb U hU hbU
  obtain ⟨V, hV, hbV, hVU, hpc⟩ :=
    analytic_fibre_pathConnected_neighbourhoods v hmodels b U hU hbU
  refine ⟨V, hV, hbV, hVU, ?_⟩
  have hba : v b = v a := hb
  simpa only [hba] using hpc

theorem isPathConnected_analytic_fibre_component
    (v : M → Y)
    (hmodels : ∀ a, ∃ (V : Set M) (q : M → ℂ), IsOpen V ∧ a ∈ V ∧
      MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) q V ∧
      (∀ x ∈ V, ¬ ∃ c : ℂ, q =ᶠ[𝓝 x] (fun _ => c)) ∧
      ∀ x ∈ V, ∀ y ∈ V, v x = v y ↔ (q x).im = (q y).im)
    (a : M) : IsPathConnected (levelComponent v a) := by
  let : LocallyPathConnectedSpace {x | v x = v a} :=
    locallyPathConnectedSpace_analytic_fibre v hmodels (v a)
  unfold levelComponent
  have heq := pathComponentIn_eq_connectedComponentIn_of_locallyPathConnected
    ({y : M | v y = v a}) (x := a) (show v a = v a from rfl)
  rw [← heq]
  exact isPathConnected_pathComponentIn rfl


theorem exists_pronged_chart_for_surface_fibres
    (u : M → Y)
    (hmodels : ∀ a, ∃ (V : Set M) (q : M → ℂ), IsOpen V ∧ a ∈ V ∧
      MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) q V ∧
      (∀ x ∈ V, ¬ ∃ c : ℂ, q =ᶠ[𝓝 x] (fun _ => c)) ∧
      ∀ x ∈ V, ∀ y ∈ V, u x = u y ↔ (q x).im = (q y).im) (a : M) :
    ∃ (n : ℕ) (e : OpenPartialHomeomorph M ℂ),
      0 < n ∧ a ∈ e.source ∧ e a = 0 ∧
      e.target = ProngedModels.prongDomain (2 * n) ∧
      ∀ y ∈ e.source,
        e '' pathComponentIn ({z | u z = u y} ∩ e.source) y =
          ProngedModels.prongLeaf (2 * n) (e y) := by
  obtain ⟨V, q, hV, haV, hq, hqn, hread⟩ := hmodels a
  obtain ⟨E, haE, hEV, _, hEhol⟩ := exists_connected_holomorphic_chart a V hV haV
  have hF : AnalyticOnNhd ℂ (q ∘ E.symm) E.target :=
    analyticOnNhd_comp_inverse_holomorphic_chart E hEhol q V hV hq hEV
  obtain ⟨n, H, hn, haH, hH0, hHt, hHs, hHplaque⟩ :=
    exists_pronged_chart_for_harmonic_levels_within (q ∘ E.symm) (E a)
      (hF _ (E.map_source haE)) (nonconstant_germ_comp_inverse_chart q E a haE (hqn a haV))
      E.target E.open_target (E.map_source haE)
  let e := E.trans H
  have hes : e.source = E.source ∩ E ⁻¹' H.source := E.trans_source H
  have het : e.target = H.target := by
    change (E.trans H).target = H.target
    rw [OpenPartialHomeomorph.trans_target]
    apply inter_eq_left.mpr
    intro z hz
    exact hHs (H.map_target hz)
  have hae : a ∈ e.source := by rw [hes]; exact ⟨haE, haH⟩
  have hcoord (z w : M) (hz : z ∈ E.source) (hw : w ∈ E.source) :
      u z = u w ↔ ((q ∘ E.symm) (E z)).im = ((q ∘ E.symm) (E w)).im := by
    simpa only [comp_apply, E.left_inv hz, E.left_inv hw] using hread z (hEV hz) w (hEV hw)
  refine ⟨n, e, hn, hae, hH0, het.trans hHt, ?_⟩
  intro y hy
  have hyE : y ∈ E.source := (hes ▸ hy).1
  have hyH : E y ∈ H.source := (hes ▸ hy).2
  have himage : E '' ({z | u z = u y} ∩ e.source) =
      {z : ℂ | ((q ∘ E.symm) z).im = ((q ∘ E.symm) (E y)).im} ∩ H.source := by
    ext z
    constructor
    · rintro ⟨w, ⟨hwu, hws⟩, rfl⟩
      have hwE : w ∈ E.source := (hes ▸ hws).1
      refine ⟨?_, (hes ▸ hws).2⟩
      change ((q ∘ E.symm) (E w)).im = ((q ∘ E.symm) (E y)).im
      exact (hcoord w y hwE hyE).mp hwu
    · rintro ⟨hzf, hzH⟩
      have hzE : z ∈ E.target := hHs hzH
      have hzs := E.map_target hzE
      have hzsS : E.symm z ∈ e.source := by
        rw [hes]
        exact ⟨hzs, by simpa only [mem_preimage, E.right_inv hzE] using hzH⟩
      refine ⟨E.symm z, ⟨?_, hzsS⟩, E.right_inv hzE⟩
      change u (E.symm z) = u y
      apply (hcoord _ y hzs hyE).mpr
      simpa only [mem_ofPred_eq, E.right_inv hzE] using hzf
  change (H ∘ E) '' pathComponentIn ({z | u z = u y} ∩ e.source) y =
    ProngedModels.prongLeaf (2 * n) (H (E y))
  have hcomp : (H ∘ E) '' pathComponentIn ({z | u z = u y} ∩ e.source) y =
      H '' (E '' pathComponentIn ({z | u z = u y} ∩ e.source) y) := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨E w, ⟨w, hw, rfl⟩, rfl⟩
    · rintro ⟨v, ⟨w, hw, rfl⟩, rfl⟩
      exact ⟨w, hw, rfl⟩
  rw [hcomp, chart_image_pathComponentIn E
    ({z | u z = u y} ∩ e.source)
    (fun z hz => (hes ▸ hz.2).1) y ⟨rfl, hy⟩, himage]
  exact hHplaque (E y) hyH


/-- The construction also covers circle-valued phase coordinates: only
their local equality relation must be given by harmonic levels. -/
def topologicalFibreComponentFoliation
    (u : M → Y)
    (hmodels : ∀ a, ∃ (V : Set M) (q : M → ℂ), IsOpen V ∧ a ∈ V ∧
      MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) q V ∧
      (∀ x ∈ V, ¬ ∃ c : ℂ, q =ᶠ[𝓝 x] (fun _ => c)) ∧
      ∀ x ∈ V, ∀ y ∈ V, u x = u y ↔ (q x).im = (q y).im) :
    TopologicalSingularFoliation M where
  leaf := levelComponent u
  point_mem := mem_levelComponent u
  path_connected := isPathConnected_analytic_fibre_component u hmodels
  leaf_eq := fun _ _ h => levelComponent_eq_of_mem u h
  local_model := by
    intro a
    obtain ⟨n, e, hn, hae, he0, het, hplaque⟩ :=
      exists_pronged_chart_for_surface_fibres u hmodels a
    refine ⟨2 * n, by omega, e, hae, he0, het, ?_⟩
    intro y hy
    rw [local_path_component_levelComponent u e.source y hy]
    exact hplaque y hy


/-- The local coordinate comparison also gives the separate harmonicity
property, without requiring a global real-valued function. -/
theorem topologicalFibreComponentFoliation_isHarmonic
    (u : M → Y)
    (hmodels : ∀ a, ∃ (V : Set M) (q : M → ℂ), IsOpen V ∧ a ∈ V ∧
      MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) q V ∧
      (∀ x ∈ V, ¬ ∃ c : ℂ, q =ᶠ[𝓝 x] (fun _ => c)) ∧
      ∀ x ∈ V, ∀ y ∈ V, u x = u y ↔ (q x).im = (q y).im) :
    (topologicalFibreComponentFoliation u hmodels).IsHarmonic := by
  intro a
  obtain ⟨V, q, hV, haV, hq, hqn, hread⟩ := hmodels a
  refine ⟨V, q, hV, haV, hq, hqn, ?_⟩
  intro y hy
  change pathComponentIn (levelComponent u y ∩ V) y = _
  rw [local_path_component_levelComponent u V y hy]
  apply congrArg (fun S => pathComponentIn S y)
  ext w
  exact and_congr_left (fun hw => hread w hw y hy)


end MCWDClassification
