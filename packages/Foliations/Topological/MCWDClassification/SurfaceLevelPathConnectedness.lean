module
public import MCWDClassification.HarmonicLevelTopology
public import MCWDClassification.SurfaceLevelLocalConnectedness

/-! # Path-connected harmonic level leaves on Riemann surfaces

Source: source/MCWD.pdf, singular-foliation preliminaries and Sections 4 and 5.
Local holomorphic power coordinates give path-connected level sections.
This transfers through the surface charts and proves that the constructed
connected harmonic level leaves are path-connected and locally path-connected.
-/
@[expose] public section
open Set Function Filter Topology AreaDeficit.Surfaces
open scoped Topology Manifold
noncomputable section
namespace MCWDClassification

theorem locallyPathConnectedSpace_of_pathConnected_intersections
    {X : Type*} [TopologicalSpace X] (S : Set X)
    (hlocal : ∀ a ∈ S, ∀ U : Set X, IsOpen U → a ∈ U →
      ∃ V : Set X, IsOpen V ∧ a ∈ V ∧ V ⊆ U ∧ IsPathConnected (S ∩ V)) :
    LocallyPathConnectedSpace S := by
  refine ⟨fun a => ⟨fun N => ?_⟩⟩
  constructor
  · intro hN
    obtain ⟨W, hWN, hWo, haW⟩ := mem_nhds_iff.mp hN
    obtain ⟨U, hUo, rfl⟩ := isOpen_induced_iff.mp hWo
    obtain ⟨V, hVo, haV, hVU, hpc⟩ := hlocal a.val a.property U hUo haW
    refine ⟨Subtype.val ⁻¹' V,
      ⟨(hVo.preimage continuous_subtype_val).mem_nhds haV, ?_⟩,
      fun b hb => hWN (hVU hb)⟩
    apply IsInducing.subtypeVal.isPathConnected_iff.mpr
    rwa [Subtype.image_preimage_coe]
  · rintro ⟨T, ⟨hT, _⟩, hTN⟩
    exact Filter.mem_of_superset hT hTN

theorem locallyPathConnectedSpace_component_of_pathConnected_intersections
    {X : Type*} [TopologicalSpace X] (S : Set X)
    (hlocal : ∀ a ∈ S, ∀ U : Set X, IsOpen U → a ∈ U →
      ∃ V : Set X, IsOpen V ∧ a ∈ V ∧ V ⊆ U ∧ IsPathConnected (S ∩ V)) (b : X) :
    LocallyPathConnectedSpace (connectedComponentIn S b) := by
  apply locallyPathConnectedSpace_of_pathConnected_intersections
  intro a ha U hU haU
  have haS := connectedComponentIn_subset S b ha
  obtain ⟨V, hV, haV, hVU, hc⟩ := hlocal a haS U hU haU
  have hsub : S ∩ V ⊆ connectedComponentIn S b := by
    rw [connectedComponentIn_eq ha]
    exact hc.isConnected.isPreconnected.subset_connectedComponentIn ⟨haS, haV⟩ inter_subset_left
  refine ⟨V, hV, haV, hVU, ?_⟩
  have heq : connectedComponentIn S b ∩ V = S ∩ V := by
    apply Subset.antisymm
    · exact inter_subset_inter_left V (connectedComponentIn_subset S b)
    · exact fun a ha => ⟨hsub ha, ha.2⟩
  rw [heq]
  exact hc


theorem exists_pathConnected_level_neighbourhood_in_chart
    {M : Type*} [TopologicalSpace M] (u : M → ℝ)
    (e : OpenPartialHomeomorph M ℂ) (a : M) (ha : a ∈ e.source)
    (q : ℂ → ℂ) (hq : AnalyticAt ℂ q (e a))
    (hnc : ¬ ∃ c : ℂ, q =ᶠ[𝓝 (e a)] (fun _ => c))
    (hread : ∀ x ∈ e.source, u x = (q (e x)).im)
    (U : Set M) (hU : IsOpen U) (haU : a ∈ U) :
    ∃ V : Set M, IsOpen V ∧ a ∈ V ∧ V ⊆ U ∧
      IsPathConnected ({x | u x = u a} ∩ V) := by
  have hea : e a ∈ e.target := e.map_source ha
  have haO : e a ∈ e.target ∩ e.symm ⁻¹' U :=
    ⟨hea, by simpa only [Set.mem_preimage, e.left_inv ha] using haU⟩
  obtain ⟨W, hW, heaW, hWsub, hconn⟩ :=
    exists_pathConnected_level_section q (e a) hq hnc
      (e.target ∩ e.symm ⁻¹' U) (e.isOpen_inter_preimage_symm hU) haO
  let V := e.source ∩ e ⁻¹' W
  have hV : IsOpen V := e.isOpen_inter_preimage hW
  have haV : a ∈ V := ⟨ha, heaW⟩
  have hVU : V ⊆ U := by
    intro x hx
    have hu := (hWsub hx.2).2
    simpa only [Set.mem_preimage, e.left_inv hx.1] using hu
  refine ⟨V, hV, haV, hVU, ?_⟩
  have heq : {x | u x = u a} ∩ V =
      e.symm '' ({z : ℂ | (q z).im = (q (e a)).im} ∩ W) := by
    ext x
    constructor
    · rintro ⟨hx, hxs, hxW⟩
      refine ⟨e x, ⟨?_, hxW⟩, e.left_inv hxs⟩
      simpa only [Set.mem_ofPred_eq, hread x hxs, hread a ha] using hx
    · rintro ⟨z, ⟨hz, hzW⟩, rfl⟩
      have hzt := (hWsub hzW).1
      have hzs := e.map_target hzt
      refine ⟨?_, hzs, ?_⟩
      · change u (e.symm z) = u a
        rw [hread _ hzs, hread a ha, e.right_inv hzt]
        exact hz
      · change e (e.symm z) ∈ W
        simpa only [e.right_inv hzt] using hzW
  rw [heq]
  exact hconn.image' (e.symm.continuousOn.mono (fun z hz => (hWsub hz.2).1))

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
  [IsManifold 𝓘(ℂ) 1 M]

theorem surface_level_pathConnected_neighbourhoods
    (u : M → ℝ)
    (hmodels : ∀ a, ∃ (V : Set M) (q : M → ℂ), IsOpen V ∧ a ∈ V ∧
      MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) q V ∧
      (∀ x ∈ V, ¬ ∃ c : ℂ, q =ᶠ[𝓝 x] (fun _ => c)) ∧
      ∀ x ∈ V, u x = (q x).im)
    (a : M) (U : Set M) (hU : IsOpen U) (haU : a ∈ U) :
    ∃ W : Set M, IsOpen W ∧ a ∈ W ∧ W ⊆ U ∧
      IsPathConnected ({x | u x = u a} ∩ W) := by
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
  apply exists_pathConnected_level_neighbourhood_in_chart u E a haE (q ∘ E.symm)
    (hd.analyticAt (E.open_target.mem_nhds (E.map_source haE)))
    (nonconstant_germ_comp_inverse_chart q E a haE (hn a haV)) _ U hU haU
  intro x hx
  simpa only [comp_apply, E.left_inv hx] using hread x (hEs ▸ hx).2


theorem locallyPathConnectedSpace_surface_levelComponent
    (u : M → ℝ)
    (hmodels : ∀ a, ∃ (V : Set M) (q : M → ℂ), IsOpen V ∧ a ∈ V ∧
      MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) q V ∧
      (∀ x ∈ V, ¬ ∃ c : ℂ, q =ᶠ[𝓝 x] (fun _ => c)) ∧
      ∀ x ∈ V, u x = (q x).im) (a : M) :
    LocallyPathConnectedSpace (levelComponent u a) := by
  apply locallyPathConnectedSpace_component_of_pathConnected_intersections
  intro b hb U hU hbU
  obtain ⟨W, hW, hbW, hWU, hc⟩ := surface_level_pathConnected_neighbourhoods u hmodels b U hU hbU
  refine ⟨W, hW, hbW, hWU, ?_⟩
  have hba : u b = u a := hb
  simpa only [hba] using hc



/-- A global harmonic level with the constructed nonconstant local holomorphic
potentials is locally path-connected, whether or not the potential is regular. -/
theorem locallyPathConnectedSpace_surface_level
    {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ) 1 M]
    (u : M → ℝ)
    (hmodels : ∀ a, ∃ (V : Set M) (q : M → ℂ), IsOpen V ∧ a ∈ V ∧
      MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) q V ∧
      (∀ x ∈ V, ¬ ∃ c : ℂ, q =ᶠ[𝓝 x] (fun _ => c)) ∧
      ∀ x ∈ V, u x = (q x).im) (c : ℝ) :
    LocallyPathConnectedSpace {x | u x = c} := by
  apply locallyPathConnectedSpace_of_pathConnected_intersections
  intro b hb U hU hbU
  obtain ⟨V, hV, hbV, hVU, hpc⟩ :=
    surface_level_pathConnected_neighbourhoods u hmodels b U hU hbU
  refine ⟨V, hV, hbV, hVU, ?_⟩
  have hbc : u b = c := hb
  simpa only [hbc] using hpc

/-- The constructed connected harmonic level leaves are path-connected. -/
theorem isPathConnected_surface_levelComponent
    {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ) 1 M]
    (u : M → ℝ)
    (hmodels : ∀ a, ∃ (V : Set M) (q : M → ℂ), IsOpen V ∧ a ∈ V ∧
      MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) q V ∧
      (∀ x ∈ V, ¬ ∃ c : ℂ, q =ᶠ[𝓝 x] (fun _ => c)) ∧
      ∀ x ∈ V, u x = (q x).im) (a : M) :
    IsPathConnected (levelComponent u a) := by
  let : LocallyPathConnectedSpace {x | u x = u a} :=
    locallyPathConnectedSpace_surface_level u hmodels (u a)
  unfold levelComponent
  have heq := pathComponentIn_eq_connectedComponentIn_of_locallyPathConnected
    ({y : M | u y = u a}) (x := a) (show u a = u a from rfl)
  rw [← heq]
  exact isPathConnected_pathComponentIn rfl

end MCWDClassification
