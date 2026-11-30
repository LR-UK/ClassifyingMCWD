module
public import MCWDClassification.SurfaceLevelPathConnectedness
public import MCWDClassification.ProngedPowerCharts
public import MCWDClassification.ConnectedHolomorphicCharts

/-! # Constructed harmonic foliations as topological singular foliations

Source: source/MCWD.pdf, Sections 2 and 4. The existing connected harmonic
level leaves are retained. Their path-connectedness and pointed pronged
charts discharge the new topological definition without narrowing the
class of competing foliations in the uniqueness statements.
-/
@[expose] public section
open Set Function Filter Topology AreaDeficit.Surfaces
open scoped Topology Manifold
noncomputable section
namespace MCWDClassification

theorem local_path_component_levelComponent
    {X Y : Type*} [TopologicalSpace X] (u : X → Y) (V : Set X) (x : X) (hx : x ∈ V) :
    pathComponentIn (levelComponent u x ∩ V) x =
      pathComponentIn ({y | u y = u x} ∩ V) x := by
  apply Subset.antisymm
  · exact pathComponentIn_mono (inter_subset_inter_left V (levelComponent_subset u x))
  · apply (isPathConnected_pathComponentIn (show x ∈ {y | u y = u x} ∩ V from
      ⟨rfl, hx⟩)).subset_pathComponentIn (mem_pathComponentIn_self ⟨rfl, hx⟩)
    intro y hy
    refine ⟨?_, (pathComponentIn_subset hy).2⟩
    exact (isPathConnected_pathComponentIn (show x ∈ {y | u y = u x} ∩ V from
      ⟨rfl, hx⟩)).isConnected.isPreconnected.subset_connectedComponentIn
      (mem_pathComponentIn_self ⟨rfl, hx⟩) (pathComponentIn_subset.trans inter_subset_left) hy

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
  [IsManifold 𝓘(ℂ) 1 M]

theorem exists_pronged_chart_for_surface_levels
    (u : M → ℝ)
    (hmodels : ∀ a, ∃ (V : Set M) (q : M → ℂ), IsOpen V ∧ a ∈ V ∧
      MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) q V ∧
      (∀ x ∈ V, ¬ ∃ c : ℂ, q =ᶠ[𝓝 x] (fun _ => c)) ∧
      ∀ x ∈ V, u x = (q x).im) (a : M) :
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
  have hcoord (z : M) (hz : z ∈ E.source) :
      u z = ((q ∘ E.symm) (E z)).im := by
    simpa only [comp_apply, E.left_inv hz] using hread z (hEV hz)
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
      rw [← hcoord w hwE, ← hcoord y hyE]
      exact hwu
    · rintro ⟨hzf, hzH⟩
      have hzE : z ∈ E.target := hHs hzH
      have hzs := E.map_target hzE
      have hzsS : E.symm z ∈ e.source := by
        rw [hes]
        exact ⟨hzs, by simpa only [mem_preimage, E.right_inv hzE] using hzH⟩
      refine ⟨E.symm z, ⟨?_, hzsS⟩, E.right_inv hzE⟩
      change u (E.symm z) = u y
      rw [hcoord _ hzs, hcoord y hyE, E.right_inv hzE]
      exact hzf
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

/-- The same connected harmonic level leaves now satisfy the general
topological singular-foliation definition, with pointed pronged charts. -/
def topologicalLevelComponentFoliation
    (u : M → ℝ)
    (hmodels : ∀ a, ∃ (V : Set M) (q : M → ℂ), IsOpen V ∧ a ∈ V ∧
      MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) q V ∧
      (∀ x ∈ V, ¬ ∃ c : ℂ, q =ᶠ[𝓝 x] (fun _ => c)) ∧
      ∀ x ∈ V, u x = (q x).im) :
    TopologicalSingularFoliation M where
  leaf := levelComponent u
  point_mem := mem_levelComponent u
  path_connected := isPathConnected_surface_levelComponent u hmodels
  leaf_eq := fun _ _ h => levelComponent_eq_of_mem u h
  local_model := by
    intro a
    obtain ⟨n, e, hn, hae, he0, het, hplaque⟩ :=
      exists_pronged_chart_for_surface_levels u hmodels a
    refine ⟨2 * n, by omega, e, hae, he0, het, ?_⟩
    intro y hy
    rw [local_path_component_levelComponent u e.source y hy]
    exact hplaque y hy


/-- The existing covering potential supplies the local models for the
general topological foliation, with exactly the same level leaves. -/
theorem exists_topological_foliation_of_cover_imaginary_descent
    {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ) 1 M]
    (p : DiscCover M) (h : unitDisc → ℂ)
    (hh : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) h)
    (hn : ¬ ∃ c : ℂ, ∀ x, h x = c)
    (u : M → ℝ) (hu : ∀ x, u (p.projection x) = (h x).im) :
    ∃ C : TopologicalSingularFoliation M, ∀ x, C.leaf x = levelComponent u x := by
  exact ⟨topologicalLevelComponentFoliation u
    (exists_local_holomorphic_level_model_germs p h hh hn u hu), fun _ => rfl⟩


/-- Harmonicity is a separate local property of a topological foliation.
Nonconstant holomorphic potentials describe its local harmonic levels. -/
def TopologicalSingularFoliation.IsHarmonic
    {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    (C : TopologicalSingularFoliation M) : Prop :=
  ∀ x, ∃ (V : Set M) (q : M → ℂ), IsOpen V ∧ x ∈ V ∧
    MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) q V ∧
    (∀ y ∈ V, ¬ ∃ c : ℂ, q =ᶠ[𝓝 y] (fun _ => c)) ∧
    ∀ y ∈ V, pathComponentIn (C.leaf y ∩ V) y =
      pathComponentIn ({w | (q w).im = (q y).im} ∩ V) y

theorem topologicalLevelComponentFoliation_isHarmonic
    {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ) 1 M]
    (u : M → ℝ)
    (hmodels : ∀ a, ∃ (V : Set M) (q : M → ℂ), IsOpen V ∧ a ∈ V ∧
      MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) q V ∧
      (∀ x ∈ V, ¬ ∃ c : ℂ, q =ᶠ[𝓝 x] (fun _ => c)) ∧
      ∀ x ∈ V, u x = (q x).im) :
    (topologicalLevelComponentFoliation u hmodels).IsHarmonic := by
  intro a
  obtain ⟨V, q, hV, haV, hq, hqn, hread⟩ := hmodels a
  refine ⟨V, q, hV, haV, hq, hqn, ?_⟩
  intro y hy
  change pathComponentIn (levelComponent u y ∩ V) y = _
  rw [local_path_component_levelComponent u V y hy]
  apply congrArg (fun S => pathComponentIn S y)
  ext w
  constructor
  · rintro ⟨hwy, hw⟩
    exact ⟨by simpa only [mem_ofPred_eq, hread w hw, hread y hy] using hwy, hw⟩
  · rintro ⟨hwy, hw⟩
    exact ⟨by simpa only [mem_ofPred_eq, hread w hw, hread y hy] using hwy, hw⟩


end MCWDClassification
