module
public import MCWDClassification.HarmonicProngedFoliations
public import MCWDClassification.SingularAnalyticFoliations
public import MCWDClassification.ProngedChartRestriction
/-! # Canonical harmonic constructions in the general topological interface

Source: source/MCWD.pdf, singular-foliation preliminaries and the uniqueness
argument after the dynamical properties theorem. The existing constructed
leaves and distance classification are retained; competing foliations
need not have harmonic local potentials.
-/
@[expose] public section
open Set Function Filter Topology AreaDeficit.Surfaces
open scoped Topology Manifold
noncomputable section
namespace MCWDClassification

theorem pathComponentIn_connectedComponentIn
    {X : Type*} [TopologicalSpace X] (A : Set X) (x : X) (hx : x ∈ A) :
    pathComponentIn (connectedComponentIn A x) x = pathComponentIn A x := by
  apply Subset.antisymm
  · exact pathComponentIn_mono (connectedComponentIn_subset A x)
  · apply (isPathConnected_pathComponentIn hx).subset_pathComponentIn (mem_pathComponentIn_self hx)
    exact (isPathConnected_pathComponentIn hx).isConnected.isPreconnected.subset_connectedComponentIn
      (mem_pathComponentIn_self hx) pathComponentIn_subset

theorem pathComponentIn_eq_of_connectedComponentIn_eq
    {X : Type*} [TopologicalSpace X] (A B : Set X) (x : X)
    (hxA : x ∈ A) (hxB : x ∈ B)
    (h : connectedComponentIn A x = connectedComponentIn B x) :
    pathComponentIn A x = pathComponentIn B x := by
  rw [← pathComponentIn_connectedComponentIn A x hxA, h,
    pathComponentIn_connectedComponentIn B x hxB]

theorem pathComponentIn_restrict_eq
    {X : Type*} [TopologicalSpace X] (A B V W : Set X) (x : X)
    (hxA : x ∈ A) (hxB : x ∈ B) (hxW : x ∈ W) (hWV : W ⊆ V)
    (h : pathComponentIn (A ∩ V) x = pathComponentIn (B ∩ V) x) :
    pathComponentIn (A ∩ W) x = pathComponentIn (B ∩ W) x := by
  have hAW : (A ∩ V) ∩ W = A ∩ W := by
    ext y
    exact ⟨fun hy => ⟨hy.1.1, hy.2⟩, fun hy => ⟨⟨hy.1, hWV hy.2⟩, hy.2⟩⟩
  have hBW : (B ∩ V) ∩ W = B ∩ W := by
    ext y
    exact ⟨fun hy => ⟨hy.1.1, hy.2⟩, fun hy => ⟨⟨hy.1, hWV hy.2⟩, hy.2⟩⟩
  rw [← hAW, ← pathComponentIn_component_inter (A ∩ V) W x ⟨hxA, hWV hxW⟩ hxW,
    h, pathComponentIn_component_inter (B ∩ V) W x ⟨hxB, hWV hxW⟩ hxW, hBW]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ) 1 M]

theorem exists_pronged_chart_for_local_harmonic_levels
    (q : M → ℂ) (V : Set M) (hV : IsOpen V)
    (hq : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) q V)
    (hqn : ∀ x ∈ V, ¬ ∃ c : ℂ, q =ᶠ[𝓝 x] (fun _ => c))
    (a : M) (haV : a ∈ V) :
    ∃ (n : ℕ) (e : OpenPartialHomeomorph M ℂ),
      0 < n ∧ a ∈ e.source ∧ e a = 0 ∧
      e.target = ProngedModels.prongDomain (2 * n) ∧ e.source ⊆ V ∧
      ∀ y ∈ e.source,
        e '' pathComponentIn ({z | (q z).im = (q y).im} ∩ e.source) y =
          ProngedModels.prongLeaf (2 * n) (e y) := by
  let u : M → ℝ := fun z => (q z).im
  have hread (z : M) (_hz : z ∈ V) : u z = (q z).im := rfl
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
  refine ⟨n, e, hn, hae, hH0, het.trans hHt,
    fun _ hz => hEV ((hes ▸ hz).1), ?_⟩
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


/-- A path-connected leaf partition with local harmonic plaques has the
pointed even-pronged charts of the manuscript. -/
def topologicalFoliationOfHarmonicLocalModels
    (P : PathConnectedLeafPartition M)
    (hmodels : ∀ a, ∃ (V : Set M) (q : M → ℂ), IsOpen V ∧ a ∈ V ∧
      MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) q V ∧
      (∀ y ∈ V, ¬ ∃ c : ℂ, q =ᶠ[𝓝 y] (fun _ => c)) ∧
      ∀ y ∈ V, pathComponentIn (P.leaf y ∩ V) y =
        pathComponentIn ({w | (q w).im = (q y).im} ∩ V) y) :
    TopologicalSingularFoliation M where
  toPathConnectedLeafPartition := P
  local_model := by
    intro a
    obtain ⟨V, q, hV, haV, hq, hqn, hlocal⟩ := hmodels a
    obtain ⟨n, e, hn, hae, he0, het, hes, hchart⟩ :=
      exists_pronged_chart_for_local_harmonic_levels q V hV hq hqn a haV
    refine ⟨2 * n, by omega, e, hae, he0, het, ?_⟩
    intro y hy
    have hrestrict := pathComponentIn_restrict_eq (P.leaf y)
      {w | (q w).im = (q y).im} V e.source y (P.point_mem y) rfl hy hes
      (hlocal y (hes hy))
    rw [hrestrict]
    exact hchart y hy

def SingularAnalyticFoliation.toTopological
    (C : SingularAnalyticFoliation M) (hpath : ∀ a, IsPathConnected (C.leaf a)) :
    TopologicalSingularFoliation M :=
  topologicalFoliationOfHarmonicLocalModels
    { leaf := C.leaf, point_mem := C.point_mem, path_connected := hpath, leaf_eq := C.leaf_eq }
    (fun a => by
      obtain ⟨V, q, hV, haV, hq, hqn, hlocal⟩ := C.local_model a
      refine ⟨V, q, hV, haV, hq, hqn, ?_⟩
      intro y hy
      exact pathComponentIn_eq_of_connectedComponentIn_eq
        (C.leaf y ∩ V) ({w | (q w).im = (q y).im} ∩ V) y
        ⟨C.point_mem y, hy⟩ ⟨rfl, hy⟩ (hlocal y hy))

theorem SingularAnalyticFoliation.toTopological_isHarmonic
    (C : SingularAnalyticFoliation M) (hpath : ∀ a, IsPathConnected (C.leaf a)) :
    (C.toTopological hpath).IsHarmonic := by
  intro a
  obtain ⟨V, q, hV, haV, hq, hqn, hlocal⟩ := C.local_model a
  refine ⟨V, q, hV, haV, hq, hqn, ?_⟩
  intro y hy
  exact pathComponentIn_eq_of_connectedComponentIn_eq
    (C.leaf y ∩ V) ({w | (q w).im = (q y).im} ∩ V) y
    ⟨C.point_mem y, hy⟩ ⟨rfl, hy⟩ (hlocal y hy)

end MCWDClassification
