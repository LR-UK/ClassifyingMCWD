module
public import MCWDClassification.ProngedChartRestriction
public import MCWDClassification.ProngedRegularCharts
public import MCWDClassification.RegularFoliationRefinement
public import MCWDClassification.ProngedHeightContinuation
public import Mathlib.Topology.Algebra.Module.LocallyConvex
/-! # Refinements of topological singular foliations

Source: source/MCWD.pdf, uniqueness after the dynamical-foliation theorem,
and the author's explicit local separation/path-continuation argument.
Regular local plaques agree first. A continuous transverse height then
continues the containing leaf through the zero level in each pronged chart.
No harmonicity hypothesis is imposed on either competing foliation.
-/
@[expose] public section
open Set Filter
open scoped Topology
noncomputable section
namespace MCWDClassification

theorem TopologicalSingularFoliation.regular_chart_inside_pronged
    {M : Type*} [TopologicalSpace M]
    (C : TopologicalSingularFoliation M) (e : OpenPartialHomeomorph M ℂ)
    (m : ℕ) (hm : 0 < m) (het : e.target = ProngedModels.prongDomain m)
    (hmodel : ∀ y ∈ e.source,
      e '' pathComponentIn (C.leaf y ∩ e.source) y = ProngedModels.prongLeaf m (e y))
    (b : M) (hb : b ∈ e.source)
    (hh : ProngedModels.quotientHeight ((e b) ^ m) ≠ 0) :
    ∃ k : OpenPartialHomeomorph M ℂ,
      b ∈ k.source ∧ k b = 0 ∧ k.target = ProngedModels.modelSquare ∧
      k.source ⊆ e.source ∧
      ∀ y ∈ k.source,
        k '' pathComponentIn (C.leaf y ∩ k.source) y =
          ProngedModels.modelSquare ∩ {w | w.im = (k y).im} := by
  have heb : e b ∈ ProngedModels.prongDomain m := het ▸ e.map_source hb
  obtain ⟨H, hbH, hH0, hHt, hHs, hHmodel⟩ :=
    ProngedModels.exists_regular_pronged_chart hm heb hh
  let k := e.trans H
  have hks : k.source = e.source ∩ e ⁻¹' H.source := rfl
  have hkt : k.target = H.target := by
    change (e.trans H).target = H.target
    rw [OpenPartialHomeomorph.trans_target]
    apply inter_eq_left.mpr
    intro z hz
    change H.symm z ∈ e.target
    rw [het]
    exact hHs (H.map_target hz)
  refine ⟨k, ⟨hb, hbH⟩, hH0, hkt.trans hHt, fun _ hz => hz.1, ?_⟩
  intro y hy
  have hset : C.leaf y ∩ k.source =
      (C.leaf y ∩ e.source) ∩ e ⁻¹' H.source := by
    rw [hks]
    ext x
    simp only [mem_inter_iff, and_assoc]
  have himage (P : Set M) : k '' P = H '' (e '' P) := by
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨e x, ⟨x, hx, rfl⟩, rfl⟩
    · rintro ⟨v, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨x, hx, rfl⟩
  rw [himage, hset,
    chart_image_restricted_pathComponentIn e (C.leaf y) H.source y
      (C.point_mem y) hy.1 hy.2, hmodel y hy.1]
  have hey : e y ∈ ProngedModels.prongDomain m := het ▸ e.map_source hy.1
  have hrestrict := pathComponentIn_component_inter
    (ProngedModels.rawProngLevel m (e y)) H.source (e y)
    (ProngedModels.oneProngRelated_refl hey) hy.2
  rw [show ProngedModels.prongLeaf m (e y) =
    pathComponentIn (ProngedModels.rawProngLevel m (e y)) (e y) from rfl, hrestrict]
  exact hHmodel (e y) hy.2


/-- Continue a leaf of the containing foliation through a pronged chart,
using the regular comparison away from height zero. -/
theorem TopologicalSingularFoliation.pronged_local_eq_of_refinement
    {M : Type*} [TopologicalSpace M] [LocallyPathConnectedSpace M]
    (C D : TopologicalSingularFoliation M)
    (hrefine : ∀ x, C.leaf x ⊆ D.leaf x)
    (a : M) (m : ℕ) (hm : 0 < m) (e : OpenPartialHomeomorph M ℂ)
    (ha : a ∈ e.source) (he0 : e a = 0)
    (het : e.target = ProngedModels.prongDomain m)
    (hmodel : ∀ y ∈ e.source,
      e '' pathComponentIn (C.leaf y ∩ e.source) y = ProngedModels.prongLeaf m (e y)) :
    pathComponentIn (C.leaf a ∩ e.source) a =
      pathComponentIn (D.leaf a ∩ e.source) a := by
  let : LocallyPathConnectedSpace unitInterval :=
    (convex_Icc (0 : ℝ) 1).locallyPathConnectedSpace
  apply Subset.antisymm
  · exact pathComponentIn_mono (inter_subset_inter_left e.source (hrefine a))
  · intro w hw
    obtain ⟨γ, hγ⟩ := hw
    let h : unitInterval → ℝ := fun t =>
      ProngedModels.quotientHeight ((e (γ t)) ^ m)
    have hEγ : Continuous (fun t : unitInterval => e (γ t)) :=
      e.continuousOn.comp_continuous γ.continuous (fun t => (hγ t).2)
    have hcont : Continuous h := ProngedModels.continuous_quotientHeight.comp (hEγ.pow m)
    have h0 : h 0 = 0 := by
      change ProngedModels.quotientHeight ((e (γ 0)) ^ m) = 0
      rw [γ.source, he0, zero_pow (Nat.ne_of_gt hm)]
      simp [ProngedModels.quotientHeight]
    have hlocal : ∀ t, h t ≠ 0 → ∀ᶠ s in 𝓝 t, h s = h t := by
      intro t ht
      obtain ⟨k, htk, hk0, hkt, hke, hkmodel⟩ :=
        C.regular_chart_inside_pronged e m hm het hmodel (γ t) (hγ t).2 ht
      have heq := C.regular_local_eq_of_refinement D hrefine (γ t) k htk hkt hkmodel
      have hW : γ ⁻¹' k.source ∈ 𝓝 t :=
        (k.open_source.preimage γ.continuous).mem_nhds htk
      filter_upwards [pathComponentIn_mem_nhds hW] with s hs
      obtain ⟨δ, hδ⟩ := hs
      have hsD : γ s ∈ pathComponentIn (D.leaf (γ t) ∩ k.source) (γ t) := by
        refine ⟨δ.map γ.continuous, ?_⟩
        intro r
        refine ⟨?_, hδ r⟩
        rw [← D.leaf_eq a (γ t) (hγ t).1]
        exact (hγ (δ r)).1
      rw [← heq] at hsD
      have hsE : e (γ s) ∈
          e '' pathComponentIn (C.leaf (γ t) ∩ e.source) (γ t) := by
        refine ⟨γ s, ?_, rfl⟩
        have hsub : C.leaf (γ t) ∩ k.source ⊆ C.leaf (γ t) ∩ e.source :=
          fun _ hz => ⟨hz.1, hke hz.2⟩
        exact pathComponentIn_mono hsub hsD
      rw [hmodel (γ t) (hγ t).2] at hsE
      have hsRaw : e (γ s) ∈ ProngedModels.rawProngLevel m (e (γ t)) :=
        pathComponentIn_subset hsE
      rw [ProngedModels.rawProngLevel_eq_height m (het ▸ e.map_source (hγ t).2)] at hsRaw
      exact hsRaw.2
    have hzero := continuous_height_eq_zero_of_locally_constant_off_zero h hcont 0 h0 hlocal
    have hraw : ∀ t, e (γ t) ∈ ProngedModels.rawProngLevel m (e a) := by
      intro t
      rw [ProngedModels.rawProngLevel_eq_height m (het ▸ e.map_source ha)]
      refine ⟨het ▸ e.map_source (hγ t).2, ?_⟩
      calc
        ProngedModels.quotientHeight ((e (γ t)) ^ m) = 0 := hzero t
        _ = ProngedModels.quotientHeight ((e a) ^ m) := by
          rw [he0, zero_pow (Nat.ne_of_gt hm)]
          simp [ProngedModels.quotientHeight]
    have hp : e w ∈ ProngedModels.prongLeaf m (e a) := by
      refine ⟨γ.map' (e.continuousOn.mono (range_subset_iff.mpr fun t => (hγ t).2)), ?_⟩
      exact hraw
    rw [← hmodel a ha] at hp
    obtain ⟨v, hv, hvw⟩ := hp
    have hwE : w ∈ e.source := by simpa only [γ.target] using (hγ 1).2
    have hvw' : v = w := e.injOn (pathComponentIn_subset hv).2 hwE hvw
    simpa only [hvw'] using hv

/-- The author's local-agreement and path-continuation argument:
a refinement of topological singular foliations is equality. -/
theorem TopologicalSingularFoliation.leaf_eq_of_refinement
    {M : Type*} [TopologicalSpace M] [LocallyPathConnectedSpace M]
    (C D : TopologicalSingularFoliation M)
    (hrefine : ∀ x, C.leaf x ⊆ D.leaf x) :
    ∀ a, C.leaf a = D.leaf a := by
  apply C.toPathConnectedLeafPartition.leaf_eq_of_local_path_plaques_along_paths
    D.toPathConnectedLeafPartition hrefine
  intro a
  obtain ⟨m, hm, e, ha, he0, het, hmodel⟩ := C.local_model a
  exact ⟨e.source, e.open_source, ha,
    C.pronged_local_eq_of_refinement D hrefine a m hm e ha he0 het hmodel⟩

end MCWDClassification
