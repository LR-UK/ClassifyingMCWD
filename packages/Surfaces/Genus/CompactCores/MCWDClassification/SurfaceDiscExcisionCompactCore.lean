module
public import MCWDClassification.SurfaceDiscExcisionBoundary
public import MCWDClassification.ConnectedRegionRemoval

@[expose] public section
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric
open scoped Topology Manifold
noncomputable section
namespace MCWDClassification

/-- The closure after closed-disc excision is the original closure
minus the corresponding open discs. The new circle boundaries are
retained. This proves the actual compact set used for the unbranched
covering, rather than declaring a point-punctured domain compact. -/
theorem surface_disc_excision_closure
    {N ι : Type*} [TopologicalSpace N] [ChartedSpace ℂ N]
    [T2Space N] [Finite ι]
    (Ω : Set N) (hΩ : IsOpen Ω)
    (c : ι → N) (r : ι → ℝ) (hr : ∀ i, 0 < r i)
    (ht : ∀ i, closedBall (chartAt ℂ (c i) (c i)) (r i) ⊆ (chartAt ℂ (c i)).target)
    (hinside : ∀ i, (chartAt ℂ (c i)).symm ''
      closedBall (chartAt ℂ (c i) (c i)) (r i) ⊆ Ω)
    (hdis : Pairwise (Disjoint on fun i =>
      (chartAt ℂ (c i)).symm '' closedBall (chartAt ℂ (c i) (c i)) (r i))) :
    closure (Ω \ ⋃ i, (chartAt ℂ (c i)).symm ''
      closedBall (chartAt ℂ (c i) (c i)) (r i)) =
    closure Ω \ ⋃ i, (chartAt ℂ (c i)).symm ''
      ball (chartAt ℂ (c i) (c i)) (r i) := by
  classical
  let := Fintype.ofFinite ι
  let D := fun i => (chartAt ℂ (c i)).symm ''
    ball (chartAt ℂ (c i) (c i)) (r i)
  let K := fun i => (chartAt ℂ (c i)).symm ''
    closedBall (chartAt ℂ (c i) (c i)) (r i)
  let F := Ω \ ⋃ i, K i
  let H := closure Ω \ ⋃ i, D i
  have hgeom (i : ι) := surface_chart_disc_closure_frontier (c i) (r i) (hr i) (ht i)
  have hDo (i : ι) : IsOpen (D i) := (hgeom i).1
  have hDcl (i : ι) : closure (D i) = K i := (hgeom i).2.2.1
  have hKcompact (i : ι) : IsCompact (K i) := (hDcl i) ▸ (hgeom i).2.2.2.1
  have hDK (i : ι) : D i ⊆ K i := image_mono ball_subset_closedBall
  have hHclosed : IsClosed H := isClosed_closure.sdiff (isOpen_iUnion hDo)
  change closure F = H
  apply Subset.antisymm
  · apply closure_minimal _ hHclosed
    intro z hz
    refine ⟨subset_closure hz.1, ?_⟩
    intro hzu
    obtain ⟨i, hzi⟩ := mem_iUnion.mp hzu
    exact hz.2 (mem_iUnion.mpr ⟨i, hDK i hzi⟩)
  · intro p hpH
    by_cases hpHole : p ∈ ⋃ i, K i
    · obtain ⟨i, hpi⟩ := mem_iUnion.mp hpHole
      have hpnotD : p ∉ D i := fun h => hpH.2 (mem_iUnion.mpr ⟨i, h⟩)
      have hpcircle : p ∈ (chartAt ℂ (c i)).symm ''
          sphere (chartAt ℂ (c i) (c i)) (r i) := by
        rw [← (hgeom i).2.2.2.2.1]
        refine ⟨(hDcl i).symm ▸ hpi, ?_⟩
        change p ∉ interior (D i)
        rw [(hDo i).interior_eq]
        exact hpnotD
      obtain ⟨e, hpe, _, he0, he⟩ :=
        exists_surface_chart_disc_halfplane_coordinate (c i) p (r i) (hr i) (ht i) hpcircle
      have hImage : e.IsImage (K i) {z : ℂ | 0 ≤ z.re} :=
        fun z hz => (he z hz).2.1.symm
      have hcl := hImage.compl.closure
      simp only [compl_ofPred, not_le, Complex.closure_setOfPred_re_lt] at hcl
      have hpc : p ∈ closure ((K i)ᶜ) :=
        (hcl.apply_mem_iff hpe).mp (by change (e p).re ≤ 0; rw [he0]; exact le_refl _)
      let O := ⋃ j ∈ Finset.univ.erase i, K j
      have hOc : IsCompact O := (Finset.univ.erase i).isCompact_biUnion (fun j _ => hKcompact j)
      let V := Ω \ O
      have hVo : IsOpen V := hΩ.sdiff hOc.isClosed
      have hpV : p ∈ V := by
        refine ⟨hinside i hpi, ?_⟩
        intro hpO
        obtain ⟨j, hj, hpj⟩ := mem_iUnion₂.mp hpO
        exact disjoint_left.mp (hdis (Finset.mem_erase.mp hj).1.symm) hpi hpj
      have heq : V ∩ (K i)ᶜ = F := by
        ext z
        constructor
        · rintro ⟨⟨hzΩ, hzO⟩, hzKi⟩
          refine ⟨hzΩ, ?_⟩
          intro hzu
          obtain ⟨j, hzj⟩ := mem_iUnion.mp hzu
          by_cases hji : j = i
          · exact hzKi (hji ▸ hzj)
          · exact hzO (mem_iUnion₂.mpr ⟨j, Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩, hzj⟩)
        · intro hz
          refine ⟨⟨hz.1, ?_⟩, ?_⟩
          · intro hzO
            obtain ⟨j, _, hzj⟩ := mem_iUnion₂.mp hzO
            exact hz.2 (mem_iUnion.mpr ⟨j, hzj⟩)
          · exact fun hzi => hz.2 (mem_iUnion.mpr ⟨i, hzi⟩)
      rw [← heq]
      exact hVo.inter_closure ⟨hpV, hpc⟩
    · let V := (⋃ i, K i)ᶜ
      have hVo : IsOpen V := (isClosed_iUnion_of_finite (fun i => (hKcompact i).isClosed)).isOpen_compl
      have heq : V ∩ Ω = F := by ext z; exact and_comm
      rw [← heq]
      exact hVo.inter_closure ⟨hpHole, hpH.1⟩

/-- The actual closure left after finite disjoint interior-disc
excision is compact, connected and a bordered surface. A retained
point ensures nonemptiness without making an assumption about the
number of holes. -/
theorem surface_disc_excision_compact_connected_bordered
    {N ι : Type*} [TopologicalSpace N] [ChartedSpace ℂ N]
    [T2Space N] [Finite ι]
    (Ω : Set N) (hΩ : IsOpen Ω) (hΩconn : IsConnected Ω)
    (hcompact : IsCompact (closure Ω))
    (hboundary : ∀ p ∈ frontier Ω,
      ∃ e : OpenPartialHomeomorph N ℂ, p ∈ e.source ∧
        ∀ z ∈ e.source, z ∈ Ω ↔ 0 < (e z).re)
    (c : ι → N) (r : ι → ℝ) (hr : ∀ i, 0 < r i)
    (ht : ∀ i, closedBall (chartAt ℂ (c i) (c i)) (r i) ⊆ (chartAt ℂ (c i)).target)
    (hinside : ∀ i, (chartAt ℂ (c i)).symm ''
      closedBall (chartAt ℂ (c i) (c i)) (r i) ⊆ Ω)
    (hdis : Pairwise (Disjoint on fun i =>
      (chartAt ℂ (c i)).symm '' closedBall (chartAt ℂ (c i) (c i)) (r i)))
    (a : N) (haΩ : a ∈ Ω)
    (ha : ∀ i, a ∉ (chartAt ℂ (c i)).symm ''
      closedBall (chartAt ℂ (c i) (c i)) (r i)) :
    let F := Ω \ ⋃ i, (chartAt ℂ (c i)).symm ''
      closedBall (chartAt ℂ (c i) (c i)) (r i)
    IsOpen F ∧ a ∈ F ∧ IsCompact (closure F) ∧ IsConnected (closure F) ∧
      Nonempty (ChartedSpace (EuclideanHalfSpace 2) (closure F)) := by
  classical
  let := Fintype.ofFinite ι
  let D := fun i => (chartAt ℂ (c i)).symm ''
    ball (chartAt ℂ (c i) (c i)) (r i)
  let K := fun i => (chartAt ℂ (c i)).symm ''
    closedBall (chartAt ℂ (c i) (c i)) (r i)
  let F := Ω \ ⋃ i, K i
  have hgeom (i : ι) := surface_chart_disc_closure_frontier (c i) (r i) (hr i) (ht i)
  have hDo (i : ι) : IsOpen (D i) := (hgeom i).1
  have hDcl (i : ι) : closure (D i) = K i := (hgeom i).2.2.1
  have hDK (i : ι) : D i ⊆ K i := image_mono ball_subset_closedBall
  have hfrontK (i : ι) : frontier (D i) ⊆ K i := (hDcl i) ▸ frontier_subset_closure
  have hpre : IsPreconnected (closure Ω \ ⋃ i, D i) := by
    simpa only [Finset.mem_univ, iUnion_true] using
      isPreconnected_sdiff_finite_open_regions hΩconn.isPreconnected.closure D Finset.univ
        (fun i _ => hDo i) (fun i _ => (hgeom i).2.2.2.2.2.isConnected.isPreconnected)
        (fun i _ => (hfrontK i).trans ((hinside i).trans subset_closure))
        (fun i _ j _ hij => (hdis hij).mono (hfrontK i) (hDK j))
  have hcl : closure F = closure Ω \ ⋃ i, D i :=
    surface_disc_excision_closure Ω hΩ c r hr ht hinside hdis
  obtain ⟨hFo, hFb⟩ :=
    surface_disc_excision_boundary_halfplane_coordinates Ω hΩ hboundary c r hr ht hinside hdis
  have haF : a ∈ F := by
    refine ⟨haΩ, ?_⟩
    intro hau
    obtain ⟨i, hai⟩ := mem_iUnion.mp hau
    exact ha i hai
  have hFc : IsCompact (closure F) :=
    hcompact.of_isClosed_subset isClosed_closure (closure_mono sdiff_subset)
  exact ⟨hFo, haF, hFc, ⟨⟨a, subset_closure haF⟩, hcl.symm ▸ hpre⟩,
    exists_chartedSpace_closure_of_boundary_halfplane_coordinates F hFo hFb⟩

#print axioms surface_disc_excision_closure
#print axioms surface_disc_excision_compact_connected_bordered
end MCWDClassification
