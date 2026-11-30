module
public import MCWDClassification.SurfaceChartDiscHalfPlaneCoordinate
public import MCWDClassification.AmbientHalfPlaneClosureCharts

@[expose] public section
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric
open scoped Topology Manifold
noncomputable section
namespace MCWDClassification

/-- Removing finitely many pairwise disjoint closed round chart discs
from the interior of a surface domain leaves the actual open excision
domain with boundary half-plane coordinates. Both the original
boundary and every new inner circle are handled by actual local
coordinates, without assuming a bordered-surface structure. -/
theorem surface_disc_excision_boundary_halfplane_coordinates
    {N ι : Type*} [TopologicalSpace N] [ChartedSpace ℂ N]
    [T2Space N] [Finite ι]
    (Ω : Set N) (hΩ : IsOpen Ω)
    (hboundary : ∀ p ∈ frontier Ω,
      ∃ e : OpenPartialHomeomorph N ℂ, p ∈ e.source ∧
        ∀ z ∈ e.source, z ∈ Ω ↔ 0 < (e z).re)
    (c : ι → N) (r : ι → ℝ) (hr : ∀ i, 0 < r i)
    (ht : ∀ i, closedBall (chartAt ℂ (c i) (c i)) (r i) ⊆ (chartAt ℂ (c i)).target)
    (hinside : ∀ i, (chartAt ℂ (c i)).symm ''
      closedBall (chartAt ℂ (c i) (c i)) (r i) ⊆ Ω)
    (hdis : Pairwise (Disjoint on fun i =>
      (chartAt ℂ (c i)).symm '' closedBall (chartAt ℂ (c i) (c i)) (r i))) :
    let K := fun i => (chartAt ℂ (c i)).symm ''
      closedBall (chartAt ℂ (c i) (c i)) (r i)
    let F := Ω \ ⋃ i, K i
    IsOpen F ∧ ∀ p ∈ frontier F,
      ∃ e : OpenPartialHomeomorph N ℂ, p ∈ e.source ∧
        ∀ z ∈ e.source, z ∈ F ↔ 0 < (e z).re := by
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
  have hKcompact (i : ι) : IsCompact (K i) :=
    (hDcl i) ▸ (hgeom i).2.2.2.1
  have hKclosed (i : ι) : IsClosed (K i) := (hKcompact i).isClosed
  have hFopen : IsOpen F := hΩ.sdiff (isClosed_iUnion_of_finite hKclosed)
  change IsOpen F ∧ ∀ p ∈ frontier F, ∃ e : OpenPartialHomeomorph N ℂ,
    p ∈ e.source ∧ ∀ z ∈ e.source, z ∈ F ↔ 0 < (e z).re
  refine ⟨hFopen, ?_⟩
  intro p hp
  have hpclΩ : p ∈ closure Ω := closure_mono sdiff_subset hp.1
  have hpnotF : p ∉ F := fun h => hp.2 (hFopen.interior_eq.symm ▸ h)
  by_cases hpΩ : p ∈ Ω
  · have hphole : p ∈ ⋃ i, K i := by
      by_contra hn
      exact hpnotF ⟨hpΩ, hn⟩
    obtain ⟨i, hpi⟩ := mem_iUnion.mp hphole
    have hpnotD : p ∉ D i := by
      intro hpD
      obtain ⟨z, hzD, hzF⟩ := mem_closure_iff_nhds.mp hp.1 (D i) ((hDo i).mem_nhds hpD)
      exact hzF.2 (mem_iUnion.mpr ⟨i, image_mono ball_subset_closedBall hzD⟩)
    have hpcircle : p ∈ (chartAt ℂ (c i)).symm ''
        sphere (chartAt ℂ (c i) (c i)) (r i) := by
      rw [← (hgeom i).2.2.2.2.1]
      refine ⟨(hDcl i).symm ▸ hpi, ?_⟩
      rw [(hDo i).interior_eq]
      exact hpnotD
    obtain ⟨e, hpe, _, _, he⟩ :=
      exists_surface_chart_disc_halfplane_coordinate (c i) p (r i) (hr i) (ht i) hpcircle
    let O := ⋃ j ∈ Finset.univ.erase i, K j
    have hOc : IsCompact O := (Finset.univ.erase i).isCompact_biUnion (fun j _ => hKcompact j)
    let V := Ω \ O
    have hVo : IsOpen V := hΩ.sdiff hOc.isClosed
    have hpV : p ∈ V := by
      refine ⟨hpΩ, ?_⟩
      intro hpO
      obtain ⟨j, hj, hpj⟩ := mem_iUnion₂.mp hpO
      exact disjoint_left.mp (hdis (Finset.mem_erase.mp hj).1.symm) hpi hpj
    let d := e.trans (Homeomorph.neg ℂ).toOpenPartialHomeomorph
    let q := d.restrOpen V hVo
    refine ⟨q, ⟨⟨hpe, mem_univ _⟩, hpV⟩, ?_⟩
    intro z hz
    have hzΩ : z ∈ Ω := hz.2.1
    have hzO : z ∉ O := hz.2.2
    have hFiff : z ∈ F ↔ z ∉ K i := by
      constructor
      · intro hzF hzKi
        exact hzF.2 (mem_iUnion.mpr ⟨i, hzKi⟩)
      · intro hznot
        refine ⟨hzΩ, ?_⟩
        intro hzu
        obtain ⟨j, hzj⟩ := mem_iUnion.mp hzu
        by_cases hji : j = i
        · exact hznot (hji ▸ hzj)
        · exact hzO (mem_iUnion₂.mpr ⟨j, Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩, hzj⟩)
    change z ∈ F ↔ 0 < (-e z).re
    rw [hFiff, (he z hz.1.1).2.1]
    simp only [not_le, Complex.neg_re, neg_pos]
  · have hpf : p ∈ frontier Ω := ⟨hpclΩ, by simpa only [hΩ.interior_eq] using hpΩ⟩
    obtain ⟨e, hpe, he⟩ := hboundary p hpf
    let V := (⋃ i, K i)ᶜ
    have hVo : IsOpen V := (isClosed_iUnion_of_finite hKclosed).isOpen_compl
    have hpV : p ∈ V := by
      intro hpu
      obtain ⟨i, hpi⟩ := mem_iUnion.mp hpu
      exact hpΩ (hinside i hpi)
    let q := e.restrOpen V hVo
    refine ⟨q, ⟨hpe, hpV⟩, ?_⟩
    intro z hz
    exact (and_iff_left hz.2).trans (he z hz.1)

#print axioms surface_disc_excision_boundary_halfplane_coordinates
end MCWDClassification
