module
public import MCWDClassification.OriginalBoundaryFullConnectorForest
public import MCWDClassification.JordanSphereExterior
public import MCWDClassification.BoundedJordanDomainDecomposition
public import MCWDClassification.PlanarComplementComponentSimpleConnectivity
@[expose] public section
noncomputable section
open Set Function Schoenflies Bornology
namespace MCWDClassification

/-- Attach a finite family of connected sets along an actual connected
root. The actual intersection points, rather than a nerve premise,
establish connectedness of the literal union. -/
theorem connected_root_union_attached_finite_family
    {X : Type*} [TopologicalSpace X] {ι : Type*} (s : Finset ι)
    {B : Set X} (hB : IsConnected B) (G : ι → Set X)
    (hG : ∀ i ∈ s,IsConnected (G i))
    (hBG : ∀ i ∈ s,(B ∩ G i).Nonempty) :
    IsConnected (B ∪ ⋃ i ∈ s,G i) := by
  obtain ⟨b,hb⟩ := hB.nonempty
  refine ⟨⟨b,Or.inl hb⟩,isPreconnected_of_forall b ?_⟩
  intro x hx
  rcases hx with hxB | hxU
  · exact ⟨B,subset_union_left,hb,hxB,hB.isPreconnected⟩
  · obtain ⟨i,hi,hxi⟩ := mem_iUnion₂.mp hxU
    refine ⟨B ∪ G i,?_,Or.inl hb,Or.inr hxi,(hB.union (hBG i hi) (hG i hi)).isPreconnected⟩
    exact union_subset subset_union_left (fun z hz => Or.inr (mem_iUnion₂.mpr ⟨i,hi,hz⟩))

/-- The SAME original-boundary connector forest joins every filled hole
to the closed outer side. Its total complementary barrier is connected
and unbounded; no slit-boundary Jordan or simple-connectivity premise. -/
theorem original_boundary_connector_forest_complement_connected_unbounded
    {Ω D : Set Plane} (hD : TauCeti.IsJordanCurve D) (t : Finset (Set Plane))
    (hJ : ∀ C ∈ t,TauCeti.IsJordanCurve C)
    (hcell : Ω = inside D \ ⋃ C ∈ t,C ∪ inside C)
    (F : Set Plane → Set Plane)
    (hF : ∀ C ∈ t,∃ p ∈ C,∃ q ∈ D,IsArcBetween (F C) p q) :
    IsConnected (Ωᶜ ∪ ⋃ C ∈ t,F C) ∧ ¬ IsBounded (Ωᶜ ∪ ⋃ C ∈ t,F C) := by
  have hd := jordan_curve_isSeparating hD
  let B : Set Plane := (inside D)ᶜ
  let G : Set Plane → Set Plane := fun C => F C ∪ (C ∪ inside C)
  have hBc : IsConnected B := by
    rw [show B = closure (outside D) from (closure_jordan_outside_eq_compl_inside hD).symm]
    exact hd.isConnected_outside.closure
  have hGc : ∀ C ∈ t,IsConnected (G C) := by
    intro C hCt
    obtain ⟨p,hp,q,_,ha⟩ := hF C hCt
    have hc := (jordan_curve_isSeparating (hJ C hCt)).isConnected_inside.closure
    rw [closure_jordan_inside (hJ C hCt)] at hc
    exact ha.isArc.isConnected.union ⟨p,ha.left_mem,Or.inl hp⟩ hc
  have hBG : ∀ C ∈ t,(B ∩ G C).Nonempty := by
    intro C hCt
    obtain ⟨p,_,q,hq,ha⟩ := hF C hCt
    exact ⟨q,(fun h => h.1 hq),Or.inl ha.right_mem⟩
  have heq : B ∪ ⋃ C ∈ t,G C = Ωᶜ ∪ ⋃ C ∈ t,F C := by
    rw [hcell,compl_sdiff]
    ext x
    simp only [B,G,mem_union,mem_iUnion]
    aesop
  have hc := connected_root_union_attached_finite_family t hBc G hGc hBG
  rw [heq] at hc
  refine ⟨hc,?_⟩
  intro hb
  apply hd.not_isBounded_outside
  apply hb.subset
  intro x hx
  apply Or.inl
  rw [hcell]
  intro hxΩ
  exact disjoint_left.mp disjoint_inside_outside hxΩ.1 hx

/-- The standard existing complex-plane criterion also applies to the
native Euclidean Plane via the fixed linear isometry, without changing
the domain or inserting a planar classification premise. -/
theorem plane_simply_connected_of_open_connected_unbounded_complement
    {U : Set Plane} (hU : IsOpen U) (hUc : IsConnected U)
    (hc : IsPreconnected Uᶜ) (hu : ¬ IsBounded Uᶜ) : IsSimplyConnected U := by
  let e := LeanEval.Topology.ClassificationOfSurfaces.Moise.PolygonalCircle.planeComplexEquiv
  let H : Plane ≃ₜ ℂ := e.toHomeomorph
  have hco : IsOpen (H '' U) := H.isOpenMap _ hU
  have hcc : IsConnected (H '' U) := hUc.image H H.continuous.continuousOn
  have hcomp : IsPreconnected (H '' U)ᶜ := by
    rw [← H.image_compl]
    exact hc.image H H.continuous.continuousOn
  have hunb : ¬ IsBounded (H '' U)ᶜ := by
    intro h
    rw [←H.image_compl] at h
    have hh := e.symm.isometry.lipschitzWith.isBounded_image h
    have he : e.symm '' (H '' Uᶜ) = Uᶜ := by
      change H.symm '' (H '' Uᶜ) = Uᶜ
      exact H.symm_image_image Uᶜ
    rw [he] at hh
    exact hu hh
  exact H.isSimplyConnected_image.mp
    (EremenkosConjecture.isSimplyConnected_of_unbounded_preconnected_complement hco hcc hcomp hunb)

end MCWDClassification

