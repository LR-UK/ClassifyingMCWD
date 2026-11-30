module
public import MCWDClassification.CutBoundaryComponentUniqueness
public import MCWDClassification.FiniteDisjointProperArcNetworks
@[expose] public section
noncomputable section
open Set Function Schoenflies
open scoped Topology
namespace MCWDClassification
/-- The ORIGINAL source frontier meets a finite proper-arc network in
only finitely many true endpoints. No finite-intersection premise. -/
theorem proper_arc_network_frontier_inter_finite
    (H : ℂ ≃ₜ Plane) {C K : Set ℂ} (hC : IsOpen C)
    (T : Finset (Set Plane)) (hcover : (⋃ B ∈ T,B) = H '' K)
    (hcuts : ∀ B ∈ T,∃ p q,p ≠ q ∧ IsArcBetween B p q ∧
      p ∈ H '' frontier C ∧ q ∈ H '' frontier C ∧ B \ {p,q} ⊆ H '' C) :
    (K ∩ frontier C).Finite := by
  classical
  choose p q _hpq _harc _hp _hq hint using hcuts
  have hfinite : (⋃ B : T,({H.symm (p B B.property),H.symm (q B B.property)} : Set ℂ)).Finite :=
    Set.finite_iUnion (fun _ => (finite_singleton _).insert _)
  apply hfinite.subset
  rintro x ⟨hxK,hxF⟩
  obtain ⟨B,hB,hxB⟩ := mem_iUnion₂.mp (hcover.symm ▸ mem_image_of_mem H hxK)
  have hxends : H x ∈ ({p B hB,q B hB} : Set Plane) := by
    by_contra hn
    obtain ⟨y,hy,hyx⟩ := hint B hB ⟨hxB,hn⟩
    exact (hC.frontier_eq ▸ hxF).2 (H.injective hyx ▸ hy)
  apply mem_iUnion.mpr
  refine ⟨⟨B,hB⟩,?_⟩
  rcases mem_insert_iff.mp hxends with hh | hh
  · exact mem_insert_iff.mpr (Or.inl (by rw [←hh,H.symm_apply_apply]))
  · exact mem_insert_iff.mpr (Or.inr (by rw [←mem_singleton_iff.mp hh,H.symm_apply_apply];rfl))

/-- Every original boundary point off the closed cut belongs to EXACTLY
ONE actual source-piece frontier. The occupied side is derived from the
finite-Jordan domain; no boundary partition/uniqueness premise. -/
theorem finite_cut_pieces_free_boundary_partition
    {C K : Set ℂ} (hC : IsOpen C) (hCc : IsConnected C) (hK : IsClosed K)
    (b : Finset (Set ℂ)) (hJ : ∀ A ∈ b,TauCeti.IsJordanCurve A)
    (hdis : ∀ A ∈ b,∀ D ∈ b,A ≠ D → Disjoint A D)
    (hfront : frontier C = ⋃ A ∈ b,A)
    (hpieces : (connectedComponentIn (C \ K) '' (C \ K)).Finite) :
    ∀ p ∈ frontier C \ K,∃! D : Set ℂ,
      D ∈ connectedComponentIn (C \ K) '' (C \ K) ∧ p ∈ frontier D := by
  let P := connectedComponentIn (C \ K) '' (C \ K)
  have hunion : (⋃ D ∈ P,D) = C \ K := by
    ext x
    constructor
    · intro hx
      obtain ⟨D,⟨y,hy,rfl⟩,hxD⟩ := mem_iUnion₂.mp hx
      exact connectedComponentIn_subset _ _ hxD
    · intro hx
      exact mem_iUnion₂.mpr ⟨connectedComponentIn (C \ K) x,⟨x,hx,rfl⟩,mem_connectedComponentIn hx⟩
  intro p hp
  have hpcl : p ∈ closure (C \ K) := by
    change p ∈ closure (C ∩ Kᶜ)
    rw [inter_comm]
    exact mem_closure_inter_of_open_neighborhood hK.isOpen_compl hp.2 (frontier_subset_closure hp.1)
  rw [←hunion,hpieces.closure_biUnion] at hpcl
  obtain ⟨D,hD,hpD⟩ := mem_iUnion₂.mp hpcl
  obtain ⟨x,hx,hDx⟩ := hD
  have hpFx : p ∈ frontier (connectedComponentIn (C \ K) x) := by
    rw [((hC.sdiff hK).connectedComponentIn).frontier_eq]
    refine ⟨hDx ▸ hpD,?_⟩
    intro hpU
    exact (hC.frontier_eq ▸ hp.1).2 (connectedComponentIn_subset _ _ hpU).1
  refine ⟨D,⟨⟨x,hx,hDx⟩,hDx.symm ▸ hpFx⟩,?_⟩
  rintro E ⟨⟨y,hy,hEy⟩,hpE⟩
  have hpFy : p ∈ frontier (connectedComponentIn (C \ K) y) := hEy ▸ hpE
  have heq := cut_components_eq_of_common_frontier_off_closed_cut hC hCc hK b hJ hdis hfront
    hp.1 hp.2 x y hpFx hpFy
  exact hEy.symm.trans (heq.symm.trans hDx)
end MCWDClassification
