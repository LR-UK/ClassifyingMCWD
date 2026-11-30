module
public import MCWDClassification.FiniteDiscExcisionBoundary
public import MCWDClassification.JordanDomainManifold

@[expose] public section
open Set Function Topology
noncomputable section
namespace MCWDClassification

/-- Deleting finitely many disjoint interior closed discs from an actual
compact Jordan-bordered domain gives another such domain. Its frontier is
an actual finite disjoint Jordan family, including all new hole curves. -/
theorem jordan_domain_disc_excision_properties
    {I : Type*} [Finite I] {S : Set ℂ} (hS : IsOpen S) (hSc : IsConnected S)
    (hSk : IsCompact (closure S)) (s : Finset (Set ℂ))
    (hJ : ∀ C ∈ s, TauCeti.IsJordanCurve C)
    (hJD : ∀ C ∈ s, ∀ D ∈ s, C ≠ D → Disjoint C D)
    (hSf : frontier S = ⋃ C ∈ s, C) (O : I → Set ℂ)
    (hO : ∀ i, IsOpen (O i)) (hOS : ∀ i, closure (O i) ⊆ S)
    (hDisc : ∀ i, IsClosedTopologicalDisc (closure (O i)))
    (hreg : ∀ i, interior (closure (O i)) = O i)
    (hJF : ∀ i, TauCeti.IsJordanCurve (frontier (O i)))
    (hdis : Pairwise (fun i j => Disjoint (closure (O i)) (closure (O j)))) :
    let R := S \ ⋃ i, closure (O i)
    IsOpen R ∧ IsConnected R ∧ IsCompact (closure R) ∧
      ∃ t : Finset (Set ℂ), frontier R = ⋃ C ∈ t, C ∧
        (∀ C ∈ t, TauCeti.IsJordanCurve C) ∧
        ∀ C ∈ t, ∀ D ∈ t, C ≠ D → Disjoint C D := by
  classical
  let := Fintype.ofFinite I
  obtain ⟨hRo, hRc⟩ := isConnected_sdiff_finite_closed_topological_discs
    hS hSc (fun i => closure (O i)) hDisc hOS hdis
  obtain ⟨hRcl, hRf⟩ := finite_disc_excision_closure_frontier hS O hO hOS hreg hdis
  have hRk : IsCompact (closure (S \ ⋃ i, closure (O i))) := by
    rw [hRcl]
    exact hSk.diff (isOpen_iUnion hO)
  let t := s ∪ Finset.univ.image (fun i : I => frontier (O i))
  have hOldNew (C : Set ℂ) (hCs : C ∈ s) (i : I) : Disjoint C (frontier (O i)) := by
    apply disjoint_left.mpr
    intro z hzC hzi
    have hzSf : z ∈ frontier S := hSf.symm ▸ mem_iUnion₂.mpr ⟨C, hCs, hzC⟩
    rw [hS.frontier_eq] at hzSf
    exact hzSf.2 (hOS i (frontier_subset_closure hzi))
  have htJ : ∀ C ∈ t, TauCeti.IsJordanCurve C := by
    intro C hCt
    rcases Finset.mem_union.mp hCt with hCs | hCi
    · exact hJ C hCs
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hCi
      exact hJF i
  have htD : ∀ C ∈ t, ∀ D ∈ t, C ≠ D → Disjoint C D := by
    intro C hCt D hDt hCD
    rcases Finset.mem_union.mp hCt with hCs | hCi
    · rcases Finset.mem_union.mp hDt with hDs | hDi
      · exact hJD C hCs D hDs hCD
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hDi
        exact hOldNew C hCs i
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hCi
      rcases Finset.mem_union.mp hDt with hDs | hDi
      · exact (hOldNew D hDs i).symm
      · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hDi
        exact (hdis (fun hij => hCD (congrArg (fun k => frontier (O k)) hij))).mono
          frontier_subset_closure frontier_subset_closure
  have htU : (⋃ C ∈ t, C) = frontier S ∪ ⋃ i, frontier (O i) := by
    rw [hSf]
    ext z
    constructor
    · intro hz
      obtain ⟨C, hCt, hzC⟩ := mem_iUnion₂.mp hz
      rcases Finset.mem_union.mp hCt with hCs | hCi
      · exact Or.inl (mem_iUnion₂.mpr ⟨C, hCs, hzC⟩)
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hCi
        exact Or.inr (mem_iUnion.mpr ⟨i, hzC⟩)
    · intro hz
      rcases hz with hz | hz
      · obtain ⟨C, hCs, hzC⟩ := mem_iUnion₂.mp hz
        exact mem_iUnion₂.mpr ⟨C, Finset.mem_union_left _ hCs, hzC⟩
      · obtain ⟨i, hzi⟩ := mem_iUnion.mp hz
        exact mem_iUnion₂.mpr ⟨frontier (O i), Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩), hzi⟩
  exact ⟨hRo, hRc, hRk, t, hRf.trans htU.symm, htJ, htD⟩

/-- The actual excised compact core therefore has a finite geometric
triangulation. The domain, new boundaries and manifold charts are all
constructed from the original Jordan domain and interior disc family. -/
theorem exists_finite_geometric_complex_after_disc_excision
    {I : Type*} [Finite I] {S : Set ℂ} (hS : IsOpen S) (hSc : IsConnected S)
    (hSk : IsCompact (closure S)) (s : Finset (Set ℂ))
    (hJ : ∀ C ∈ s, TauCeti.IsJordanCurve C)
    (hJD : ∀ C ∈ s, ∀ D ∈ s, C ≠ D → Disjoint C D)
    (hSf : frontier S = ⋃ C ∈ s, C) (O : I → Set ℂ)
    (hO : ∀ i, IsOpen (O i)) (hOS : ∀ i, closure (O i) ⊆ S)
    (hDisc : ∀ i, IsClosedTopologicalDisc (closure (O i)))
    (hreg : ∀ i, interior (closure (O i)) = O i)
    (hJF : ∀ i, TauCeti.IsJordanCurve (frontier (O i)))
    (hdis : Pairwise (fun i j => Disjoint (closure (O i)) (closure (O j)))) :
    ∃ (W : Type) (_ : Fintype W) (K : Geometry.SimplicialComplex ℝ (W → ℝ)),
      K.faces.Finite ∧ (∀ t ∈ K.faces, t.card ≤ 3) ∧
      Nonempty (K.space ≃ₜ ↥(closure (S \ ⋃ i, closure (O i)))) := by
  obtain ⟨hRo, hRc, hRk, t, htF, htJ, htD⟩ :=
    jordan_domain_disc_excision_properties hS hSc hSk s hJ hJD hSf O hO hOS hDisc hreg hJF hdis
  exact exists_finite_geometric_complex_of_jordan_closure hRo hRc hRk t htJ htD htF

end MCWDClassification