module
public import MCWDClassification.ProperJordanSubsetNonseparation
public import MCWDClassification.CompactFrontierSeparation
public import ComplexApproximation.Topology.Nonseparation

@[expose] public section
open Set Function Topology
noncomputable section
namespace MCWDClassification

/-- An open set avoiding a finite disjoint Jordan family, with frontier
contained in that family, has whole boundary curves: a family member
meeting its frontier is contained in the frontier. Non-separation of a
proper Jordan subset rules out a partial boundary curve. -/
theorem jordan_curve_subset_frontier_of_finite_family
    (s : Finset (Set ℂ)) (hJ : ∀ C ∈ s, TauCeti.IsJordanCurve C)
    (hdis : ∀ C ∈ s, ∀ D ∈ s, C ≠ D → Disjoint C D)
    {A : Set ℂ} (hAo : IsOpen A) (havoid : A ⊆ (⋃ C ∈ s, C)ᶜ)
    (hfront : frontier A ⊆ ⋃ C ∈ s, C) {C : Set ℂ} (hCs : C ∈ s)
    (hmeet : (C ∩ frontier A).Nonempty) : C ⊆ frontier A := by
  classical
  by_contra hnot
  obtain ⟨b, hbC, hbF⟩ := not_subset.mp hnot
  obtain ⟨p, hpC, hpF⟩ := hmeet
  let O : Set ℂ := ⋃ D ∈ s.erase C, D
  have hOc : IsClosed O := isClosed_biUnion_finset
    (fun D hDs => (hJ D (Finset.mem_erase.mp hDs).2).isClosed)
  have hCO : Disjoint C O := by
    apply Set.disjoint_left.mpr
    intro z hzC hzO
    obtain ⟨D, hDs, hzD⟩ := mem_iUnion₂.mp hzO
    exact Set.disjoint_left.mp (hdis C hCs D (Finset.mem_erase.mp hDs).2
      (Finset.mem_erase.mp hDs).1.symm) hzC hzD
  have hpO : p ∈ Oᶜ := Set.disjoint_left.mp hCO hpC
  let R : Set ℂ := connectedComponentIn Oᶜ p
  have hRo : IsOpen R := hOc.isOpen_compl.connectedComponentIn
  have hRc : IsConnected R := isConnected_connectedComponentIn_iff.mpr hpO
  have hpR : p ∈ R := mem_connectedComponentIn hpO
  have hCR : C ⊆ R := (hJ C hCs).isConnected.isPreconnected.subset_connectedComponentIn
    hpC (fun z hz => Set.disjoint_left.mp hCO hz)
  obtain ⟨a, haR, haA⟩ := mem_closure_iff.mp hpF.1 R hRo hpR
  have hFRC : frontier A ∩ R ⊆ C := by
    intro z hz
    obtain ⟨D, hDs, hzD⟩ := mem_iUnion₂.mp (hfront hz.1)
    by_cases hDC : D = C
    · exact hDC ▸ hzD
    · have hzO : z ∈ O := mem_iUnion₂.mpr ⟨D, Finset.mem_erase.mpr ⟨hDC, hDs⟩, hzD⟩
      exact False.elim (connectedComponentIn_subset Oᶜ p hz.2 hzO)
  let T : Set ℂ := C ∩ frontier A
  have hTc : IsCompact T := (hJ C hCs).isCompact.inter_right isClosed_frontier
  have hTne : T ≠ C := by
    intro heq
    have hbT : b ∈ T := heq.symm ▸ hbC
    exact hbF hbT.2
  have hTfull : IsConnected Tᶜ := isConnected_compl_proper_jordan_subset
    (hJ C hCs) inter_subset_left hTne
  have hTR : T ⊆ R := inter_subset_left.trans hCR
  have hdiff := (ComplexApproximation.isConnected_compl_iff_domain_diff
    T R hTc hRo hRc hTR).mp hTfull
  have hDF : R \ T ⊆ (frontier A)ᶜ := by
    intro z hz hzF
    exact hz.2 ⟨hFRC ⟨hzF, hz.1⟩, hzF⟩
  have haD : a ∈ R \ T := ⟨haR, fun haT => haT.2.2 (hAo.interior_eq.symm ▸ haA)⟩
  have hDA : R \ T ⊆ A :=
    (hdiff.isPreconnected.subset_connectedComponentIn haD hDF).trans
      ((connectedComponentIn_compl_frontier_subset_interior A
        (hAo.interior_eq.symm ▸ haA)).trans interior_subset)
  have hbD : b ∈ R \ T := ⟨hCR hbC, fun hbT => hbF hbT.2⟩
  exact havoid (hDA hbD) (mem_iUnion₂.mpr ⟨C, hCs, hbC⟩)

/-- The frontier is exactly a subfamily of the prescribed finite disjoint
Jordan curves; no replacement family or additional boundary arc is used. -/
theorem exists_frontier_subfamily_of_finite_jordan_family
    (s : Finset (Set ℂ)) (hJ : ∀ C ∈ s, TauCeti.IsJordanCurve C)
    (hdis : ∀ C ∈ s, ∀ D ∈ s, C ≠ D → Disjoint C D)
    {A : Set ℂ} (hAo : IsOpen A) (havoid : A ⊆ (⋃ C ∈ s, C)ᶜ)
    (hfront : frontier A ⊆ ⋃ C ∈ s, C) :
    ∃ t : Finset (Set ℂ), t ⊆ s ∧ frontier A = ⋃ C ∈ t, C := by
  classical
  let t := s.filter (fun C => C ⊆ frontier A)
  refine ⟨t, Finset.filter_subset _ _, Subset.antisymm ?_ ?_⟩
  · intro z hz
    obtain ⟨C, hCs, hzC⟩ := mem_iUnion₂.mp (hfront hz)
    have hCF := jordan_curve_subset_frontier_of_finite_family s hJ hdis hAo havoid hfront
      hCs ⟨z, hzC, hz⟩
    exact mem_iUnion₂.mpr ⟨C, Finset.mem_filter.mpr ⟨hCs, hCF⟩, hzC⟩
  · intro z hz
    obtain ⟨C, hCt, hzC⟩ := mem_iUnion₂.mp hz
    exact (Finset.mem_filter.mp hCt).2 hzC

end MCWDClassification
