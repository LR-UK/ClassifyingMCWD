module
public import MCWDClassification.DistinctJordanCrosscutVertexData
public import Schoenflies.FreshDenseSelection
public import MCWDClassification.JordanSeparationBridge
@[expose] public section
noncomputable section
open Set Filter Function Schoenflies
open scoped Topology
namespace MCWDClassification

/-- Actual boundary support after deleting a closed previous cut set. -/
theorem frontier_sdiff_subset_original_or_obstacle
    {Ω O : Set Plane} (hΩ : IsOpen Ω) (hO : IsClosed O) :
    frontier (Ω \ O) ⊆ frontier Ω ∪ O := by
  intro z hz
  by_cases hzO : z ∈ O
  · exact Or.inr hzO
  · left
    have hzcl : z ∈ closure Ω := closure_mono sdiff_subset hz.1
    have hznot : z ∉ Ω := by
      intro hzΩ
      exact hz.2 ((hΩ.sdiff hO).interior_eq.symm ▸ ⟨hzΩ,hzO⟩)
    exact ⟨hzcl,by simpa only [hΩ.interior_eq] using hznot⟩

/-- Select a genuinely accessible point on a specified ORIGINAL boundary,
with previous closed cuts retained. Only finitely many old endpoint hits
on this boundary are allowed; freshness/accessibility are DERIVED. -/
theorem exists_strong_accessible_original_jordan_member_off_obstacle
    {Ω : Set Plane} (hΩ : IsOpen Ω) (hΩk : IsCompact (closure Ω))
    (s : Finset (Set Plane)) (hJ : ∀ C ∈ s,TauCeti.IsJordanCurve C)
    (hdis : ∀ C ∈ s,∀ D ∈ s,C ≠ D → Disjoint C D)
    (hfront : frontier Ω = ⋃ C ∈ s,C)
    (O : Set Plane) (hO : IsClosed O) {C : Set Plane} (hC : C ∈ s)
    (hCO : (C ∩ O).Finite) :
    ∃ p ∈ C,p ∉ O ∧ StronglyAccessible (Ω \ O) p := by
  have hCF : C ⊆ frontier Ω := fun z hz => hfront.symm ▸ mem_iUnion₂.mpr ⟨C,hC,hz⟩
  obtain ⟨p0,hp0C⟩ := (hJ C hC).nonempty
  have hdenseC : C ⊆ closure (C \ (C ∩ O)) :=
    (MCWDClassification.schoenflies_jordan_of_tauCeti (hJ C hC)).subset_closure_sdiff_finite
      (Subset.refl C) subset_closure hCO
  obtain ⟨p,_,hpclean⟩ := mem_closure_iff.mp (hdenseC hp0C) univ isOpen_univ (mem_univ _)
  have hpC : p ∈ C := hpclean.1
  have hpO : p ∉ O := fun h => hpclean.2 ⟨hpC,h⟩
  let W := Ω \ O
  have hW : IsOpen W := hΩ.sdiff hO
  have hpW : p ∈ frontier W := by
    have hh := Set.ext_iff.mp (frontier_inter_open_inter (s := Ω) hO.isOpen_compl) p
    exact ((show (p ∈ frontier (Ω ∩ Oᶜ) ∧ p ∈ Oᶜ) ↔
      (p ∈ frontier Ω ∧ p ∈ Oᶜ) from hh).mpr ⟨hCF hpC,hpO⟩).1
  have hWk : IsCompact (closure W) := hΩk.of_isClosed_subset isClosed_closure (closure_mono sdiff_subset)
  have hK : IsCompact (frontier W) := hWk.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have hWF : W ⊆ (frontier W)ᶜ := by
    intro z hz hzf
    exact hzf.2 (hW.interior_eq.symm ▸ hz)
  have hmax : ∀ q ∈ W,connectedComponentIn (frontier W)ᶜ q ⊆ W := by
    intro q hq
    simpa only [hW.interior_eq] using
      connectedComponentIn_compl_frontier_subset_interior W (hW.interior_eq.symm ▸ hq)
  obtain ⟨A,hAF,_,haccess,hdense⟩ := exists_countable_dense_stronglyAccessible hK
    ⟨p,hpW⟩ hW hWF hmax frontier_subset_closure
  let Bad := O ∪ ⋃ D ∈ s.erase C,D
  have hBad : IsClosed Bad := hO.union (isClosed_biUnion_finset
    (fun D hD => (hJ D (Finset.mem_of_mem_erase hD)).isClosed))
  have hpBad : p ∉ Bad := by
    rintro (h | h)
    · exact hpO h
    · obtain ⟨D,hD,hpD⟩ := mem_iUnion₂.mp h
      exact disjoint_left.mp (hdis C hC D (Finset.mem_of_mem_erase hD)
        (Finset.ne_of_mem_erase hD).symm) hpC hpD
  obtain ⟨a,haBad,haA⟩ := mem_closure_iff.mp (hdense hpW) Badᶜ hBad.isOpen_compl hpBad
  have haO : a ∉ O := fun h => haBad (Or.inl h)
  have haOriginal : a ∈ frontier Ω :=
    (frontier_sdiff_subset_original_or_obstacle hΩ hO (hAF haA)).resolve_right haO
  have haC : a ∈ C := by
    obtain ⟨D,hD,haD⟩ := mem_iUnion₂.mp (hfront ▸ haOriginal)
    by_cases hDC : D = C
    · exact hDC ▸ haD
    · exact (haBad (Or.inr (mem_iUnion₂.mpr ⟨D,Finset.mem_erase.mpr ⟨hDC,hD⟩,haD⟩))).elim
  exact ⟨a,haC,haO,haccess a haA⟩

end MCWDClassification
