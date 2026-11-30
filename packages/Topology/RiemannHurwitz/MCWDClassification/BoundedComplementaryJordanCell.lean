module
public import MCWDClassification.BoundedJordanDomainDecomposition

@[expose] public section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Schoenflies
namespace MCWDClassification

/-- A bounded connected open image off a Jordan-bordered domain, whose
frontier is contained in that domain's frontier, is an entire inner open
cell. This is the complementary-cell step following Bolsch (3.17). -/
theorem bounded_open_complementary_jordan_cell
    {D Ω O : Set Plane} (hD : TauCeti.IsJordanCurve D)
    (t : Finset (Set Plane)) (hJ : ∀ C ∈ t, TauCeti.IsJordanCurve C)
    (hCS : ∀ C ∈ t, C ∪ inside C ⊆ inside D)
    (hfilled : ∀ C ∈ t, ∀ E ∈ t, C ≠ E →
      Disjoint (C ∪ inside C) (E ∪ inside E))
    (hΩ : Ω = inside D \ ⋃ C ∈ t, C ∪ inside C)
    (hF : frontier Ω = D ∪ ⋃ C ∈ t, C)
    (hOo : IsOpen O) (hOc : IsConnected O) (hOk : IsCompact (closure O))
    (hdis : Disjoint O Ω) (hOF : frontier O ⊆ frontier Ω) :
    ∃ C ∈ t, O = inside C := by
  classical
  obtain ⟨p, hp⟩ := hOc.nonempty
  have havoid : O ⊆ (frontier Ω)ᶜ := by
    intro x hx hxf
    exact disjoint_left.mp (hdis.closure_right hOo) hx (frontier_subset_closure hxf)
  have hcomp : connectedComponentIn (frontier Ω)ᶜ p = O := by
    apply Subset.antisymm
    · exact (connectedComponentIn_mono p (compl_subset_compl.mpr hOF)).trans
        ((connectedComponentIn_compl_frontier_subset_interior O
          (hOo.interior_eq.symm ▸ hp)).trans interior_subset)
    · exact hOc.isPreconnected.subset_connectedComponentIn hp havoid
  have hpD : p ∉ D := fun h => havoid hp (hF.symm ▸ Or.inl h)
  have hpt : ∀ C ∈ t, p ∉ C := by
    intro C hCt hpC
    exact havoid hp (hF.symm ▸ Or.inr (mem_iUnion₂.mpr ⟨C, hCt, hpC⟩))
  have hpin : p ∈ inside D := by
    by_contra hni
    have hpo : p ∈ outside D := by
      have h : p ∈ inside D ∪ outside D := by rw [inside_union_outside]; exact hpD
      exact h.resolve_left hni
    let s := insert D t
    have hJs : ∀ C ∈ s, TauCeti.IsJordanCurve C := by
      intro C hCs
      rcases Finset.mem_insert.mp hCs with rfl | hCt
      · exact hD
      · exact hJ C hCt
    have hdist : ∀ C ∈ s, ∀ E ∈ s, C ≠ E → Disjoint C E := by
      intro C hCs E hEs hCE
      rcases Finset.mem_insert.mp hCs with rfl | hCt
      · rcases Finset.mem_insert.mp hEs with rfl | hEt
        · exact False.elim (hCE rfl)
        · exact disjoint_left.mpr (fun x hxD hxE => (hCS E hEt (Or.inl hxE)).1 hxD)
      · rcases Finset.mem_insert.mp hEs with rfl | hEt
        · exact disjoint_left.mpr (fun x hxC hxD => (hCS C hCt (Or.inl hxC)).1 hxD)
        · exact (hfilled C hCt E hEt hCE).mono (subset_union_left) (subset_union_left)
    have hpout : ∀ C ∈ s, p ∈ outside C := by
      intro C hCs
      rcases Finset.mem_insert.mp hCs with rfl | hCt
      · exact hpo
      · have h : p ∈ inside C ∪ outside C := by rw [inside_union_outside]; exact hpt C hCt
        exact h.resolve_left (fun hi => hni (hCS C hCt (Or.inr hi)))
    have hUnion : (⋃ C ∈ s, C) = frontier Ω := by
      simp only [s, Finset.set_biUnion_insert]
      exact hF.symm
    have hExt := connectedComponentIn_finite_jordan_exterior s hJs hdist p hpout
    rw [hUnion, hcomp] at hExt
    let Q := ⋃ C ∈ s, C ∪ inside C
    have hQ : IsCompact Q := s.isCompact_biUnion (fun C hCs => by
      rw [← closure_jordan_inside (hJs C hCs)]
      exact (jordan_curve_isSeparating (hJs C hCs)).isBounded_inside.isCompact_closure)
    have hcover : closure O ∪ Q = univ := by
      apply eq_univ_of_forall
      intro x
      by_cases hxQ : x ∈ Q
      · exact Or.inr hxQ
      · exact Or.inl (subset_closure (hExt.symm ▸ hxQ))
    exact noncompact_univ Plane (hcover ▸ hOk.union hQ)
  have hpnot : p ∉ Ω := disjoint_left.mp hdis hp
  have hhole : p ∈ ⋃ C ∈ t, C ∪ inside C := by
    by_contra hn
    exact hpnot (hΩ.symm ▸ ⟨hpin, hn⟩)
  obtain ⟨C, hCt, hpC⟩ := mem_iUnion₂.mp hhole
  have hpI : p ∈ inside C := hpC.resolve_left (hpt C hCt)
  have hIavoid : inside C ⊆ (frontier Ω)ᶜ := by
    intro x hx hxF
    rw [hF] at hxF
    rcases hxF with hxD | hxT
    · exact (hCS C hCt (Or.inr hx)).1 hxD
    · obtain ⟨E, hEt, hxE⟩ := mem_iUnion₂.mp hxT
      by_cases hCE : C = E
      · exact hx.1 (hCE.symm ▸ hxE)
      · exact disjoint_left.mp (hfilled C hCt E hEt hCE) (Or.inr hx) (Or.inl hxE)
  refine ⟨C, hCt, ?_⟩
  rw [← hcomp]
  apply Subset.antisymm
  · have hsub : (frontier Ω)ᶜ ⊆ Cᶜ := by
      intro x hx hxC
      exact hx (hF.symm ▸ Or.inr (mem_iUnion₂.mpr ⟨C, hCt, hxC⟩))
    have hs := connectedComponentIn_mono p hsub
    rw [(jordan_curve_isSeparating (hJ C hCt)).connectedComponentIn_eq_inside hpI] at hs
    exact hs
  · exact ((jordan_curve_isSeparating (hJ C hCt)).isConnected_inside.isPreconnected).subset_connectedComponentIn hpI hIavoid

end MCWDClassification
