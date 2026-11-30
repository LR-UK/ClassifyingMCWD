module
public import MCWDClassification.JordanSeparationBridge

@[expose] public section
open Set Schoenflies
namespace MCWDClassification

/-- A Jordan curve contained in the inside of another has its whole inside
there as well. This uses the existing two-region and absorption lemmas. -/
theorem jordan_inside_mono {C D : Set Plane}
    (hC : TauCeti.IsJordanCurve C) (hD : TauCeti.IsJordanCurve D)
    (hCD : C ⊆ inside D) : inside C ⊆ inside D := by
  have hc := jordan_curve_isSeparating hC
  have hd := jordan_curve_isSeparating hD
  have hdis : Disjoint (outside D) C := by
    apply disjoint_left.mpr
    intro x hx hxC
    exact disjoint_left.mp disjoint_inside_outside (hCD hxC) hx
  obtain ⟨W, V, hpair, hsub⟩ := hc.exists_isRegionPair_subset
    hd.isConnected_outside.isPreconnected hd.isConnected_outside.nonempty hdis
  have houts : outside D ⊆ outside C := by
    rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact False.elim (hd.not_isBounded_outside (hc.isBounded_inside.subset hsub))
    · exact hsub
  have h := cell_subset_region_diff (P := ∅) hd hc
    (Or.inl ⟨rfl, rfl⟩) (Or.inr ⟨rfl, rfl⟩) houts (empty_subset C)
  exact fun x hx => (h hx).1

/-- Disjoint Jordan curves have disjoint or nested interiors. The result
organises the finite family of boundary curves in the planar separation step. -/
theorem disjoint_jordan_inside_trichotomy {C D : Set Plane}
    (hC : TauCeti.IsJordanCurve C) (hD : TauCeti.IsJordanCurve D)
    (hdis : Disjoint C D) :
    inside C ⊆ inside D ∨ inside D ⊆ inside C ∨ Disjoint (inside C) (inside D) := by
  have hc := jordan_curve_isSeparating hC
  have hd := jordan_curve_isSeparating hD
  obtain ⟨W, V, hpair, hCW⟩ := hd.exists_isRegionPair_subset
    hC.isConnected.isPreconnected hC.isConnected.nonempty hdis
  rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inl (jordan_inside_mono hC hD hCW)
  obtain ⟨W, V, hpair, hDW⟩ := hc.exists_isRegionPair_subset
    hD.isConnected.isPreconnected hD.isConnected.nonempty hdis.symm
  rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inr (Or.inl (jordan_inside_mono hD hC hDW))
  have hID : Disjoint (inside C) D := by
    apply disjoint_left.mpr
    intro x hx hxD
    exact disjoint_left.mp disjoint_inside_outside hx (hDW hxD)
  obtain ⟨W, V, hpair, hIW⟩ := hd.exists_isRegionPair_subset
    hc.isConnected_inside.isPreconnected hc.isConnected_inside.nonempty hID
  rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have habs := hc.absorption hd (IsRegionOf.inside C) (IsRegionOf.inside D) hIW
    obtain ⟨x, hx⟩ := hC.isConnected.nonempty
    have hxi := habs ⟨hx, disjoint_left.mp hdis hx⟩
    exact False.elim (disjoint_left.mp disjoint_inside_outside hxi (hCW hx))
  · exact Or.inr (Or.inr (disjoint_inside_outside.symm.mono_left hIW))

end MCWDClassification
