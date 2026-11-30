module
public import MCWDClassification.OriginalBoundaryForestComplement
@[expose] public section
noncomputable section
open Set Function Schoenflies Bornology
namespace MCWDClassification

/-- A genuine connected spine meeting every original boundary joins the
literal filled-hole complement into one unbounded barrier. Physical cuts
may be joined through boundary arcs; no star-shaped incidence is assumed. -/
theorem original_boundary_spine_complement_connected_unbounded
    {Ω D A O : Set Plane} {a b : Plane}
    (hD : TauCeti.IsJordanCurve D) (t : Finset (Set Plane))
    (hJ : ∀ C ∈ t,TauCeti.IsJordanCurve C)
    (hcell : Ω = inside D \ ⋃ C ∈ t,C ∪ inside C)
    (hA : IsArcBetween A a b) (haD : a ∈ D)
    (hTouch : ∀ C ∈ t,(A ∩ C).Nonempty)
    (hOA : O ⊆ A) (hAO : A ⊆ O ∪ Ωᶜ) :
    IsConnected (Ωᶜ ∪ O) ∧ ¬ IsBounded (Ωᶜ ∪ O) := by
  have hd := jordan_curve_isSeparating hD
  let B : Set Plane := (inside D)ᶜ ∪ A
  have hBc : IsConnected B := by
    have hc : IsConnected (inside D)ᶜ := by
      rw [←closure_jordan_outside_eq_compl_inside hD]
      exact hd.isConnected_outside.closure
    exact hc.union ⟨a,(fun h => h.1 haD),hA.left_mem⟩ hA.isArc.isConnected
  have hGc : ∀ C ∈ t,IsConnected (C ∪ inside C) := by
    intro C hC
    have hh := (jordan_curve_isSeparating (hJ C hC)).isConnected_inside.closure
    rwa [closure_jordan_inside (hJ C hC)] at hh
  have hBG : ∀ C ∈ t,(B ∩ (C ∪ inside C)).Nonempty := by
    intro C hC
    obtain ⟨z,hzA,hzC⟩ := hTouch C hC
    exact ⟨z,Or.inr hzA,Or.inl hzC⟩
  have hc := connected_root_union_attached_finite_family t hBc
    (fun C => C ∪ inside C) hGc hBG
  have heq : B ∪ (⋃ C ∈ t,C ∪ inside C) = Ωᶜ ∪ O := by
    have hAC : Ωᶜ ∪ A = Ωᶜ ∪ O := by
      apply Subset.antisymm
      · exact union_subset subset_union_left
          (hAO.trans (union_subset subset_union_right subset_union_left))
      · exact union_subset subset_union_left (hOA.trans subset_union_right)
    rw [←hAC,hcell,Set.compl_sdiff]
    dsimp [B]
    ext z
    simp only [mem_union]
    aesop
  rw [heq] at hc
  refine ⟨hc,?_⟩
  intro hb
  apply hd.not_isBounded_outside
  apply hb.subset
  intro z hz
  apply Or.inl
  rw [hcell]
  intro hh
  exact disjoint_left.mp disjoint_inside_outside hh.1 hz

end MCWDClassification
