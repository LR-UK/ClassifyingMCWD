module
public import MCWDClassification.Prop52ComplexJordanSides

@[expose] public section
open Set Function Schoenflies
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace MCWDClassification

/-- A bounded connected open region with exactly two disjoint Jordan
boundary curves has one of the two actual outer-minus-inner descriptions. -/
theorem prop52_two_jordan_boundaries_ordered_cell
    {U C D : Set Plane} (hU : IsOpen U) (hUc : IsConnected U)
    (hUk : IsCompact (closure U)) (hC : TauCeti.IsJordanCurve C)
    (hD : TauCeti.IsJordanCurve D) (hdis : Disjoint C D)
    (hfront : frontier U = C ∪ D) :
    (U = inside C \ (D ∪ inside D)) ∨ (U = inside D \ (C ∪ inside C)) := by
  classical
  have hCD : C ≠ D := by
    intro heq
    obtain ⟨x, hx⟩ := hC.isConnected.nonempty
    exact disjoint_left.mp hdis hx (heq ▸ hx)
  let s : Finset (Set Plane) := {C,D}
  have hsJ : ∀ E ∈ s, TauCeti.IsJordanCurve E := by
    intro E hE
    simp only [s, Finset.mem_insert, Finset.mem_singleton] at hE
    rcases hE with rfl | rfl <;> assumption
  have hsdis : ∀ E ∈ s, ∀ H ∈ s, E ≠ H → Disjoint E H := by
    intro E hE H hH hEH
    simp only [s, Finset.mem_insert, Finset.mem_singleton] at hE hH
    rcases hE with rfl | rfl <;> rcases hH with rfl | rfl
    · exact False.elim (hEH rfl)
    · exact hdis
    · exact hdis.symm
    · exact False.elim (hEH rfl)
  have hsfront : frontier U = ⋃ E ∈ s, E := by
    simpa only [s, Finset.mem_insert, Finset.mem_singleton,
      iUnion_iUnion_eq_or_left, iUnion_iUnion_eq_left] using hfront
  obtain ⟨O, hOs, t, hts, hOt, _, _, _, hcell, _, _, hcard⟩ :=
    exists_bounded_jordan_domain_decomposition hU hUc hUk s hsJ hsdis hsfront
  have hs2 : s.card = 2 := by simp [s, hCD]
  have ht1 : t.card = 1 := by omega
  obtain ⟨I, htI⟩ := Finset.card_eq_one.mp ht1
  have hIs : I ∈ s := hts (htI.symm ▸ Finset.mem_singleton_self I)
  have hIO : I ≠ O := by intro heq; apply hOt; rw [htI, heq]; simp
  rw [htI] at hcell
  simp only [Finset.mem_singleton, iUnion_iUnion_eq_left] at hcell
  simp only [s, Finset.mem_insert, Finset.mem_singleton] at hOs hIs
  rcases hOs with rfl | rfl <;> rcases hIs with rfl | rfl
  · exact False.elim (hIO rfl)
  · exact Or.inl hcell
  · exact Or.inr hcell
  · exact False.elim (hIO rfl)

/-- The same exact ordered description for ordinary complex plane sets.
The omitted zero is proved on the bounded side of both actual boundaries. -/
theorem prop52_two_complex_jordan_boundaries_ordered_cell
    {U C D : Set ℂ} (hU : IsOpen U) (hUc : IsConnected U)
    (hUk : IsCompact (closure U)) (hC : TauCeti.IsJordanCurve C)
    (hD : TauCeti.IsJordanCurve D) (hdis : Disjoint C D)
    (hfront : frontier U = C ∪ D) (hzero : (0 : ℂ) ∉ closure U)
    (h0C : (0 : ℂ) ∈ TauCeti.filledHull C)
    (h0D : (0 : ℂ) ∈ TauCeti.filledHull D) :
    (0 : ℂ) ∈ prop52BoundedSide C ∧ (0 : ℂ) ∈ prop52BoundedSide D ∧
      ((U = prop52BoundedSide C \ TauCeti.filledHull D) ∨
        (U = prop52BoundedSide D \ TauCeti.filledHull C)) := by
  let e := EremenkosConjecture.complexPlaneHomeomorph
  have hdis' : Disjoint (e '' C) (e '' D) := by
    apply disjoint_left.mpr
    rintro w ⟨x, hx, rfl⟩ ⟨y, hy, hyx⟩
    exact disjoint_left.mp hdis hx (e.injective hyx ▸ hy)
  have hfront' : frontier (e '' U) = e '' C ∪ e '' D := by
    rw [← e.image_frontier, hfront, image_union]
  have hcell := prop52_two_jordan_boundaries_ordered_cell (e.isOpenMap U hU)
    (hUc.image e e.continuous.continuousOn)
    (by rw [← e.image_closure]; exact hUk.image e.continuous)
    (hC.image e.continuous.continuousOn e.injective.injOn)
    (hD.image e.continuous.continuousOn e.injective.injOn) hdis' hfront'
  have him (K : Set ℂ) (x : ℂ) : e x ∈ e '' K ↔ x ∈ K := by
    constructor
    · rintro ⟨y, hy, hyx⟩; exact e.injective hyx ▸ hy
    · exact mem_image_of_mem e
  have hside (K : Set ℂ) (x : ℂ) : e x ∈ inside (e '' K) ↔ x ∈ prop52BoundedSide K :=
    (prop52_complex_boundedSide_plane_inside_iff K x).symm
  have hfilled (K : Set ℂ) (x : ℂ) :
      e x ∈ e '' K ∪ inside (e '' K) ↔ x ∈ TauCeti.filledHull K := by
    rw [mem_union, him, hside]
    change (x ∈ K ∨ (x ∈ TauCeti.filledHull K ∧ x ∉ K)) ↔ x ∈ TauCeti.filledHull K
    constructor
    · rintro (hx | hx)
      · exact TauCeti.subset_filledHull hx
      · exact hx.1
    · intro hx
      by_cases hxK : x ∈ K
      · exact Or.inl hxK
      · exact Or.inr ⟨hx, hxK⟩
  have h0notC : (0 : ℂ) ∉ C := by
    intro hz
    apply hzero
    exact frontier_subset_closure (hfront.symm ▸ Or.inl hz)
  have h0notD : (0 : ℂ) ∉ D := by
    intro hz
    apply hzero
    exact frontier_subset_closure (hfront.symm ▸ Or.inr hz)
  refine ⟨⟨h0C,h0notC⟩, ⟨h0D,h0notD⟩, ?_⟩
  have transfer (I O : Set ℂ)
      (heq : e '' U = inside (e '' O) \ (e '' I ∪ inside (e '' I))) :
      U = prop52BoundedSide O \ TauCeti.filledHull I := by
    ext x
    rw [← him U x, heq]
    exact and_congr (hside O x) (not_congr (hfilled I x))
  rcases hcell with h | h
  · exact Or.inl (transfer D C h)
  · exact Or.inr (transfer C D h)
end MCWDClassification
