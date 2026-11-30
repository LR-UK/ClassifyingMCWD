module
public import MCWDClassification.Prop52FilledHullHomeomorph
public import MCWDClassification.BoundedJordanDomainDecomposition
public import MCWDClassification.JordanDomainConnectivityEuler

@[expose] public section
open Set Function Schoenflies
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace MCWDClassification

/-- A point outside the compact closure of a Jordan-bordered annulus lies
on the bounded side of either boundary exactly when it lies inside both. -/
theorem prop52_two_jordan_boundaries_inside_iff
    {U C D : Set Plane} (hU : IsOpen U) (hUc : IsConnected U)
    (hUk : IsCompact (closure U)) (hC : TauCeti.IsJordanCurve C)
    (hD : TauCeti.IsJordanCurve D) (hdis : Disjoint C D)
    (hfront : frontier U = C ∪ D) (p : Plane) (hp : p ∉ closure U) :
    p ∈ inside C ↔ p ∈ inside D := by
  classical
  have hCD : C ≠ D := by
    intro heq
    obtain ⟨x, hx⟩ := hC.isConnected.nonempty
    exact disjoint_left.mp hdis hx (heq ▸ hx)
  let s : Finset (Set Plane) := {C, D}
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
  have hsfront : frontier U = ⋃ E ∈ s, E := by simpa only [s, Finset.mem_insert,
    Finset.mem_singleton, iUnion_iUnion_eq_or_left, iUnion_iUnion_eq_left] using hfront
  obtain ⟨O, hOs, t, hts, hOt, hst, hnest, _, _, hcl, _, hcard⟩ :=
    exists_bounded_jordan_domain_decomposition hU hUc hUk s hsJ hsdis hsfront
  have hscard : s.card = 2 := by simp [s, hCD]
  have htcard : t.card = 1 := by omega
  obtain ⟨I, htI⟩ := Finset.card_eq_one.mp htcard
  have hIO : I ≠ O := by intro heq; apply hOt; rw [htI, heq]; simp
  have hPI : p ∈ inside O ↔ p ∈ inside I := by
    constructor
    · intro hpo
      by_contra hpn
      apply hp
      rw [hcl, htI]
      simpa only [Finset.mem_singleton, iUnion_iUnion_eq_left] using
        (show p ∈ (O ∪ inside O) \ inside I from ⟨Or.inr hpo, hpn⟩)
    · exact fun hpi => hnest I (htI.symm ▸ Finset.mem_singleton_self I) (Or.inr hpi)
  have hmem (E : Set Plane) (hEs : E ∈ s) : E = O ∨ E = I := by
    rw [hst, htI] at hEs
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hEs
  rcases hmem C (by simp [s]) with rfl | rfl <;>
    rcases hmem D (by simp [s]) with rfl | rfl
  · exact Iff.rfl
  · exact hPI
  · exact hPI.symm
  · exact Iff.rfl

/-- The same two-boundary conclusion for the actual complex-plane bounded
sides used in the normalized manuscript interface. -/
theorem prop52_two_complex_jordan_boundaries_bounded_side_iff
    {U C D : Set ℂ} (hU : IsOpen U) (hUc : IsConnected U)
    (hUk : IsCompact (closure U)) (hC : TauCeti.IsJordanCurve C)
    (hD : TauCeti.IsJordanCurve D) (hdis : Disjoint C D)
    (hfront : frontier U = C ∪ D) (p : ℂ) (hp : p ∉ closure U) :
    p ∈ prop52BoundedSide C ↔ p ∈ prop52BoundedSide D := by
  let e := EremenkosConjecture.complexPlaneHomeomorph
  have hp' : e p ∉ closure (e '' U) := by
    rw [← e.image_closure]
    rintro ⟨x, hx, hxp⟩
    exact hp (e.injective hxp ▸ hx)
  have hdis' : Disjoint (e '' C) (e '' D) := by
    apply disjoint_left.mpr
    rintro w ⟨x, hx, rfl⟩ ⟨y, hy, hyx⟩
    exact disjoint_left.mp hdis hx (e.injective hyx ▸ hy)
  have hfront' : frontier (e '' U) = e '' C ∪ e '' D := by
    rw [← e.image_frontier, hfront, image_union]
  have hi := prop52_two_jordan_boundaries_inside_iff (e.isOpenMap U hU)
    (hUc.image e e.continuous.continuousOn)
    (by rw [← e.image_closure]; exact hUk.image e.continuous)
    (hC.image e.continuous.continuousOn e.injective.injOn)
    (hD.image e.continuous.continuousOn e.injective.injOn) hdis' hfront' (e p) hp'
  have hside (K : Set Plane) (q : Plane) : q ∈ TauCeti.filledHull K \ K ↔ q ∈ inside K := by
    simp only [Set.mem_sdiff, TauCeti.mem_filledHull_iff, mem_inside_iff]
    tauto
  exact (prop52_homeomorph_bounded_side_iff e C p).trans
    ((hside _ _).trans (hi.trans ((hside _ _).symm.trans
      (prop52_homeomorph_bounded_side_iff e D p).symm)))
end MCWDClassification
