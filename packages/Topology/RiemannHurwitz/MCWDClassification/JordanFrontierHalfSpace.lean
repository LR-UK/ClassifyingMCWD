module
public import MCWDClassification.JordanFrontierBoundaryCharts

@[expose] public section
open Set Function Topology
noncomputable section
namespace MCWDClassification
open Schoenflies

/-- Normalize the one-sided square coordinate to the standard closed
half-space, with the boundary point at the origin. -/
theorem exists_jordan_frontier_halfspace_coordinate
    {U : Set ℂ} (hU : IsOpen U) (hUc : IsConnected U)
    (s : Finset (Set ℂ)) (hJ : ∀ C ∈ s, TauCeti.IsJordanCurve C)
    (hdis : ∀ C ∈ s, ∀ D ∈ s, C ≠ D → Disjoint C D)
    (hfront : frontier U = ⋃ C ∈ s, C) {p : ℂ} (hp : p ∈ frontier U) :
    ∃ V : Set ℂ, IsOpen V ∧ p ∈ V ∧ ∃ G : ℂ ≃ₜ Plane,
      G p = 0 ∧ ∀ z ∈ V, z ∈ closure U ↔ 0 ≤ (G z) 0 := by
  obtain ⟨H, r, hr, _, hHp, hside⟩ :=
    exists_jordan_frontier_half_square hU hUc s hJ hdis hfront hp
  let q := Plane.mk 1 0
  let V := H ⁻¹' Plane.openSquare q r
  have hV : IsOpen V := (Plane.isOpen_openSquare q r).preimage H.continuous
  have hpV : p ∈ V := by
    change H p ∈ Plane.openSquare q r
    rw [hHp]
    exact Plane.mem_openSquare_self hr
  refine ⟨V, hV, hpV, ?_⟩
  rcases hside with hleft | hright
  · let G := H.trans ((Homeomorph.neg Plane).trans (Homeomorph.addLeft q))
    have hG (z : ℂ) : (G z) 0 = 1 - (H z) 0 := by
      change (q + -H z) 0 = 1 - (H z) 0
      simp [q, Plane.mk, sub_eq_add_neg]
    refine ⟨G, ?_, ?_⟩
    · change q + -H p = 0
      rw [hHp]
      simp [q]
    · intro z hz
      have h := hleft (H z) hz
      rw [H.symm_apply_apply] at h
      rw [hG]
      exact h.trans (by constructor <;> intro hz <;> linarith)
  · let G := H.trans (Homeomorph.addRight (-q))
    have hG (z : ℂ) : (G z) 0 = (H z) 0 - 1 := by
      change (H z + -q) 0 = (H z) 0 - 1
      simp [q, Plane.mk, sub_eq_add_neg]
    refine ⟨G, ?_, ?_⟩
    · change H p + -q = 0
      rw [hHp]
      simp [q]
    · intro z hz
      have h := hright (H z) hz
      rw [H.symm_apply_apply] at h
      rw [hG]
      exact h.trans (by constructor <;> intro hz <;> linarith)

/-- Every point of the actual closure has an ambient half-space
coordinate. Interior points lie strictly inside the half-space; frontier
points have coordinate zero. -/
theorem exists_jordan_closure_halfspace_coordinate
    {U : Set ℂ} (hU : IsOpen U) (hUc : IsConnected U)
    (s : Finset (Set ℂ)) (hJ : ∀ C ∈ s, TauCeti.IsJordanCurve C)
    (hdis : ∀ C ∈ s, ∀ D ∈ s, C ≠ D → Disjoint C D)
    (hfront : frontier U = ⋃ C ∈ s, C) {p : ℂ} (hp : p ∈ closure U) :
    ∃ V : Set ℂ, IsOpen V ∧ p ∈ V ∧ ∃ G : ℂ ≃ₜ Plane,
      (p ∈ frontier U ↔ (G p) 0 = 0) ∧
      ∀ z ∈ V, z ∈ closure U ↔ 0 ≤ (G z) 0 := by
  classical
  by_cases hpU : p ∈ U
  · let E := EremenkosConjecture.complexPlaneHomeomorph
    let q := Plane.mk 1 0
    let G := E.trans (Homeomorph.addLeft (q - E p))
    have hGp : G p = q := by
      change (q - E p) + E p = q
      exact sub_add_cancel _ _
    let V := U ∩ G ⁻¹' {x : Plane | 0 < x 0}
    have hV : IsOpen V := hU.inter ((Plane.isOpen_coord_gt 0 0).preimage G.continuous)
    have hpV : p ∈ V := by
      refine ⟨hpU, ?_⟩
      change 0 < (G p) 0
      rw [hGp]
      norm_num [q, Plane.mk]
    refine ⟨V, hV, hpV, G, ?_, ?_⟩
    · have hpf : p ∉ frontier U := fun h => h.2 (hU.interior_eq.symm ▸ hpU)
      rw [hGp]
      simp [hpf, q]
    · intro z hz
      exact iff_of_true (subset_closure hz.1) hz.2.le
  · have hpf : p ∈ frontier U := ⟨hp, by simpa only [hU.interior_eq] using hpU⟩
    obtain ⟨V, hV, hpV, G, hGp, hG⟩ :=
      exists_jordan_frontier_halfspace_coordinate hU hUc s hJ hdis hfront hpf
    exact ⟨V, hV, hpV, G, by simp [hpf, hGp], hG⟩

end MCWDClassification
