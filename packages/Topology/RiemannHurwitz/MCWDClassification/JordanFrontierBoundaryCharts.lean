module
public import MCWDClassification.JordanAmbientHomeomorph
public import MCWDClassification.CompactFrontierSeparation
public import Schoenflies.PolyLocal

@[expose] public section
open Set Function Topology
noncomputable section
namespace MCWDClassification
open Schoenflies

/-- Near the midpoint of the square's right edge, its sup norm is exactly
the first coordinate. -/
theorem supNorm_eq_first_near_square_edge {r : ℝ} (hr : r ≤ 1 / 2)
    {x : Plane} (hx : x ∈ Plane.openSquare (Plane.mk 1 0) r) :
    Plane.supNorm x = x 0 := by
  rw [Plane.openSquare_eq_inter] at hx
  have hx' : (1 - r < x 0 ∧ x 0 < 1 + r) ∧ (-r < x 1 ∧ x 1 < r) := by
    simpa [Plane.mk] using hx
  have hx0 : 0 < x 0 := by linarith [hx'.1.1]
  have hx1 : |x 1| ≤ x 0 := by
    rw [abs_le]
    constructor <;> linarith [hx'.1.1, hx'.2.1, hx'.2.2]
  simp only [Plane.supNorm, abs_of_pos hx0, max_eq_left hx1]

/-- A flat boundary in a square, together with occupation of just one
side, determines the actual closed half-square of the domain closure. -/
theorem closure_half_square_of_flat_frontier
    {O : Set Plane} (hO : IsOpen O) {r : ℝ} (hr : 0 < r)
    (hq : Plane.mk 1 0 ∈ frontier O)
    (hflat : ∀ x ∈ Plane.openSquare (Plane.mk 1 0) r,
      x ∈ frontier O ↔ x 0 = 1)
    (hside : (∀ x ∈ O ∩ Plane.openSquare (Plane.mk 1 0) r, x 0 < 1) ∨
      (∀ x ∈ O ∩ Plane.openSquare (Plane.mk 1 0) r, 1 < x 0)) :
    (∀ x ∈ Plane.openSquare (Plane.mk 1 0) r, x ∈ closure O ↔ x 0 ≤ 1) ∨
    (∀ x ∈ Plane.openSquare (Plane.mk 1 0) r, x ∈ closure O ↔ 1 ≤ x 0) := by
  let R := Plane.openSquare (Plane.mk 1 0) r
  have hRq : Plane.mk 1 0 ∈ R := Plane.mem_openSquare_self hr
  obtain ⟨z, hzR, hzO⟩ := mem_closure_iff.mp hq.1 R (Plane.isOpen_openSquare _ _) hRq
  rcases hside with hleft | hright
  · let L : Set Plane := R ∩ {x | x 0 < 1}
    have hLc : IsPreconnected L :=
      ((Plane.convex_openSquare _ _).inter (Plane.convex_coord_lt 0 1)).isPreconnected
    have hzL : z ∈ L := ⟨hzR, hleft z ⟨hzO, hzR⟩⟩
    have hLav : L ⊆ (frontier O)ᶜ := by
      intro x hx hxf
      exact (ne_of_lt hx.2) ((hflat x hx.1).mp hxf)
    have hLO : L ⊆ O := by
      have hc := hLc.subset_connectedComponentIn hzL hLav
      have hi := connectedComponentIn_compl_frontier_subset_interior O
        (hO.interior_eq.symm ▸ hzO)
      exact (hc.trans hi).trans interior_subset
    left
    intro x hxR
    constructor
    · intro hxc
      by_cases hxO : x ∈ O
      · exact (hleft x ⟨hxO, hxR⟩).le
      · have hxf : x ∈ frontier O := ⟨hxc, by simpa only [hO.interior_eq] using hxO⟩
        exact ((hflat x hxR).mp hxf).le
    · intro hx
      rcases lt_or_eq_of_le hx with hlt | heq
      · exact subset_closure (hLO ⟨hxR, hlt⟩)
      · exact frontier_subset_closure ((hflat x hxR).mpr heq)
  · let L : Set Plane := R ∩ {x | 1 < x 0}
    have hLc : IsPreconnected L :=
      ((Plane.convex_openSquare _ _).inter (Plane.convex_coord_gt 0 1)).isPreconnected
    have hzL : z ∈ L := ⟨hzR, hright z ⟨hzO, hzR⟩⟩
    have hLav : L ⊆ (frontier O)ᶜ := by
      intro x hx hxf
      exact (ne_of_gt hx.2) ((hflat x hx.1).mp hxf)
    have hLO : L ⊆ O := by
      have hc := hLc.subset_connectedComponentIn hzL hLav
      have hi := connectedComponentIn_compl_frontier_subset_interior O
        (hO.interior_eq.symm ▸ hzO)
      exact (hc.trans hi).trans interior_subset
    right
    intro x hxR
    constructor
    · intro hxc
      by_cases hxO : x ∈ O
      · exact (hright x ⟨hxO, hxR⟩).le
      · have hxf : x ∈ frontier O := ⟨hxc, by simpa only [hO.interior_eq] using hxO⟩
        exact ((hflat x hxR).mp hxf).symm.le
    · intro hx
      rcases lt_or_eq_of_le hx with hlt | heq
      · exact subset_closure (hLO ⟨hxR, hlt⟩)
      · exact frontier_subset_closure ((hflat x hxR).mpr heq.symm)

/-- Every boundary point of an actual connected open plane domain with
finite disjoint Jordan frontier has an ambient square coordinate in which
the actual closure is locally exactly one closed half-square. -/
theorem exists_jordan_frontier_half_square
    {U : Set ℂ} (hU : IsOpen U) (hUc : IsConnected U)
    (s : Finset (Set ℂ)) (hJ : ∀ C ∈ s, TauCeti.IsJordanCurve C)
    (hdis : ∀ C ∈ s, ∀ D ∈ s, C ≠ D → Disjoint C D)
    (hfront : frontier U = ⋃ C ∈ s, C) {p : ℂ} (hp : p ∈ frontier U) :
    ∃ (H : ℂ ≃ₜ Plane) (r : ℝ), 0 < r ∧ r ≤ 1 / 2 ∧ H p = Plane.mk 1 0 ∧
      ((∀ x ∈ Plane.openSquare (Plane.mk 1 0) r,
          H.symm x ∈ closure U ↔ x 0 ≤ 1) ∨
       (∀ x ∈ Plane.openSquare (Plane.mk 1 0) r,
          H.symm x ∈ closure U ↔ 1 ≤ x 0)) := by
  classical
  obtain ⟨C, hCs, hpC⟩ := mem_iUnion₂.mp (hfront ▸ hp)
  obtain ⟨H, hHC, hHp⟩ := exists_jordan_square_coordinate (hJ C hCs) hpC
  let O := H '' U
  let B := ⋃ D ∈ s.erase C, H '' D
  have hBc : IsClosed B := (s.erase C).finite_toSet.isClosed_biUnion
    (fun D hD => ((hJ D (Finset.mem_erase.mp hD).2).isCompact.image H.continuous).isClosed)
  have hqB : Plane.mk 1 0 ∉ B := by
    intro hq
    obtain ⟨D, hD, x, hxD, hxq⟩ := mem_iUnion₂.mp hq
    have hxp : x = p := H.injective (hxq.trans hHp.symm)
    have hDC := Finset.mem_erase.mp hD
    exact disjoint_left.mp (hdis C hCs D hDC.2 hDC.1.symm) hpC (hxp ▸ hxD)
  obtain ⟨r, hr, hrh, hRB⟩ := Plane.exists_openSquare_subset hBc.isOpen_compl hqB
    (by norm_num : (0 : ℝ) < 1 / 2)
  have hflat : ∀ x ∈ Plane.openSquare (Plane.mk 1 0) r,
      x ∈ frontier O ↔ x 0 = 1 := by
    intro x hxR
    have hsx := supNorm_eq_first_near_square_edge hrh hxR
    have hlocal : x ∈ frontier O ↔ x ∈ Schoenflies.modelCurve := by
      rw [← H.image_frontier, hfront]
      constructor
      · rintro ⟨z, hz, rfl⟩
        obtain ⟨D, hDs, hzD⟩ := mem_iUnion₂.mp hz
        by_cases hDC : D = C
        · exact hHC ▸ mem_image_of_mem H (hDC ▸ hzD)
        · exact (hRB hxR (mem_iUnion₂.mpr
            ⟨D, Finset.mem_erase.mpr ⟨hDC, hDs⟩, z, hzD, rfl⟩)).elim
      · intro hx
        obtain ⟨z, hzC, rfl⟩ := hHC.symm ▸ hx
        exact ⟨z, mem_iUnion₂.mpr ⟨C, hCs, hzC⟩, rfl⟩
    simpa only [Schoenflies.modelCurve, mem_ofPred_eq, hsx] using hlocal
  have hq : Plane.mk 1 0 ∈ frontier O := by
    rw [← hHp, ← H.image_frontier]
    exact mem_image_of_mem H hp
  have hOc : IsPreconnected O := (hUc.image H H.continuous.continuousOn).isPreconnected
  have hsign := hOc.mapsTo_Ioi_or_Iio
    (((Plane.continuous_coord 0).abs.max (Plane.continuous_coord 1).abs).sub
      continuous_const).continuousOn
    (show ∀ x ∈ O, Plane.supNorm x - 1 ≠ 0 from by
      intro x hxO heq
      have hxM : x ∈ Schoenflies.modelCurve := by
        change Plane.supNorm x = 1
        linarith
      obtain ⟨z, hzU, rfl⟩ := hxO
      have hzC : z ∈ C := H.injective.mem_set_image.mp (hHC.symm ▸ hxM)
      have hzf : z ∈ frontier U := hfront.symm ▸ mem_iUnion₂.mpr ⟨C, hCs, hzC⟩
      exact hzf.2 (hU.interior_eq.symm ▸ hzU))
  have hside : (∀ x ∈ O ∩ Plane.openSquare (Plane.mk 1 0) r, x 0 < 1) ∨
      (∀ x ∈ O ∩ Plane.openSquare (Plane.mk 1 0) r, 1 < x 0) := by
    rcases hsign with hpos | hneg
    · right
      intro x hx
      have hxpos := hpos hx.1
      change 0 < Plane.supNorm x - 1 at hxpos
      rw [supNorm_eq_first_near_square_edge hrh hx.2] at hxpos
      linarith
    · left
      intro x hx
      have hxneg := hneg hx.1
      change Plane.supNorm x - 1 < 0 at hxneg
      rw [supNorm_eq_first_near_square_edge hrh hx.2] at hxneg
      linarith
  have hmem (x : Plane) : x ∈ closure O ↔ H.symm x ∈ closure U := by
    rw [← H.image_closure]
    constructor
    · rintro ⟨z, hz, rfl⟩
      simpa only [H.symm_apply_apply] using hz
    · intro hx
      exact ⟨H.symm x, hx, H.apply_symm_apply x⟩
  refine ⟨H, r, hr, hrh, hHp, ?_⟩
  rcases closure_half_square_of_flat_frontier (H.isOpenMap U hU) hr hq hflat hside with hl | hr
  · left
    intro x hx
    exact (hmem x).symm.trans (hl x hx)
  · right
    intro x hx
    exact (hmem x).symm.trans (hr x hx)

end MCWDClassification
