module
/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
/- Selected original ConeHalfSpace; Apache-2.0.
Pinned qinz1yang/differential-geometry bafefb7ce5ce7e40417641d67e6e95727b7bba1f.
Original selected statements and proof bodies retained. -/
public import MCWDClassification.SurfaceConeHalfSpacePort

@[expose] public section
open Set Topology
namespace DifferentialGeometry.Topology.PiecewiseLinear
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem coneComplex_space_inter_eq_of_affine_halfSpaces [DecidableEq E]
    {ι : Type*} [Nonempty ι] (A : ι → E →ᵃ[ℝ] ℝ)
    {L : Geometry.SimplicialComplex ℝ E} {S : Set E} (hLS : L.space ⊆ S)
    (hnonneg : ∀ x ∈ S, ∀ i, 0 ≤ A i x)
    (hzero : ∀ x ∈ L.space, ∃ i, A i x = 0)
    {q : E} (hq : IsConeBase q L) (hqA : ∀ i, A i q < 0) :
    (coneComplex hq).space ∩ S = L.space := by
  apply Subset.antisymm
  · rintro x ⟨hxQ, hxS⟩
    have hxA : ∀ i, 0 ≤ A i x := hnonneg x hxS
    rcases (mem_coneComplex_space_iff hq).mp hxQ with rfl | ⟨z, hz, t, ht, ht', rfl⟩
    · obtain ⟨i⟩ := ‹Nonempty ι›
      exact (not_lt_of_ge (hxA i) (hqA i)).elim
    · obtain ⟨i, hi⟩ := hzero z hz
      have h := hxA i
      rw [affineMap_apply_add_smul_sub, hi] at h
      have ht1 : t = 1 := by nlinarith [hqA i]
      simpa only [ht1, one_smul, add_sub_cancel] using hz
  · exact fun x hx => ⟨space_subset_coneComplex_space hq hx, hLS hx⟩

theorem coneComplex_space_inter_of_affine_halfSpaces [DecidableEq E]
    {ι : Type*} [Nonempty ι] (A : ι → E →ᵃ[ℝ] ℝ)
    {L : Geometry.SimplicialComplex ℝ E}
    (hnonneg : ∀ x ∈ L.space, ∀ i, 0 ≤ A i x)
    (hzero : ∀ x ∈ L.space, ∃ i, A i x = 0)
    {p q : E} (hp : IsConeBase p L) (hq : IsConeBase q L)
    (hpA : ∀ i, 0 ≤ A i p) (hqA : ∀ i, A i q < 0) :
    (coneComplex hp).space ∩ (coneComplex hq).space = L.space := by
  rw [inter_comm]
  apply coneComplex_space_inter_eq_of_affine_halfSpaces A (space_subset_coneComplex_space hp)
    (hzero := hzero) (hq := hq) (hqA := hqA)
  intro x hx i
  rcases (mem_coneComplex_space_iff hp).mp hx with rfl | ⟨z, hz, t, ht, ht', rfl⟩
  · exact hpA i
  · rw [affineMap_apply_add_smul_sub]
    nlinarith [hpA i, hnonneg z hz i, mul_nonneg (sub_nonneg.mpr ht') (hpA i),
      mul_nonneg ht.le (hnonneg z hz i)]

end DifferentialGeometry.Topology.PiecewiseLinear

#print axioms DifferentialGeometry.Topology.PiecewiseLinear.coneComplex_space_inter_eq_of_affine_halfSpaces
#print axioms DifferentialGeometry.Topology.PiecewiseLinear.coneComplex_space_inter_of_affine_halfSpaces
