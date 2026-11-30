module
public import MCWDClassification.JordanPlaneNormalization

@[expose] public section
open Set Schoenflies
open scoped Topology
namespace MCWDClassification

/-- Compactness gives a slightly enlarged model square inside every open
neighbourhood of the closed unit square. -/
theorem exists_larger_closedSquare_subset_open
    {W : Set Plane} (hW : IsOpen W) (hKW : Plane.closedSquare 0 1 ⊆ W) :
    ∃ r : ℝ, 1 < r ∧ Plane.closedSquare 0 r ⊆ W := by
  let n : Set (ℝ × Plane) := (fun p : ℝ × Plane => p.1 • p.2) ⁻¹' W
  have hn : IsOpen n := hW.preimage (continuous_fst.smul continuous_snd)
  have hprod : ({1} : Set ℝ) ×ˢ Plane.closedSquare 0 1 ⊆ n := by
    rintro ⟨t, x⟩ ⟨ht, hx⟩
    have ht' : t = 1 := mem_singleton_iff.mp ht
    simpa [n, ht'] using hKW hx
  obtain ⟨A, B, hA, _, h1A, hKB, hAB⟩ :=
    generalized_tube_lemma isCompact_singleton (isCompact_closedSquare 0 1) hn hprod
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hA 1 (h1A (mem_singleton 1))
  let r : ℝ := 1 + ε / 2
  have hr1 : 1 < r := by dsimp [r]; linarith
  have hr : 0 < r := lt_trans zero_lt_one hr1
  have hrA : r ∈ A := by
    apply hball
    change dist r 1 < ε
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hr1)]
    dsimp [r]
    linarith
  refine ⟨r, hr1, ?_⟩
  intro x hx
  have hscale : Plane.supDist (r⁻¹ • x) 0 = r⁻¹ * Plane.supDist x 0 := by
    simp [Plane.supDist, Plane.supNorm, PiLp.smul_apply, abs_mul,
      abs_of_pos (inv_pos.mpr hr), mul_max_of_nonneg _ _ (inv_nonneg.mpr hr.le)]
  have hy : r⁻¹ • x ∈ Plane.closedSquare 0 1 := by
    change Plane.supDist (r⁻¹ • x) 0 ≤ 1
    rw [hscale]
    calc
      r⁻¹ * Plane.supDist x 0 ≤ r⁻¹ * r :=
        mul_le_mul_of_nonneg_left hx (inv_nonneg.mpr hr.le)
      _ = 1 := inv_mul_cancel₀ hr.ne'
  have hout := hAB (show (r, r⁻¹ • x) ∈ A ×ˢ B from ⟨hrA, hKB hy⟩)
  change r • (r⁻¹ • x) ∈ W at hout
  simpa only [smul_inv_smul₀ hr.ne'] using hout

end MCWDClassification
