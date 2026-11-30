module
public import TauCeti.Topology.JordanCurve.Basic
public import Schoenflies.JordanClosed

@[expose] public section
open Set Function
namespace MCWDClassification

/-- The circle-based Jordan predicate used for harmonic leaves supplies the
interval-loop predicate of the existing Schoenflies project. -/
theorem schoenflies_jordan_of_tauCeti
    {C : Set Schoenflies.Plane} (hC : TauCeti.IsJordanCurve C) :
    Schoenflies.IsJordanCurve C := by
  obtain ⟨e⟩ := TauCeti.isJordanCurve_iff.mp hC
  let q : ℝ → Circle := fun t => Circle.exp (2 * Real.pi * t)
  have hq : Continuous q := Circle.exp.continuous.comp (continuous_const.mul continuous_id)
  have hqimage : q '' Icc 0 1 = univ := by
    have hex : Circle.exp '' Icc 0 (2 * Real.pi) = univ := by
      simpa only [zero_add, Circle.exp_surjective.range_eq] using
        Circle.periodic_exp.image_Icc Real.two_pi_pos 0
    apply Subset.antisymm (subset_univ _)
    intro v _
    obtain ⟨t, ht, htv⟩ := (hex.symm ▸ mem_univ v)
    refine ⟨t / (2 * Real.pi), ?_, ?_⟩
    · exact ⟨div_nonneg ht.1 Real.two_pi_pos.le,
        (div_le_one Real.two_pi_pos).mpr ht.2⟩
    · dsimp [q]
      rw [mul_div_cancel₀ t (ne_of_gt Real.two_pi_pos)]
      exact htv
  have hqi : InjOn q (Ico 0 1) := by
    intro x hx y hy hxy
    have hx' : 2 * Real.pi * x ∈ Ico 0 (2 * Real.pi) :=
      ⟨mul_nonneg Real.two_pi_pos.le hx.1, by simpa only [mul_one] using mul_lt_mul_of_pos_left hx.2 Real.two_pi_pos⟩
    have hy' : 2 * Real.pi * y ∈ Ico 0 (2 * Real.pi) :=
      ⟨mul_nonneg Real.two_pi_pos.le hy.1, by simpa only [mul_one] using mul_lt_mul_of_pos_left hy.2 Real.two_pi_pos⟩
    have heq := Circle.exp_injOn_Ico (a := 0) (b := 2 * Real.pi)
      (by simp) hx' hy' hxy
    exact mul_left_cancel₀ (ne_of_gt Real.two_pi_pos) heq
  refine ⟨TauCeti.jordanParam e ∘ q, ⟨?_, ?_, ?_⟩, ?_⟩
  · exact ((TauCeti.continuous_jordanParam e).comp hq).continuousOn
  · simp [q, Circle.exp_two_pi]
  · exact (TauCeti.jordanParam_injective e).injOn.comp hqi (mapsTo_univ _ _)
  · change (TauCeti.jordanParam e ∘ q) '' Icc 0 1 = C
    rw [image_comp, hqimage, image_univ, TauCeti.range_jordanParam]

/-- The established Jordan curve theorem applies to the same predicate
used by the harmonic-leaf construction. -/
theorem jordan_curve_isSeparating
    {C : Set Schoenflies.Plane} (hC : TauCeti.IsJordanCurve C) :
    Schoenflies.IsSeparating C :=
  Schoenflies.jordan_curve_theorem (schoenflies_jordan_of_tauCeti hC)

end MCWDClassification
