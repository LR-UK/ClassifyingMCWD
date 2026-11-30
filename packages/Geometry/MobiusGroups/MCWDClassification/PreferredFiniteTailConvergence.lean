module
public import MCWDClassification.PreferredLimitDerivativeBounds
public import MCWDClassification.PointedMapsDerivativeRigidity

@[expose] public section
open Set Function Filter Metric AreaDeficit.Surfaces
open scoped Topology Manifold BigOperators
noncomputable section
namespace MCWDClassification.PreferredDiscLift
variable {F : HyperbolicSystem} {z : F.U 0} (L : PreferredDiscLift F z)

/-- The defect of every finite tail product is bounded by the full tail
sum, independently of its length (Lemma 4.3, original line 725). -/
theorem iterate_derivative_defect_le_tail
    (hs : Summable (fun i => 1 - F.distortion i z)) (k n : ℕ) :
    0 ≤ 1 - (deriv (planeExtension (fun u => (liftedDiscIterate L.map k n u : ℂ))) 0).re ∧
    1 - (deriv (planeExtension (fun u => (liftedDiscIterate L.map k n u : ℂ))) 0).re ≤
      ∑' i, (1 - F.distortion (k + i) z) := by
  rw [L.lifted_iterate_derivative, Complex.ofReal_re]
  have htail : Summable (fun i => 1 - F.distortion (k + i) z) := by
    simpa only [Nat.add_comm] using (summable_nat_add_iff k).mpr hs
  constructor
  · exact sub_nonneg.mpr (Finset.prod_le_one₀
      (fun i _ => F.distortion_nonneg (k + i) z)
      (fun i _ => F.distortion_le_one (k + i) z))
  · exact (one_sub_prod_le_sum_defects (fun i => F.distortion (k + i) z)
      (fun i => F.distortion_nonneg (k + i) z)
      (fun i => F.distortion_le_one (k + i) z) n).trans
      (htail.sum_le_tsum (Finset.range n) (fun i _ => F.distortion_defect_nonneg (k + i) z))

/-- Tail derivatives approach one for arbitrary choices of iterate length. -/
theorem selected_iterate_derivatives_tendsto_one
    (hs : Summable (fun i => 1 - F.distortion i z))
    (start len : ℕ → ℕ) (hstart : Tendsto start atTop atTop) :
    Tendsto (fun j => deriv (planeExtension
      (fun u => (liftedDiscIterate L.map (start j) (len j) u : ℂ))) 0) atTop (𝓝 1) := by
  have ht : Tendsto (fun j => ∑' i, (1 - F.distortion (j + i) z)) atTop (𝓝 0) := by
    simpa only [Nat.add_comm] using tendsto_sum_nat_add (fun i => 1 - F.distortion i z)
  have hb := fun j => L.iterate_derivative_defect_le_tail hs (start j) (len j)
  have hd := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (ht.comp hstart)
    (fun j => (hb j).1) (fun j => (hb j).2)
  have hr := (tendsto_const_nhds (x := (1 : ℝ))).sub hd
  simp only [sub_sub_cancel] at hr
  have hc := Complex.continuous_ofReal.continuousAt.tendsto.comp hr
  simpa only [Function.comp_def, L.lifted_iterate_derivative,
    Complex.ofReal_re, sub_zero, Complex.ofReal_one] using hc

/-- The finite tail maps tend to identity for every choice of lengths,
using the same normal-family/Schwarz rigidity argument as Lemma 4.1. -/
theorem selected_iterate_maps_tendsto_id
    (hs : Summable (fun i => 1 - F.distortion i z))
    (start len : ℕ → ℕ) (hstart : Tendsto start atTop atTop) :
    TendstoLocallyUniformlyOn (fun j => planeExtension
      (fun u => (liftedDiscIterate L.map (start j) (len j) u : ℂ)))
      id atTop (ball (0 : ℂ) 1) :=
  pointed_discMaps_tendsto_id_of_derivative_tendsto_one _
    (fun j => (L.pointed_lifted_iterate (start j) (len j)).1)
    (fun j => (L.pointed_lifted_iterate (start j) (len j)).2)
    (L.selected_iterate_derivatives_tendsto_one hs start len hstart)

end MCWDClassification.PreferredDiscLift
