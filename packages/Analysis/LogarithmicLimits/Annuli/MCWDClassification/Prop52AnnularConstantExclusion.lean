module
public import MCWDClassification.Prop52CompactTargetSelection
public import TauCeti.Analysis.Normed.Module.FilledHull
public import Mathlib.Analysis.Convex.Topology

/-! Filled-hull separation excludes nonzero constant limits on a central
circle in the classical annular compactness argument. This uses the
existing Tau Ceti filled-hull inclusion in the closed convex hull. -/
@[expose] public section
open Set Filter Metric
open scoped Topology
noncomputable section
namespace MCWDClassification

/-- A nonempty set contained in a sufficiently small ball around a nonzero
point cannot have zero in its filled hull. -/
theorem zero_not_mem_filledHull_of_subset_small_ball {K : Set ℂ} (hK : K.Nonempty)
    {b : ℂ} (hb : b ≠ 0) (hsub : K ⊆ closedBall b (‖b‖ / 2)) :
    (0 : ℂ) ∉ TauCeti.filledHull K := by
  intro h0
  have hh : TauCeti.filledHull K ⊆ closedBall b (‖b‖ / 2) :=
    (TauCeti.filledHull_subset_closedConvexHull hK).trans
      (closedConvexHull_min hsub (convex_closedBall b _) isClosed_closedBall)
  have h := hh h0
  rw [mem_closedBall, dist_zero_left] at h
  have hbpos : 0 < ‖b‖ := norm_pos_iff.mpr hb
  linarith

/-- Filled-hull separation at zero is incompatible with uniform convergence
on the marked nonempty set to a nonzero constant. -/
theorem constant_eq_zero_of_uniform_limit_filledHull_separation
    {X : Type*} {f : ℕ → X → ℂ} {K : Set X} (hK : K.Nonempty) {b : ℂ}
    (hconv : TendstoUniformlyOn f (fun _ => b) atTop K)
    (hsep : ∀ᶠ n in atTop, (0 : ℂ) ∈ TauCeti.filledHull (f n '' K)) : b = 0 := by
  by_contra hb
  have hbpos : 0 < ‖b‖ / 2 := by exact half_pos (norm_pos_iff.mpr hb)
  have hc := (Metric.tendstoUniformlyOn_iff.mp hconv) (‖b‖ / 2) hbpos
  obtain ⟨n, hn, hs⟩ := (hc.and hsep).exists
  apply zero_not_mem_filledHull_of_subset_small_ball (hK.image (f n)) hb ?_ hs
  rintro y ⟨x, hx, rfl⟩
  exact mem_closedBall.mpr (by simpa only [dist_comm] using (hn x hx).le)

end MCWDClassification

