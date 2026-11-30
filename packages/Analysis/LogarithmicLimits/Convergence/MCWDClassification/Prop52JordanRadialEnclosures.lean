module
public import MCWDClassification.Prop52ComplexJordanSides
public import TauCeti.Analysis.Normed.Module.FilledHull

@[expose] public section
open Set Function Metric
open scoped Topology
noncomputable section
namespace MCWDClassification

/-- Filling a bounded curve does not enlarge its maximum radius. -/
theorem prop52_filledHull_subset_closedBall_of_norm_le
    {C : Set ℂ} (hC : C.Nonempty) (b : ℝ) (hb : ∀ z ∈ C, ‖z‖ ≤ b) :
    TauCeti.filledHull C ⊆ closedBall (0 : ℂ) b :=
  (TauCeti.filledHull_subset_closedConvexHull hC).trans
    (closedConvexHull_min (fun z hz => mem_closedBall_zero_iff.mpr (hb z hz))
      (convex_closedBall (0 : ℂ) b) isClosed_closedBall)

/-- A circle-free ball around an enclosed zero is on the bounded side
of the curve, by connectedness in its complement. -/
theorem prop52_ball_subset_boundedSide_of_curve_norm_ge
    (C : Set ℂ) (a : ℝ) (ha : 0 < a) (h0 : (0 : ℂ) ∈ prop52BoundedSide C)
    (hC : ∀ z ∈ C, a ≤ ‖z‖) : ball (0 : ℂ) a ⊆ prop52BoundedSide C := by
  have hdis : Disjoint (ball (0 : ℂ) a) C := by
    apply disjoint_left.mpr
    intro z hz hzC
    exact (not_lt_of_ge (hC z hzC)) (mem_ball_zero_iff.mp hz)
  have hball : ball (0 : ℂ) a ⊆ TauCeti.filledHull C :=
    (convex_ball (0 : ℂ) a).isPreconnected.subset_filledHull hdis
      ⟨0, mem_ball_self ha, h0.1⟩
  exact fun z hz => ⟨hball hz, fun hzC => disjoint_left.mp hdis hz hzC⟩

/-- The closed inner ball is filled as well, including the limiting radius. -/
theorem prop52_closedBall_subset_filledHull_of_curve_norm_ge
    {C : Set ℂ} (hC : TauCeti.IsJordanCurve C) (a : ℝ) (ha : 0 < a)
    (h0 : (0 : ℂ) ∈ prop52BoundedSide C) (hbound : ∀ z ∈ C, a ≤ ‖z‖) :
    closedBall (0 : ℂ) a ⊆ TauCeti.filledHull C := by
  have hball := prop52_ball_subset_boundedSide_of_curve_norm_ge C a ha h0 hbound
  rw [← closure_ball (0 : ℂ) ha.ne']
  apply closure_minimal (hball.trans (fun _ h => h.1))
  rw [← prop52_closure_jordan_boundedSide hC]
  exact isClosed_closure

/-- The bounded OPEN side is strictly inside the curve's maximum-radius
ball, even when the boundary bound itself is non-strict. -/
theorem prop52_boundedSide_subset_ball_of_curve_norm_le
    {C : Set ℂ} (hC : TauCeti.IsJordanCurve C) (b : ℝ) (hb : 0 < b)
    (hbound : ∀ z ∈ C, ‖z‖ ≤ b) : prop52BoundedSide C ⊆ ball (0 : ℂ) b := by
  have hsub : prop52BoundedSide C ⊆ closedBall (0 : ℂ) b := by
    intro z hz
    exact prop52_filledHull_subset_closedBall_of_norm_le hC.isConnected.nonempty b hbound hz.1
  have h := (prop52_jordan_boundedSide_open hC).subset_interior_iff.mpr hsub
  simpa only [interior_closedBall (0 : ℂ) hb.ne'] using h

/-- Radial Jordan bounds locate the ACTUAL annular region between its
ordered boundaries. Both outer bounds are strict in the open target; the
inner round annulus is included whenever its radii are correctly ordered. -/
theorem prop52_jordan_annular_radial_enclosures
    {U I O : Set ℂ} (hI : TauCeti.IsJordanCurve I) (hO : TauCeti.IsJordanCurve O)
    (hU : U = prop52BoundedSide O \ TauCeti.filledHull I)
    (h0I : (0 : ℂ) ∈ prop52BoundedSide I) (h0O : (0 : ℂ) ∈ prop52BoundedSide O)
    (r s : ℝ) (hr : 0 < r) (hs : 0 < s)
    (hIb : ∀ z ∈ I, r/4 ≤ ‖z‖ ∧ ‖z‖ ≤ r)
    (hOb : ∀ z ∈ O, s ≤ ‖z‖ ∧ ‖z‖ ≤ 4*s) :
    U ⊆ {z : ℂ | r/4 < ‖z‖ ∧ ‖z‖ < 4*s} ∧
      (r < s → {z : ℂ | r < ‖z‖ ∧ ‖z‖ < s} ⊆ U) := by
  have hinner := prop52_closedBall_subset_filledHull_of_curve_norm_ge hI (r/4)
    (div_pos hr (by norm_num)) h0I (fun z hz => (hIb z hz).1)
  have houter := prop52_boundedSide_subset_ball_of_curve_norm_le hO (4*s)
    (mul_pos (by norm_num) hs) (fun z hz => (hOb z hz).2)
  constructor
  · intro z hz
    rw [hU] at hz
    exact ⟨lt_of_not_ge (fun h => hz.2 (hinner (mem_closedBall_zero_iff.mpr h))),
      mem_ball_zero_iff.mp (houter hz.1)⟩
  · intro _ z hz
    rw [hU]
    refine ⟨prop52_ball_subset_boundedSide_of_curve_norm_ge O s hs h0O
      (fun w hw => (hOb w hw).1) (mem_ball_zero_iff.mpr hz.2), ?_⟩
    intro hzI
    have hbound := prop52_filledHull_subset_closedBall_of_norm_le hI.isConnected.nonempty
      r (fun w hw => (hIb w hw).2) hzI
    exact (not_le_of_gt hz.1) (mem_closedBall_zero_iff.mp hbound)
end MCWDClassification


