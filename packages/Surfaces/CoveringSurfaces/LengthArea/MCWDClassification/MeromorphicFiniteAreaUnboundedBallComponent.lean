module
public import MCWDClassification.MeromorphicInfiniteBallComponents
public import MCWDClassification.MeromorphicOuterBallComponents

@[expose] public section
noncomputable section
open Set Filter Function Metric MeasureTheory Bornology
open scoped Topology OnePoint ENNReal
namespace WanderingDynamics.PlaneMeromorphicMap
open MCWDClassification

/-- The finite-component branch of the published cluster proof. An actual
infinity-cluster point forces one marked ball-preimage component to be
unbounded when there are only finitely many actual components. -/
theorem exists_unbounded_ball_preimage_component_of_infinity_cluster
    (f : PlaneMeromorphicMap) {z : ℂ} (_hz : z ∈ f.fatouSet) (n : ℕ) {b : ℂ} {r : ℝ}
    (hr : 0 < r)
    (hcl : (b : OnePoint ℂ) ∈ TauCeti.clusterSetOn
      (fun q : OnePoint ℂ => q.elim (∞ : OnePoint ℂ)
        (FunctionTheory.meromorphicSphereValue f.representative))
      (((↑) : ℂ → OnePoint ℂ) '' (f.forwardComponent z n : Set ℂ)) ∞)
    (hfinite : {A : Set ℂ | ∃ a ∈ (f.forwardComponent z n : Set ℂ) ∩
      f.regularPreimage (ball b r), A = connectedComponentIn (f.regularPreimage (ball b r)) a}.Finite) :
    ∃ a ∈ (f.forwardComponent z n : Set ℂ) ∩ f.regularPreimage (ball b r),
      ¬ IsBounded (connectedComponentIn (f.regularPreimage (ball b r)) a) := by
  let C : Set (Set ℂ) := {A | ∃ a ∈ (f.forwardComponent z n : Set ℂ) ∩
    f.regularPreimage (ball b r), A = connectedComponentIn (f.regularPreimage (ball b r)) a}
  by_contra h
  push Not at h
  have hbounded : IsBounded (⋃₀ C) := (isBounded_sUnion hfinite).mpr (by
    rintro A ⟨a,ha,rfl⟩
    exact h a ha)
  have hH : ∀ x ∈ (f.forwardComponent z n : Set ℂ),
      (fun q : OnePoint ℂ => q.elim (∞ : OnePoint ℂ)
        (FunctionTheory.meromorphicSphereValue f.representative)) (x : OnePoint ℂ) =
        (f.representative x : OnePoint ℂ) := by
    intro x hx
    exact FunctionTheory.meromorphicSphereValue_of_analytic
      (f.fatouSet_subset_validOrbitSet
        (f.fatouComponent_subset_fatouSet ((f.representative^[n]) z) hx) 0)
  obtain ⟨a,ha,hafar,hfa⟩ := exists_cluster_witness_outside_compact _ _ _ hH hcl
    hbounded.isCompact_closure hr
  have haReg : a ∈ f.regularSet := f.fatouSet_subset_validOrbitSet
    (f.fatouComponent_subset_fatouSet ((f.representative^[n]) z) ha) 0
  have haPre : a ∈ f.regularPreimage (ball b r) := ⟨haReg,hfa⟩
  apply hafar
  apply subset_closure
  exact mem_sUnion.mpr ⟨connectedComponentIn (f.regularPreimage (ball b r)) a,
    ⟨a,⟨ha,haPre⟩,rfl⟩,mem_connectedComponentIn haPre⟩

/-- The SAME actual unbounded connected component meets EVERY source circle
beyond its marked point. These witnesses keep their target-ball values and
need no assumed asymptotic path. -/
theorem ball_preimage_component_meets_all_large_circles_of_not_bounded
    (f : PlaneMeromorphicMap) {a b : ℂ} {r : ℝ}
    (ha : a ∈ f.regularPreimage (ball b r))
    (hnot : ¬ IsBounded (connectedComponentIn (f.regularPreimage (ball b r)) a)) :
    ∀ R : ℝ, ‖a‖ ≤ R → ∃ x ∈ connectedComponentIn (f.regularPreimage (ball b r)) a,
      ‖x‖ = R ∧ f.representative x ∈ ball b r := by
  intro R haR
  have hfar : ∃ w ∈ connectedComponentIn (f.regularPreimage (ball b r)) a, R < ‖w‖ := by
    by_contra h
    push Not at h
    apply hnot
    have hCB : IsBounded (closedBall (0 : ℂ) R) := isBounded_closedBall
    apply hCB.subset
    intro w hw
    simpa only [mem_closedBall,dist_zero_right] using h w hw
  obtain ⟨w,hw,hwR⟩ := hfar
  obtain ⟨x,hx,hxR⟩ := (isConnected_connectedComponentIn_iff.mpr ha).2.intermediate_value
    (mem_connectedComponentIn ha) hw continuous_norm.continuousOn
    (show R ∈ Icc ‖a‖ ‖w‖ from ⟨haR,hwR.le⟩)
  exact ⟨x,hx,hxR,(connectedComponentIn_subset _ _ hx).2⟩

/-- Under the finite-area REDUCTIO hypothesis, actual nonproperness supplies
one fixed unbounded ball-preimage component. Thus EVERY sufficiently large
source circle has a point of this SAME component mapping near one fixed
target-interior value. The infinite-component alternative is discharged
by the already checked a.e.-infinite-fibre area theorem. -/
theorem nonproper_forwardComponent_finite_area_unbounded_ball_component
    (f : PlaneMeromorphicMap) (hn : ¬ ∃ c, ∀ w, f.representative w = c)
    {z : ℂ} (hz : z ∈ f.fatouSet) (n : ℕ)
    (hnp : ¬ IsProperMap (f.forwardComponentMap hn hz n))
    (harea : (∫⁻ x in (f.forwardComponent z n : Set ℂ), ENNReal.ofReal
      ((NoWanderingDomains.sphericalDeriv
        (FunctionTheory.meromorphicSphereValue f.representative) x)^2)) ≠ (⊤ : ℝ≥0∞)) :
    ∃ b ∈ (f.forwardComponent z (n+1) : Set ℂ), ∃ r : ℝ, 0 < r ∧
      ball b r ⊆ (f.forwardComponent z (n+1) : Set ℂ) ∧
      closedBall b (2*r) ⊆ (f.forwardComponent z (n+1) : Set ℂ) ∧
      ∃ a ∈ (f.forwardComponent z n : Set ℂ) ∩ f.regularPreimage (ball b r),
        ¬ IsBounded (connectedComponentIn (f.regularPreimage (ball b r)) a) ∧
        ∀ R : ℝ, ‖a‖ ≤ R →
          ∃ x ∈ connectedComponentIn (f.regularPreimage (ball b r)) a,
            ‖x‖ = R ∧ f.representative x ∈ ball b r := by
  obtain ⟨_,b,hb,hcl⟩ := f.nonproper_forwardComponent_infinity_cluster hn hz n hnp
  obtain ⟨c,hc,δ,hδ,hout⟩ := f.fatou_exists_regular_outside_small_target_balls hn hz b
  obtain ⟨ε,hε,hεV⟩ := Metric.isOpen_iff.mp (f.forwardComponent z (n+1)).isOpen b hb
  let r : ℝ := min ε δ / 4
  have hr : 0 < r := div_pos (lt_min hε hδ) (by norm_num)
  have hre : r < ε := by dsimp [r]; linarith [min_le_left ε δ]
  have hrd : r < δ := by dsimp [r]; linarith [min_le_right ε δ]
  have hball := (ball_subset_ball hre.le).trans hεV
  have hmargin : closedBall b (2*r) ⊆ (f.forwardComponent z (n+1) : Set ℂ) :=
    (closedBall_subset_ball (by dsimp [r]; linarith [min_le_left ε δ])).trans hεV
  have hfinite : {A : Set ℂ | ∃ a ∈ (f.forwardComponent z n : Set ℂ) ∩
      f.regularPreimage (ball b r), A = connectedComponentIn (f.regularPreimage (ball b r)) a}.Finite := by
    by_contra hinf
    exact harea (f.forwardComponent_spherical_area_eq_top_of_infinite_ball_components
      hn hz n hr hball hc (hout r hrd) hinf)
  obtain ⟨a,ha,hunbounded⟩ := f.exists_unbounded_ball_preimage_component_of_infinity_cluster hz n hr hcl hfinite
  exact ⟨b,hb,r,hr,hball,hmargin,a,ha,hunbounded,
    f.ball_preimage_component_meets_all_large_circles_of_not_bounded ha.2 hunbounded⟩

end WanderingDynamics.PlaneMeromorphicMap
