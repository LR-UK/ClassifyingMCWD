module
public import MCWDClassification.AnalyticComponentFrontiers
public import MCWDClassification.MeromorphicFiniteTargetCornerRadii
public import MCWDClassification.MeromorphicPolygonalCriticalRadii
public import FunctionTheory.Conformal.AnalyticCircleArc
public import Mathlib.Analysis.Normed.Module.RCLike.Real

@[expose] public section
noncomputable section
open Set Metric Filter Function
open scoped Topology
namespace MCWDClassification

/-- On a cutting circle inside the original open domain, the actual cut
component frontier has the same analytic germ as that circle. -/
theorem radial_cut_frontier_regular_at_domain_point
    {W : Set ℂ} (hW : IsOpen W) (a : ℂ) {R : ℝ} (hR : 0 < R) {p : ℂ}
    (hp : p ∈ frontier (connectedComponentIn (W ∩ ball (0 : ℂ) R) a))
    (hpW : p ∈ W) :
    FunctionTheory.HasRegularAnalyticArcAt
      (frontier (connectedComponentIn (W ∩ ball (0 : ℂ) R) a)) p := by
  have hps := bolsch_radial_cut_relative_frontier_subset_sphere hW a 0 R ⟨hp, hpW⟩
  have harc : FunctionTheory.HasRegularAnalyticArcAt (frontier (ball (0 : ℂ) R)) p := by
    rw [frontier_ball (0 : ℂ) hR.ne']
    exact FunctionTheory.hasRegularAnalyticArcAt_sphere hR hps
  have harcF : FunctionTheory.HasRegularAnalyticArcAt (frontier (W ∩ ball (0 : ℂ) R)) p := by
    rw [inter_comm]
    exact hasRegularAnalyticArcAt_frontier_inter_open hW hpW harc
  exact hasRegularAnalyticArcAt_frontier_connectedComponentIn (hW.inter isOpen_ball) a hp harcF

/-- Strictly inside the cutting disc, the actual component inherits an
analytic germ of the original frontier. -/
theorem radial_cut_frontier_regular_inside_ball
    {W : Set ℂ} (hW : IsOpen W) (a : ℂ) {R : ℝ} {p : ℂ}
    (hp : p ∈ frontier (connectedComponentIn (W ∩ ball (0 : ℂ) R) a))
    (hpB : p ∈ ball (0 : ℂ) R)
    (harc : FunctionTheory.HasRegularAnalyticArcAt (frontier W) p) :
    FunctionTheory.HasRegularAnalyticArcAt
      (frontier (connectedComponentIn (W ∩ ball (0 : ℂ) R) a)) p := by
  exact hasRegularAnalyticArcAt_frontier_connectedComponentIn (hW.inter isOpen_ball) a hp
    (hasRegularAnalyticArcAt_frontier_inter_open isOpen_ball hpB harc)

end MCWDClassification
namespace WanderingDynamics.PlaneMeromorphicMap

/-- A finite ACTUAL exceptional set contains all target-corner preimages
and original-frontier/circle intersections. Away from it, the cut component's
OWN frontier is a regular analytic arc. Corner-fibre finiteness and every
component-frontier germ are proved; no Jordan decomposition is claimed yet. -/
theorem forwardComponent_radial_cut_frontier_analytic_off_finite
    (f : PlaneMeromorphicMap) (hn : ¬ ∃ c, ∀ w, f.representative w = c)
    {z : ℂ} (hz : z ∈ f.fatouSet) (n : ℕ)
    (Ω : Set ℂ) (hΩ : IsOpen Ω) (hΩk : IsCompact (closure Ω))
    (hΩV : closure Ω ⊆ f.forwardComponent z (n + 1)) (a : ℂ)
    {R : ℝ} (hR : 0 < R) (P : Set ℂ) (hP : P.Finite)
    (harcs : ∀ p ∈ (f.forwardComponent z n : Set ℂ) ∩
        f.representative ⁻¹' (frontier Ω \ P),
      FunctionTheory.HasRegularAnalyticArcAt
        ((f.forwardComponent z n : Set ℂ) ∩ f.representative ⁻¹' (frontier Ω \ P)) p)
    (hfinite : (frontier ((f.forwardComponent z n : Set ℂ) ∩ f.representative ⁻¹' Ω) ∩
      sphere (0 : ℂ) R).Finite) :
    let W := (f.forwardComponent z n : Set ℂ) ∩ f.representative ⁻¹' Ω
    let C := connectedComponentIn (W ∩ ball (0 : ℂ) R) a
    ∃ T : Set ℂ, T.Finite ∧ ∀ p ∈ frontier C, p ∉ T →
      FunctionTheory.HasRegularAnalyticArcAt (frontier C) p := by
  let U := (f.forwardComponent z n : Set ℂ)
  let W := U ∩ f.representative ⁻¹' Ω
  let C := connectedComponentIn (W ∩ ball (0 : ℂ) R) a
  let S := U ∩ f.representative ⁻¹' (frontier Ω \ P)
  let T := (closure C ∩ f.representative ⁻¹' P) ∪ (frontier W ∩ sphere (0 : ℂ) R)
  have hcorner : (closure C ∩ f.representative ⁻¹' P).Finite :=
    f.forwardComponent_target_radial_cut_corner_preimages_finite hn hz n Ω hΩk hΩV a R hP
  have hW : IsOpen W := f.forwardComponent_target_preimage_isOpen hz n hΩ
  have hFW : frontier W = U ∩ f.representative ⁻¹' frontier Ω :=
    f.forwardComponent_compact_target_preimage_frontier hn hz n Ω hΩ hΩk hΩV
  refine ⟨T, hcorner.union hfinite, ?_⟩
  intro p hp hpT
  have hpcl : p ∈ closure C := frontier_subset_closure hp
  have hpclW : p ∈ closure W :=
    closure_mono ((connectedComponentIn_subset _ _).trans inter_subset_left) hpcl
  have hpclB : p ∈ closedBall (0 : ℂ) R :=
    closure_minimal ((connectedComponentIn_subset _ _).trans
      (inter_subset_right.trans ball_subset_closedBall)) isClosed_closedBall hpcl
  by_cases hpW : p ∈ W
  · exact MCWDClassification.radial_cut_frontier_regular_at_domain_point hW a hR hp hpW
  have hpfront : p ∈ frontier W := by
    rw [hW.frontier_eq]
    exact ⟨hpclW, hpW⟩
  have hpB : p ∈ ball (0 : ℂ) R := by
    rcases lt_or_eq_of_le (mem_closedBall.mp hpclB) with hlt | heq
    · exact hlt
    · exact (hpT (Or.inr ⟨hpfront, mem_sphere.mpr heq⟩)).elim
  have hpP : f.representative p ∉ P :=
    fun h => hpT (Or.inl ⟨hpcl, h⟩)
  have hpU : p ∈ U ∩ f.representative ⁻¹' frontier Ω := hFW ▸ hpfront
  have hpS : p ∈ S := ⟨hpU.1, hpU.2, hpP⟩
  have hcont : ContinuousAt f.representative p :=
    (f.fatouSet_subset_validOrbitSet
      (f.fatouComponent_subset_fatouSet ((f.representative^[n]) z) hpU.1) 0).continuousAt
  have hnear : ∀ᶠ q in 𝓝 p, f.representative q ∉ P :=
    hcont.preimage_mem_nhds (hP.isClosed.isOpen_compl.mem_nhds hpP)
  have harcW : FunctionTheory.HasRegularAnalyticArcAt (frontier W) p := by
    apply MCWDClassification.hasRegularAnalyticArcAt_congr_nhds (harcs p hpS)
    filter_upwards [hnear] with q hq
    rw [hFW]
    change (q ∈ U ∧ f.representative q ∈ frontier Ω ∧ f.representative q ∉ P) ↔
      q ∈ U ∧ f.representative q ∈ frontier Ω
    simp only [hq, not_false_eq_true, and_true]
  exact MCWDClassification.radial_cut_frontier_regular_inside_ball hW a hp hpB harcW

end WanderingDynamics.PlaneMeromorphicMap
