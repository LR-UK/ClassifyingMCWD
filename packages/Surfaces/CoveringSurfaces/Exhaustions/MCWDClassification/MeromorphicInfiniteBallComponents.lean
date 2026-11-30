module
public import MCWDClassification.ConullDisjointSourceFibres
public import MCWDClassification.MeromorphicBallComponentSourceContainment
public import MCWDClassification.MeromorphicBallComponentConullImage
public import MCWDClassification.MeromorphicInfiniteFibreSphericalArea

@[expose] public section
open Set Filter Topology Metric MeasureTheory Complex Function
open scoped Real ENNReal
noncomputable section
namespace WanderingDynamics.PlaneMeromorphicMap
open MCWDClassification

/-- Tsuji's actual infinitely-many-component branch. Distinct components
are selected from the intrinsic set of actual marked ball preimages. Their
pairwise disjointness, source containment, conull images and actual target
fibre witnesses are all derived; no finite/countable atlas is supplied. -/
theorem forwardComponent_ae_infinite_fibres_of_infinite_ball_components
    (f : PlaneMeromorphicMap) (hn : ¬ ∃ c, ∀ w, f.representative w = c)
    {z : ℂ} (hz : z ∈ f.fatouSet) (n : ℕ) {b c : ℂ} {R : ℝ}
    (hball : ball b R ⊆ (f.forwardComponent z (n+1) : Set ℂ))
    (hc : AnalyticAt ℂ f.representative c) (hout : f.representative c ∉ closedBall b R)
    (hcomponents : {A : Set ℂ | ∃ a ∈ (f.forwardComponent z n : Set ℂ) ∩
      f.regularPreimage (ball b R), A = connectedComponentIn (f.regularPreimage (ball b R)) a}.Infinite) :
    ∀ᵐ y : ℂ ∂volume.restrict (ball b R),
      {x ∈ (f.forwardComponent z n : Set ℂ) | f.representative x = y}.Infinite := by
  classical
  let C : Set (Set ℂ) := {A | ∃ a ∈ (f.forwardComponent z n : Set ℂ) ∩
    f.regularPreimage (ball b R), A = connectedComponentIn (f.regularPreimage (ball b R)) a}
  let e : ℕ ↪ C := hcomponents.natEmbedding C
  have hchoose (k : ℕ) : ∃ a ∈ (f.forwardComponent z n : Set ℂ) ∩
      f.regularPreimage (ball b R), (e k : Set ℂ) =
        connectedComponentIn (f.regularPreimage (ball b R)) a := (e k).property
  choose a ha heq using hchoose
  have hAU (k : ℕ) : (e k : Set ℂ) ⊆ (f.forwardComponent z n : Set ℂ) := by
    rw [heq k]
    exact f.ball_preimage_component_subset_forwardComponent hn hz n hball (ha k).1
  have hpair : Pairwise (fun i j : ℕ => Disjoint (e i : Set ℂ) (e j : Set ℂ)) := by
    intro i j hij
    apply disjoint_left.mpr
    intro w hwi hwj
    have hwi' := hwi
    have hwj' := hwj
    rw [heq i] at hwi'
    rw [heq j] at hwj'
    have hcc : connectedComponentIn (f.regularPreimage (ball b R)) (a i) =
        connectedComponentIn (f.regularPreimage (ball b R)) (a j) :=
      (connectedComponentIn_eq hwi').trans (connectedComponentIn_eq hwj').symm
    have he : (e i : Set ℂ) = (e j : Set ℂ) := (heq i).trans (hcc.trans (heq j).symm)
    exact hij (e.injective (Subtype.ext he))
  have hAE (k : ℕ) : ∀ᵐ y : ℂ ∂volume.restrict (ball b R),
      ∃ x ∈ (e k : Set ℂ), f.representative x = y := by
    rw [heq k]
    exact f.ball_preimage_component_ae_target_has_preimage (ha k).2 hc hout
  exact ae_infinite_fibres_of_disjoint_conull_source_carriers f.representative
    (f.forwardComponent z n) (fun k => (e k : Set ℂ))
    (volume.restrict (ball b R)) hAU hpair hAE

/-- The preceding genuine infinite-fibre branch supplies infinite ACTUAL
source spherical area through the already checked noninjective area formula.
This does not assert nonproperness always gives infinitely many components. -/
theorem forwardComponent_spherical_area_eq_top_of_infinite_ball_components
    (f : PlaneMeromorphicMap) (hn : ¬ ∃ c, ∀ w, f.representative w = c)
    {z : ℂ} (hz : z ∈ f.fatouSet) (n : ℕ) {b c : ℂ} {R : ℝ} (hR : 0 < R)
    (hball : ball b R ⊆ (f.forwardComponent z (n+1) : Set ℂ))
    (hc : AnalyticAt ℂ f.representative c) (hout : f.representative c ∉ closedBall b R)
    (hcomponents : {A : Set ℂ | ∃ a ∈ (f.forwardComponent z n : Set ℂ) ∩
      f.regularPreimage (ball b R), A = connectedComponentIn (f.regularPreimage (ball b R)) a}.Infinite) :
    (∫⁻ x in (f.forwardComponent z n : Set ℂ), ENNReal.ofReal ((NoWanderingDomains.sphericalDeriv
      (FunctionTheory.meromorphicSphereValue f.representative) x)^2)) = ∞ := by
  have hAE := f.forwardComponent_ae_infinite_fibres_of_infinite_ball_components hn hz n hball hc hout hcomponents
  have hglobal : ∀ᵐ y : ℂ ∂volume, y ∈ ball b R →
      {x ∈ (f.forwardComponent z n : Set ℂ) | f.representative x = y}.Infinite :=
    (ae_restrict_iff' isOpen_ball.measurableSet).mp hAE
  have hreg : (f.forwardComponent z n : Set ℂ) ⊆ f.regularSet := by
    intro x hx
    exact f.fatouSet_subset_validOrbitSet
      (f.fatouComponent_subset_fatouSet ((f.representative^[n]) z) hx) 0
  exact f.spherical_area_eq_top_of_ae_infinite_fibres hn (f.forwardComponent z n) hreg
    isOpen_ball (nonempty_ball.mpr hR) hglobal

/-- The complete infinitely-many-component case for actual nonconstant
Fatou maps and all sufficiently small target radii. The ordinary exterior
continuity point is derived once; no inner/range/valence/area conclusion is
an extra premise. The remaining finite-component case stays separate. -/
theorem forwardComponent_small_ball_infinite_components_area_top
    (f : PlaneMeromorphicMap) (hn : ¬ ∃ c, ∀ w, f.representative w = c)
    {z : ℂ} (hz : z ∈ f.fatouSet) (n : ℕ) (b : ℂ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ R : ℝ, 0 < R → R < ε →
      ball b R ⊆ (f.forwardComponent z (n+1) : Set ℂ) →
      {A : Set ℂ | ∃ a ∈ (f.forwardComponent z n : Set ℂ) ∩ f.regularPreimage (ball b R),
        A = connectedComponentIn (f.regularPreimage (ball b R)) a}.Infinite →
      (∫⁻ x in (f.forwardComponent z n : Set ℂ), ENNReal.ofReal ((NoWanderingDomains.sphericalDeriv
        (FunctionTheory.meromorphicSphereValue f.representative) x)^2)) = ∞ := by
  obtain ⟨c,hc,ε,hε,hout⟩ := f.fatou_exists_regular_outside_small_target_balls hn hz b
  exact ⟨ε,hε,fun R hR hsmall hball hcomponents =>
    f.forwardComponent_spherical_area_eq_top_of_infinite_ball_components hn hz n hR hball hc
      (hout R hsmall) hcomponents⟩

end WanderingDynamics.PlaneMeromorphicMap
