module
public import MCWDClassification.Prop52DiscUnivalentSphericalSelection
public import MCWDClassification.Prop52OpenDomainSphericalHurwitz
public import MCWDClassification.Prop52OpenDomainFiniteChart
public import MCWDClassification.TranslationExponentialImage
public import MCWDClassification.TranslationExponentialTopology
public import Mathlib.Analysis.Complex.Convex

@[expose] public section
open Set Filter Metric Function Complex OnePoint
open scoped Topology
noncomputable section
namespace MCWDClassification
open NoWanderingDomains

/-- The punctured unit disc is preconnected via the already checked
half-plane exponential covering, rather than a new topological argument. -/
theorem prop52_punctured_unit_disc_preconnected :
    IsPreconnected (ball (0 : ℂ) 1 \ {0}) := by
  have heq : ball (0 : ℂ) 1 \ {0} = {w : ℂ | 0 < ‖w‖ ∧ ‖w‖ < 1} := by
    ext w
    simp only [Set.mem_sdiff,mem_ball,dist_zero_right,mem_singleton_iff,norm_pos_iff,mem_ofPred_eq]
    exact and_comm
  rw [heq,←translationExp_image_halfPlane 1 zero_lt_one]
  exact (convex_halfSpace_im_gt (0 : ℝ)).isPreconnected.image _
    (differentiable_translationExp 1).continuous.continuousOn

/-- Nonconstant spherical limits of the raw holomorphic disc maps remain
finite at every punctured-disc point. This is actual compact-local Hurwitz. -/
theorem prop52_finite_disc_spherical_limit
    (f : ℕ → ℂ → ℂ) (hf : ∀ n, DifferentiableOn ℂ (f n) (ball 0 1))
    (g : C(((ball (0 : ℂ) 1 \ {0}) : Set ℂ), OnePoint ℂ))
    (hconv : TendstoLocallyUniformly
      (fun n (z : ((ball (0 : ℂ) 1 \ {0}) : Set ℂ)) => ((f n z : ℂ) : OnePoint ℂ)) g atTop)
    (hnc : ∀ p : OnePoint ℂ, ¬ ∀ z, g z = p) :
    ∀ z, g z ≠ ∞ := by
  classical
  let U : Set ℂ := ball 0 1 \ {0}
  have hU : IsOpen U := isOpen_ball.sdiff isClosed_singleton
  let G : ℂ → OnePoint ℂ := fun z => if hz : z ∈ U then g ⟨z,hz⟩ else ((0 : ℂ) : OnePoint ℂ)
  have hGz (z : U) : G z = g z := by
    simp only [G,dite_eq_left z.2]
    rfl
  have hGeq : G ∘ (Subtype.val : U → ℂ) = g := funext hGz
  have hGc : ContinuousOn G U := by
    rw [continuousOn_iff_continuous_domRestrict]
    change Continuous (G ∘ (Subtype.val : U → ℂ))
    rw [hGeq]
    exact g.continuous
  have hFG : TendstoLocallyUniformlyOn (fun n z => ((f n z : ℂ) : OnePoint ℂ)) G atTop U := by
    rw [tendstoLocallyUniformlyOn_iff_tendstoLocallyUniformly_comp_coe,hGeq]
    exact hconv
  have hF : ∀ᶠ n in atTop, SphereHolomorphicOn (fun z => ((f n z : ℂ) : OnePoint ℂ)) U :=
    .of_forall fun n => ((hf n).mono inter_subset_left).sphereHolomorphicOn hU
  have hh := prop52_spherical_hurwitz_infty_on_open hU prop52_punctured_unit_disc_preconnected
    hGc hFG hF (fun _ _ _ => .of_forall fun _ _ _ => OnePoint.coe_ne_infty _)
  have hfin : ∀ z ∈ U, G z ≠ ∞ := hh.resolve_right (by
    intro hall
    apply hnc ∞
    intro z
    rw [←hGz]
    exact hall z z.2)
  intro z
  rw [←hGz]
  exact hfin z z.2
end MCWDClassification


