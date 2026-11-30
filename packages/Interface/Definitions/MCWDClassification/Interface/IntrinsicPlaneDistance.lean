module
public import MCWDClassification.GeometryCompatibility
@[expose] public section
noncomputable section
open Set
open scoped Manifold
namespace MCWDClassification
open AreaDeficit.Surfaces

/-- Intrinsic distance on a plane domain: take the quotient distance from any
holomorphic universal disc covering. The outer infimum removes the choice of
cover. On non-hyperbolic inputs the empty real infimum is zero. -/
def planeHyperbolicDistance (U : Set ℂ) (z w : ℂ) : ℝ :=
  sInf {r : ℝ | ∃ h : IsOpen U, ∃ _hz : z ∈ U, ∃ _hw : w ∈ U,
    ∃ p : DiscCover (⟨U, h⟩ : TopologicalSpace.Opens ℂ),
    r = sInf {d : ℝ | ∃ a b : unitDisc,
      (p.projection a : ℂ) = z ∧ (p.projection b : ℂ) = w ∧
      d = RiemannDynamics.hyperbolicDistDisk (a : ℂ) (b : ℂ)}}

/-- Independence of the universal covering identifies this definition with
the previously checked quotient metric. -/
theorem planeHyperbolicDistance_eq (U : TopologicalSpace.Opens ℂ)
    (p : DiscCover U) (z w : U) :
    planeHyperbolicDistance U z w = coverDistance p z w := by
  have lift_set (q : DiscCover U) :
      {d : ℝ | ∃ a b : unitDisc,
        (q.projection a : ℂ) = (z : ℂ) ∧ (q.projection b : ℂ) = (w : ℂ) ∧
        d = RiemannDynamics.hyperbolicDistDisk (a : ℂ) (b : ℂ)} =
      {d : ℝ | ∃ a b : unitDisc,
        q.projection a = z ∧ q.projection b = w ∧
        d = RiemannDynamics.hyperbolicDistDisk (a : ℂ) (b : ℂ)} := by
    ext d
    simp only [Set.mem_ofPred_eq, Subtype.ext_iff]
  have values :
      {r : ℝ | ∃ h : IsOpen (U : Set ℂ), ∃ hz : (z : ℂ) ∈ (U : Set ℂ),
        ∃ hw : (w : ℂ) ∈ (U : Set ℂ),
        ∃ q : DiscCover (⟨(U : Set ℂ), h⟩ : TopologicalSpace.Opens ℂ),
        r = sInf {d : ℝ | ∃ a b : unitDisc,
          (q.projection a : ℂ) = (z : ℂ) ∧ (q.projection b : ℂ) = (w : ℂ) ∧
          d = RiemannDynamics.hyperbolicDistDisk (a : ℂ) (b : ℂ)}} =
      {coverDistance p z w} := by
    ext r
    constructor
    · rintro ⟨h, hz, hw, q, hr⟩
      change r = coverDistance p z w
      rw [hr, lift_set]
      exact coverDistance_independent q p z w
    · intro hr
      refine ⟨U.isOpen, z.property, w.property, p, ?_⟩
      rw [lift_set]
      exact hr
  unfold planeHyperbolicDistance
  rw [values, csInf_singleton]
end MCWDClassification
