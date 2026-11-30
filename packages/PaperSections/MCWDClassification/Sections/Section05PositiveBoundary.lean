module
public import MCWDClassification.Section5CoverRadialGreenZero

@[expose] public section
set_option backward.isDefEq.respectTransparency false
open Set Filter Complex RiemannDynamics AreaDeficit.Surfaces MeasureTheory
open scoped Topology Manifold ContDiff
noncomputable section
namespace MCWDClassification

/-- Proposition 5.4 (positive boundary and non-tangential end limits).
Positive boundary is expressed by existence of the Perron Green function at
every pole. Almost every boundary direction is parametrised by the real angle
of `circleMap 0 1`, with Lebesgue measure. For each such direction, one end
works for every fixed Stolz bound. No genus-zero hypothesis is imposed. -/
theorem theorem_5_4 (F : HyperbolicSystem)
    (hF : ¬ F.InfinitesimallyContracting) (hthin : F.EssentiallyThin) :
    (∀ n : ℕ, ∀ q : F.U n, HasGreenFunction q) ∧
      ∀ n : ℕ, ∀ p : DiscCover (F.U n), ∀ᵐ θ : ℝ,
        ∃ e : SurfaceEnd (F.U n), ∀ C : ℝ, 0 ≤ C →
          SurfaceEnd.TendsToEndAlong p.projection (stolzApproach (circleMap 0 1 θ) C) e := by
  refine ⟨F.hasGreenFunction_of_thin_noncontracting hF hthin, ?_⟩
  intro n p
  let : NoncompactSpace (F.U n) := F.noncompact_of_thin_noncontracting hF hthin n
  exact MCWDClassification.DiscCover.ae_stolz_end_of_hasGreenFunction p
    (F.hasGreenFunction_of_thin_noncontracting hF hthin n (p.projection discZero))

end MCWDClassification
