module
public import MCWDClassification.RadiusDecreaseOnDisc
public import MCWDClassification.PreferredMapCompactInjectivity

@[expose] public section
open Set Function Filter AreaDeficit.Surfaces
open scoped Topology Manifold
noncomputable section
namespace MCWDClassification.PreferredDiscLift

/-- For each fixed radius bound, sufficiently late preferred maps make
all radii below that bound nonincreasing at the next step. This is the
quantified estimate behind the dichotomy at original lines 779--782. -/
theorem eventually_radius_decreases_below_bound
    {F : HyperbolicSystem} {z : F.U 0} (L : PreferredDiscLift F z)
    (hs : Summable (fun i => 1 - F.distortion i z)) (R : ℝ) (hR : 0 ≤ R) :
    ∀ᶠ k in atTop,
      injectivityRadius (L.cover k) ((L.cover k).projection discZero) ≤ ENNReal.ofReal (R / 2) →
      injectivityRadius (L.cover (k + 1)) ((L.cover (k + 1)).projection discZero) ≤
        injectivityRadius (L.cover k) ((L.cover k).projection discZero) := by
  obtain ⟨ψ, hψ⟩ := L.exists_deck_homs
  filter_upwards [L.eventually_map_injOn_hyperbolic_disc hs R] with k hk
  intro hr
  have hn : ¬ SimplyConnectedSpace (F.U k) := by
    intro hconn
    let := hconn
    have he := injectivityRadius_eq_top_of_simplyConnected (L.cover k)
      ((L.cover k).projection discZero)
    rw [he] at hr
    exact ENNReal.ofReal_ne_top (top_le_iff.mp hr)
  exact L.radius_le_of_injOn_hyperbolic_disc k hn (ψ k) (hψ k) R hR hk hr

end MCWDClassification.PreferredDiscLift
