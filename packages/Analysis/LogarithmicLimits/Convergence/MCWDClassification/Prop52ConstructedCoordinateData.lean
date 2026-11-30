module
public import MCWDClassification.Prop52ActualCoordinateInverseStability
public import MCWDClassification.Prop52ActualOrbitCoordinateLimits

@[expose] public section
open Set Function Filter Metric AreaDeficit.Surfaces
open scoped Topology Manifold
noncomputable section
namespace MCWDClassification.PreferredDiscLift

/-- Technical output of the full-coordinate construction in Proposition5.2.
All fields are proved by exists_prop52FullCoordinateData below. This record
keeps the actual same maps and generators available when constructing planar
annulus preimages; it is not an additional hypothesis in the source theorem. -/
structure Prop52FullCoordinateData
    {F : HyperbolicSystem} {z : F.U 0} {P : PreferredDiscLift F z}
    {G : ℕ → unitDisc → unitDisc} {H : ClosedSubgroup DiscAut}
    {c : C(unitDisc, ℂ)} (A : AnnularCoordinateData P G H c) where
  generator : ∀ n, discDeckGroup (P.cover (n + A.cutoff))
  generator_ne : ∀ n, generator n ≠ 1
  generator_limit : Tendsto (fun n => (generator n).val) atTop (𝓝 1)
  generator_minimum : ∀ n (χ : discDeckGroup (P.cover (n + A.cutoff))), χ ≠ 1 →
    ‖((generator n).val.val discZero : ℂ)‖ ≤ ‖(χ.val.val discZero : ℂ)‖
  coordinate : ℕ → ℂ → ℂ
  analytic : ∀ n, AnalyticOnNhd ℂ (coordinate n) (ball 0 1)
  injective : ∀ n, InjOn (coordinate n) (ball 0 1)
  zero : ∀ n, coordinate n 0 = 0
  image : ∀ n,
    coordinate n '' ball (0 : ℂ) 1 = {w : ℂ | -1 < w.im} ∨
      ∃ height : ℝ, 0 < height ∧ coordinate n '' ball (0 : ℂ) 1 =
        {w : ℂ | -1 < w.im ∧ w.im < height}
  limit : TendstoLocallyUniformly (fun n (v : unitDisc) => coordinate n v)
    (fun v : unitDisc => (c v - c discZero) / ((c discZero).im : ℂ)) atTop
  period : ℕ → ℝ
  period_limit : Tendsto period atTop (𝓝 0)
  translation : ∀ᶠ n in atTop, 0 < period n ∧ ∀ v : unitDisc,
    coordinate n ((generator n).val.val v) = coordinate n v + (period n : ℂ)
  compact_inverse : ∀ K : Set unitDisc, IsCompact K → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ n in atTop, ∀ a ∈ K, ∃ b : unitDisc,
      coordinate n b = (c a - c discZero) / ((c discZero).im : ℂ) ∧ dist a b < ε

namespace AnnularCoordinateData

/-- Both actual limit branches construct the retained full coordinates,
positive minimizing periods and compact inverse control together. -/
theorem exists_prop52FullCoordinateData
    {F : HyperbolicSystem} {z : F.U 0} {P : PreferredDiscLift F z}
    {G : ℕ → unitDisc → unitDisc} {H : ClosedSubgroup DiscAut}
    {c : C(unitDisc, ℂ)} (A : AnnularCoordinateData P G H c)
    (hc : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) c)
    (hgeom : EventuallyGeometricallyConverges
      (fun n => (discDeckGroup (P.cover n) : Set DiscAut)) (H : Set DiscAut)) :
    Nonempty (Prop52FullCoordinateData A) := by
  obtain ⟨δ, f, t, hδne, hδlim, hδmin, hf, hconv, ht, hshift⟩ :=
    A.prop52_exists_retained_normalized_full_coordinates hc hgeom
  exact ⟨{
    generator := δ
    generator_ne := hδne
    generator_limit := hδlim
    generator_minimum := hδmin
    coordinate := f
    analytic := fun n => (hf n).1
    injective := fun n => (hf n).2.1
    zero := fun n => (hf n).2.2.1
    image := fun n => (hf n).2.2.2
    limit := hconv
    period := t
    period_limit := ht
    translation := hshift
    compact_inverse := A.prop52_actual_coordinate_inverse_stability hc f
      (fun n => (hf n).1) hconv }⟩

end AnnularCoordinateData

namespace Prop52FullCoordinateData

/-- Every data object retains the author's actual compact-orbit height
estimate, derived from its constructed coordinate limit and SAME harmonic u. -/
theorem compact_orbit_heights
    {F : HyperbolicSystem} {z : F.U 0} {P : PreferredDiscLift F z}
    {G : ℕ → unitDisc → unitDisc} {H : ClosedSubgroup DiscAut}
    {c : C(unitDisc, ℂ)} {A : AnnularCoordinateData P G H c}
    (C : Prop52FullCoordinateData A)
    (u : ∀ n, C(F.U n, ℝ))
    (hu : ∀ n a, u n ((P.cover n).projection a) = (c (G n a)).im)
    (hrec : ∀ n x, u n x = u (n + 1) (F.map n x)) :
    ∀ K : Set (F.U 0), IsCompact K → ∃ R : ℝ, 0 < R ∧
      (∀ n x, x ∈ K → ∃ a : unitDisc,
        RiemannDynamics.hyperbolicDistDisk 0 (a : ℂ) ≤ R ∧
        (P.cover (n + A.cutoff)).projection a = F.orbit x (n + A.cutoff)) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ x ∈ K, ∀ a : unitDisc,
        RiemannDynamics.hyperbolicDistDisk 0 (a : ℂ) ≤ R →
        (P.cover (n + A.cutoff)).projection a = F.orbit x (n + A.cutoff) →
        |(C.coordinate n a).im - (u 0 x / u 0 z - 1)| < ε :=
  A.prop52_full_coordinate_heights_on_actual_orbits u hu hrec C.coordinate C.limit

end Prop52FullCoordinateData
end MCWDClassification.PreferredDiscLift
