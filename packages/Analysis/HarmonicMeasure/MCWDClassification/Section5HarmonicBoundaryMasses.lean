module
public import MCWDClassification.Section5SameFamilyRadialValues
public import MCWDClassification.Section5ParabolicLowerMass
public import MCWDClassification.Section5NullIntersectionIndicator

@[expose] public section
open Set Filter AreaDeficit.Surfaces MeasureTheory
open scoped Topology Manifold ENNReal
namespace MCWDClassification.PreferredDiscLift

/-- The full-measure assertions for a normalized contraction-coordinate
family require properness but no genus or separation assumption. -/
theorem harmonic_end_masses_without_genus
    {F : HyperbolicSystem} {z : F.U 0} (P : PreferredDiscLift F z)
    (hF : ¬ F.InfinitesimallyContracting) (hthin : F.EssentiallyThin)
    (hp : ∀ n, IsProperMap (F.map n))
    (u : ∀ n, C(F.U n, ℝ))
    (hharm : ∀ n, RiemannDynamics.MHarmonicOn (u n) univ)
    (hnon : ∀ n, ∃ x y, u n x ≠ u n y)
    (hrec : ∀ n x, u n x = u (n + 1) (F.map n x))
    (hdist : ∀ k x y, u k x = u k y ↔
      Tendsto (fun j => (F.shift k).orbitDistance j x y) atTop (𝓝 0)) :
    ((((⋃ n, range (u n)) = Ioo (0 : ℝ) 1) →
      ∀ n (p : DiscCover (F.U n)) (a : unitDisc),
        MCWDClassification.DiscCover.endEventMass p a
          ({e | e.HasCurveLimit (u n) (𝓝 0)} ∪
           {e | e.HasCurveLimit (u n) (𝓝 1)}) = 1) ∧
    (((⋃ n, range (u n)) = Ioi (0 : ℝ)) →
      ∀ n (p : DiscCover (F.U n)) (a : unitDisc),
        MCWDClassification.DiscCover.endEventMass p a
          ({e | e.HasCurveLimit (u n) (𝓝 0)} ∪
           {e | e.HasCurveLimit (u n) atTop}) = 1 ∧
        MCWDClassification.DiscCover.endEventMass p a
          {e | e.HasCurveLimit (u n) (𝓝 0)} = 1)) := by
  have hvalues := P.ae_every_cover_normalized_harmonic_boundary_values hF hthin hp
    (fun n => u n) hharm hnon hrec hdist
  constructor
  · intro hr n p a
    let : NoncompactSpace (F.U n) := F.noncompact_of_thin_noncontracting hF hthin n
    have hGreen := F.hasGreenFunction_of_thin_noncontracting hF hthin n (F.orbit z n)
    exact MCWDClassification.DiscCover.endEventMass_union_eq_one_of_radial_two_values
      p hGreen (u n) (hvalues.1 hr n p) a
  · intro hr n p a
    let : NoncompactSpace (F.U n) := F.noncompact_of_thin_noncontracting hF hthin n
    have hGreen := F.hasGreenFunction_of_thin_noncontracting hF hthin n (F.orbit z n)
    have hlow := MCWDClassification.DiscCover.lower_endEventMass_eq_one_of_radial_zero
      p hGreen (u n) (hvalues.2 hr n p) a
    constructor
    · apply le_antisymm (MCWDClassification.DiscCover.endEventMass_le_one p a _)
      rw [← hlow]
      simp only [MCWDClassification.DiscCover.endEventMass,
        MCWDClassification.DiscCover.endLimitDirections_union]
      exact measure_mono subset_union_left
    · exact hlow

/-- The normalized hyperbolic upper-mass formula under the author's
null-intersection assumption at any one lift point of the fixed surface. -/
theorem hyperbolic_end_mass_of_null_intersection
    {F : HyperbolicSystem} {z : F.U 0} (P : PreferredDiscLift F z)
    (hF : ¬ F.InfinitesimallyContracting) (hthin : F.EssentiallyThin)
    (hp : ∀ n, IsProperMap (F.map n))
    (u : ∀ n, C(F.U n, ℝ))
    (hharm : ∀ n, RiemannDynamics.MHarmonicOn (u n) univ)
    (hnon : ∀ n, ∃ x y, u n x ≠ u n y)
    (hrec : ∀ n x, u n x = u (n + 1) (F.map n x))
    (hdist : ∀ k x y, u k x = u k y ↔
      Tendsto (fun j => (F.shift k).orbitDistance j x y) atTop (𝓝 0))
    (hr : (⋃ n, range (u n)) = Ioo (0 : ℝ) 1)
    (n : ℕ) (p : DiscCover (F.U n)) (a₀ : unitDisc)
    (hnull : MCWDClassification.DiscCover.endEventMass p a₀
      ({e | e.HasCurveLimit (u n) (𝓝 0)} ∩
       {e | e.HasCurveLimit (u n) (𝓝 1)}) = 0) :
    (∀ a : unitDisc, MCWDClassification.DiscCover.endEventMass p a
      ({e | e.HasCurveLimit (u n) (𝓝 0)} ∩
       {e | e.HasCurveLimit (u n) (𝓝 1)}) = 0) ∧
    (∀ a : unitDisc, u n (p.projection a) =
      (MCWDClassification.DiscCover.endEventMass p a
        {e | e.HasCurveLimit (u n) (𝓝 1)}).toReal) := by
  let : NoncompactSpace (F.U n) := F.noncompact_of_thin_noncontracting hF hthin n
  have hGreen := F.hasGreenFunction_of_thin_noncontracting hF hthin n (F.orbit z n)
  have hvalues := P.ae_every_cover_normalized_harmonic_boundary_values hF hthin hp
    (fun n => u n) hharm hnon hrec hdist
  have hbound : ∀ x, 0 < u n x ∧ u n x < 1 := by
    intro x
    have hx : u n x ∈ ⋃ k, range (u k) := mem_iUnion.mpr ⟨n, mem_range_self x⟩
    rwa [hr] at hx
  constructor
  · intro a
    exact (MCWDClassification.discPoissonHarmonicMeasure_null_iff_angular a _).mpr
      ((MCWDClassification.discPoissonHarmonicMeasure_null_iff_angular a₀ _).mp hnull)
  · exact (MCWDClassification.DiscCover.upper_endEventMass_eq_harmonic_value_of_radial_two_values_of_null_intersection
      p hGreen (u n) (hharm n) hbound a₀ hnull (hvalues.1 hr n p)).2

end MCWDClassification.PreferredDiscLift
