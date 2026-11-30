module
public import MCWDClassification.ThinSystemTwoBoundaryBands
public import MCWDClassification.RegularSystemLeafCovering

@[expose] public section
open Set Function Filter
open scoped Topology Manifold
namespace MCWDClassification.HyperbolicSystem

/-- The harmonic recurrence excludes critical points of every finite iterate
at a regular point of the source coordinate. -/
theorem iterate_noncritical_of_regular_coordinate
    (F : HyperbolicSystem) (u : ∀ n, C(F.U n, ℝ))
    (hrec : ∀ n x, u n x = u (n + 1) (F.map n x))
    (hh : ∀ n, RiemannDynamics.MHarmonicOn (u n) univ)
    (n k : ℕ) (x : F.U n)
    (hx : fderiv ℝ (u n ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) ≠ 0) :
    deriv (surfaceMapInCharts (F.iterate n k) x) (chartAt ℂ x x) ≠ 0 := by
  exact (surface_regular_level_recurrence (F.iterate n k)
    (F.iterate_mdifferentiable n k) (u n) (u (n + k))
    (F.coordinate_eq_after_iterate (fun j => u j) hrec n k) x
    (hh (n + k) _ (mem_univ _)) hx).1

end MCWDClassification.HyperbolicSystem
namespace MCWDClassification.PreferredDiscLift

/-- The actual enclosing bands have no critical points of any finite system
iterate. This supplies the map-regularity part of the absorbing-annulus
construction; annular topology and inter-band inclusion remain separate. -/
theorem exists_noncritical_enclosing_orbit_bands
    {F : HyperbolicSystem} {z : F.U 0} (P : PreferredDiscLift F z)
    (hF : ¬ F.InfinitesimallyContracting) (hthin : F.EssentiallyThin) :
    ∃ u : ∀ n, C(F.U n, ℝ),
      (∀ n, RiemannDynamics.MHarmonicOn (u n) univ) ∧
      (∀ n x, u n x = u (n + 1) (F.map n x)) ∧
      ∀ K : Set (F.U 0), IsCompact K → K.Nonempty → ∀ᶠ n in atTop,
        ∃ A : Set (F.U n), IsCompact A ∧
          (fun x => F.orbit x n) '' K ⊆ interior A ∧
          IsConnected (interior A) ∧ closure (interior A) = A ∧
          (∀ x ∈ A, fderiv ℝ (u n ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) ≠ 0) ∧
          (∀ k x, x ∈ A →
            deriv (surfaceMapInCharts (F.iterate n k) x) (chartAt ℂ x x) ≠ 0) ∧
          ∃ x y : F.U n, x ∈ A ∧ y ∈ A ∧
            frontier A = levelComponent (u n) x ∪ levelComponent (u n) y ∧
            Disjoint (levelComponent (u n) x) (levelComponent (u n) y) ∧
            TauCeti.IsJordanCurve (levelComponent (u n) x) ∧
            TauCeti.IsJordanCurve (levelComponent (u n) y) := by
  obtain ⟨u, hh, hrec, hbands⟩ :=
    P.exists_enclosing_orbit_bands_with_two_jordan_boundaries hF hthin
  refine ⟨u, hh, hrec, ?_⟩
  intro K hK hne
  filter_upwards [hbands K hK hne] with n hn
  obtain ⟨A, hA, hKA, hconn, hclosure, hregular, hboundary⟩ := hn
  refine ⟨A, hA, hKA, hconn, hclosure, hregular, ?_, hboundary⟩
  intro k x hx
  exact F.iterate_noncritical_of_regular_coordinate u hrec hh n k x (hregular x hx)

end MCWDClassification.PreferredDiscLift
