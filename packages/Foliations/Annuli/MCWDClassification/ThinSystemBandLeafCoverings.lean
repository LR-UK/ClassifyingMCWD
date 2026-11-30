module
public import MCWDClassification.ThinSystemNoncriticalBands

@[expose] public section
open Set Function Filter
open scoped Topology Manifold
namespace MCWDClassification.HyperbolicSystem

/-- Compactness of the source leaf suffices for the regular leaf restriction
of a system iterate to be a covering; global properness is not required. -/
theorem iterate_isCoveringMap_compact_regular_leaf
    (F : HyperbolicSystem) (u : ∀ n, C(F.U n, ℝ))
    (hrec : ∀ n x, u n x = u (n + 1) (F.map n x))
    (hh : ∀ n, RiemannDynamics.MHarmonicOn (u n) univ)
    (n k : ℕ) (a : F.U n)
    (hc : IsCompact (levelComponent (u n) a))
    (hr : ∀ x ∈ levelComponent (u n) a,
      fderiv ℝ (u n ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) ≠ 0) :
    IsCoveringMap (levelLeafMap (F.iterate n k) (u n) (u (n + k))
      (F.iterate_mdifferentiable n k).continuous
      (F.coordinate_eq_after_iterate (fun j => u j) hrec n k) a) := by
  let : CompactSpace (levelComponent (u n) a) := isCompact_iff_compactSpace.mp hc
  exact isLocalHomeomorph_iff_isCoveringMap.mp
    (F.iterate_isLocalHomeomorph_regular_leaf u hrec
      (fun j x => hh j x (mem_univ x)) n k a hr)

end MCWDClassification.HyperbolicSystem
namespace MCWDClassification.PreferredDiscLift

/-- Whole leaves in the actual late compact bands map as coverings under
all finite iterates. These are restrictions to individual connected leaves,
not yet the covering assertion for the open annuli themselves. -/
theorem exists_enclosing_bands_with_leaf_coverings
    {F : HyperbolicSystem} {z : F.U 0} (P : PreferredDiscLift F z)
    (hF : ¬ F.InfinitesimallyContracting) (hthin : F.EssentiallyThin) :
    ∃ u : ∀ n, C(F.U n, ℝ),
      (∀ n, RiemannDynamics.MHarmonicOn (u n) univ) ∧
      ∃ hrec : ∀ n x, u n x = u (n + 1) (F.map n x),
      ∀ K : Set (F.U 0), IsCompact K → K.Nonempty → ∀ᶠ n in atTop,
        ∃ A : Set (F.U n), IsCompact A ∧
          (fun x => F.orbit x n) '' K ⊆ A ∧
          (∀ x ∈ A, levelComponent (u n) x ⊆ A) ∧
          ∀ a ∈ A, TauCeti.IsJordanCurve (levelComponent (u n) a) ∧
            ∀ k, IsCoveringMap
              (levelLeafMap (F.iterate n k) (u n) (u (n + k))
                (F.iterate_mdifferentiable n k).continuous
                (F.coordinate_eq_after_iterate (fun j => u j) hrec n k) a) := by
  obtain ⟨u, hh, ho, hrec, hn, hd, hbands⟩ :=
    P.exists_regular_enclosing_orbit_bands_with_slices hF hthin
  refine ⟨u, hh, hrec, ?_⟩
  intro K hK hne
  filter_upwards [hbands K hK hne] with n hn
  obtain ⟨A, W, l, a, b, r, hA, hW, hla, hab, hbr, hband,
    hKA, hvals, hsat, him, hfibres, hJordan, hregular⟩ := hn
  refine ⟨A, hA, hKA, hsat, ?_⟩
  intro x hx
  refine ⟨hJordan x hx, ?_⟩
  intro k
  exact F.iterate_isCoveringMap_compact_regular_leaf u hrec hh n k x
    (hA.of_isClosed_subset (isClosed_levelComponent (u n) (u n).continuous x) (hsat x hx))
    (fun y hy => hregular y (hsat x hx hy))

end MCWDClassification.PreferredDiscLift
