module
public import MCWDClassification.Sections.Section05Harmonic
public import RiemannDynamics.Uniformization.Perron.SurfaceHarmonic

@[expose] public section
open Set RiemannDynamics
open scoped Topology Manifold
namespace MCWDClassification

/-- A nonconstant global harmonic function on a connected Riemann surface
cannot attain a global maximum. -/
theorem harmonic_no_global_maximum
    {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [ConnectedSpace M]
    (u : M → ℝ) (hu : MHarmonicOn u univ)
    (hn : ∃ x y, u x ≠ u y) (a : M) : ∃ x, u a < u x := by
  by_contra h
  push Not at h
  have hs : MSubharmonicOn u univ := fun x hx => (hu x hx).msubharmonicAt
  have hc := hs.eq_of_le h
  obtain ⟨x, y, hxy⟩ := hn
  exact hxy ((hc x).trans (hc y).symm)

/-- Nonconstant harmonic functions rule out compactness, supplying the
noncompactness hypothesis of the existing Green-envelope construction. -/
theorem noncompactSpace_of_nonconstant_harmonic
    {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [ConnectedSpace M]
    (u : M → ℝ) (hu : MHarmonicOn u univ)
    (hn : ∃ x y, u x ≠ u y) : NoncompactSpace M := by
  constructor
  intro hcompact
  have hcont : Continuous u := continuous_iff_continuousAt.mpr
    (fun x => (hu x (mem_univ x)).msubharmonicAt.continuousAt)
  obtain ⟨a, _, hmax⟩ := hcompact.exists_isMaxOn Set.univ_nonempty hcont.continuousOn
  obtain ⟨x, hx⟩ := harmonic_no_global_maximum u hu hn a
  exact (not_lt_of_ge (hmax (mem_univ x))) hx

/-- Every surface in an essentially thin noncontracting system is
noncompact, using exactly the nonconstant harmonic sequence of Theorem 5.1. -/
theorem HyperbolicSystem.noncompact_of_thin_noncontracting
    (F : HyperbolicSystem) (hF : ¬ F.InfinitesimallyContracting)
    (hthin : F.EssentiallyThin) (n : ℕ) : NoncompactSpace (F.U n) := by
  obtain ⟨_, _, _, _, u, _, hu, _⟩ := theorem_5_1 F hF hthin
  exact noncompactSpace_of_nonconstant_harmonic (u n) (hu n).1 (hu n).2.2.2.1

end MCWDClassification
