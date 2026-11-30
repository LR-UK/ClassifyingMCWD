module
/- The author-prescribed finite-core/capping/RH route on the same
constructed target filling, followed by open-interior restriction. -/
public import MCWDClassification.ProperSurfacePositiveEulerAndTopHomology
public import MCWDClassification.SurfacePositiveEulerGenusZero
public import MCWDClassification.SurfaceFilledCoreLocalExtensions
public import MCWDClassification.SurfaceGenusZeroRestriction
@[expose] public section
set_option autoImplicit false
noncomputable section
open Set Function Topology CategoryTheory CategoryTheory.Limits
open DifferentialGeometry.Homology
open scoped Manifold
namespace MCWDClassification

/-- The actual target filling has Richards genus zero, as a conclusion
of finite-core Riemann–Hurwitz and the checked compact surface argument. -/
theorem exists_genusZero_target_filling_of_proper_genusZero_source
    {M N : Type} [TopologicalSpace M] [ChartedSpace ℂ M]
    [IsManifold 𝓘(ℂ) 1 M] [TopologicalSpace N] [ChartedSpace ℂ N]
    [IsManifold 𝓘(ℂ) 1 N] [T2Space M] [T2Space N] [PreconnectedSpace M]
    (f : M → N) (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f)
    (ho : IsOpenMap f) (hp : IsProperMap f) (hgenus : SurfaceGenusZero M)
    (Ω : Set N) (hΩ : IsOpen Ω) (hΩconn : IsConnected Ω)
    (hcompact : IsCompact (closure Ω))
    (hboundary : ∀ p ∈ frontier Ω, ∃ e : OpenPartialHomeomorph N ℂ,
      p ∈ e.source ∧ ∀ z ∈ e.source, z ∈ Ω ↔ 0 < (e z).re)
    (hfrontreg : ∀ x, f x ∈ frontier Ω →
      deriv (surfaceMapInCharts f x) (chartAt ℂ x x) ≠ 0)
    (x0 : M) (hx0 : f x0 ∈ Ω) :
    ∃ (K : Finset (Set (closure Ω))) (P : TopCat)
      (i : TopCat.of (closure Ω) ⟶ P),
      (⋃ D ∈ K, D) = {x : closure Ω | x.val ∈ frontier Ω} ∧
      (∀ D ∈ K, TauCeti.IsJordanCurve D) ∧
      (∀ D ∈ K, ∀ E ∈ K, D ≠ E → Disjoint D E) ∧
      K.card = Nat.card (ConnectedComponents (frontier Ω)) ∧
      JordanTriangleAttachments (TopCat.of (closure Ω)) P i K.toList ∧
      IsClosedEmbedding i ∧ CompactSpace P ∧ T2Space P ∧ ConnectedSpace P ∧
      Nonempty (ChartedSpace ℂ P) ∧ SecondCountableTopology P ∧
      finiteHomologyType ℚ P ∧ 0 < eulerChar ℚ P ∧
      Module.finrank ℚ (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℚ) 2).obj
        (ModuleCat.of ℚ ℚ)).obj P) = 1 ∧ SurfaceGenusZero P := by
  classical
  obtain ⟨K, P, i, hcover, hJordan, hdis, hcount, steps, hi, hPc, hPt, hPn,
      hcharts, hsecond, hHP, hpositive, htop⟩ :=
    exists_positive_euler_target_filling_with_top_homology
      f hf ho hp hgenus Ω hΩ hΩconn hcompact hboundary hfrontreg x0 hx0
  let : CompactSpace P := hPc
  let : T2Space P := hPt
  let : ConnectedSpace P := hPn
  let : ChartedSpace ℂ P := Classical.choice hcharts
  have hPg : SurfaceGenusZero P :=
    surfaceGenusZero_of_compact_positive_euler_and_betti_two_one P hpositive htop
  exact ⟨K, P, i, hcover, hJordan, hdis, hcount, steps, hi, hPc, hPt, hPn,
    hcharts, hsecond, hHP, hpositive, htop, hPg⟩

/-- The original open interior of the actual finite target filling
inherits genus zero through its constructed open cap-complement chart. -/
theorem actual_open_interior_genusZero_of_filling_genusZero
    {X : Type} [TopologicalSpace X] [T2Space X]
    (S : Set X) (hS : IsOpen S) (K : Finset (Set (closure S)))
    (hcover : (⋃ C ∈ K, C) = {x : closure S | x.val ∈ frontier S})
    (hdis : ∀ C ∈ K, ∀ E ∈ K, C ≠ E → Disjoint C E)
    {P : TopCat} [T2Space P] [ConnectedSpace P] [ChartedSpace ℂ P]
    {i : TopCat.of (closure S) ⟶ P}
    (steps : JordanTriangleAttachments (TopCat.of (closure S)) P i K.toList)
    (hgenus : SurfaceGenusZero P) : SurfaceGenusZero S := by
  classical
  let : LocallyConnectedSpace P := ChartedSpace.locallyConnectedSpace ℂ P
  obtain ⟨D, _hD, _hpair, hopen, ⟨eI⟩⟩ :=
    exists_finite_disjoint_caps_with_open_original_interior S hS K hcover hdis steps
  exact (hgenus.of_open_subspace hopen).of_homeomorph eI.symm

end MCWDClassification
#print axioms MCWDClassification.exists_genusZero_target_filling_of_proper_genusZero_source
#print axioms MCWDClassification.actual_open_interior_genusZero_of_filling_genusZero
