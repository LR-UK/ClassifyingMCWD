module
public import MCWDClassification.ProperSurfaceGenusZeroTargetEuler
public import MCWDClassification.SurfaceActualRationalTopHomology

@[expose] public section
set_option autoImplicit false
noncomputable section
open Set Function Topology CategoryTheory CategoryTheory.Limits
open DifferentialGeometry.Homology
open scoped Manifold

namespace MCWDClassification

/-- The author's proper-map finite-core route gives, on the SAME actual
target filling, positive Euler characteristic and rational second Betti
number one. Closed-surface classification is the remaining conclusion. -/
theorem exists_positive_euler_target_filling_with_top_homology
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
        (ModuleCat.of ℚ ℚ)).obj P) = 1 := by
  classical
  obtain ⟨K,P,i,hcover,hJordan,hdis,hcount,steps,hi,hPc,hPt,hPn,
      hcharts,hsecond,hHP,hpositive⟩ :=
    exists_positive_euler_target_filling_of_proper_genusZero_source
      f hf ho hp hgenus Ω hΩ hΩconn hcompact hboundary hfrontreg x0 hx0
  let : CompactSpace P := hPc
  let : T2Space P := hPt
  let : ConnectedSpace P := hPn
  let : ChartedSpace ℂ P := Classical.choice hcharts
  have htop := actual_filling_betti_two_eq_one Ω hΩ K hcover hJordan hdis hboundary steps
  exact ⟨K,P,i,hcover,hJordan,hdis,hcount,steps,hi,hPc,hPt,hPn,
    hcharts,hsecond,hHP,hpositive,htop⟩

end MCWDClassification
#print axioms MCWDClassification.exists_positive_euler_target_filling_with_top_homology
