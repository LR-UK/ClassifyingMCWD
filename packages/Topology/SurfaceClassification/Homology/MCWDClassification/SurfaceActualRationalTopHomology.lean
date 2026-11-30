module
public import MCWDClassification.SurfaceActualIntegralOrientation
public import MCWDClassification.IntegralRationalHomologyComparison
public import MCWDClassification.External.DifferentialGeometry.Topology.Homology.EulerCharacteristic

@[expose] public section
set_option autoImplicit false
noncomputable section
open Set Function Topology CategoryTheory AlgebraicTopology
open DifferentialGeometry.Topology DifferentialGeometry.Homology
open scoped Manifold

namespace MCWDClassification

/-- An integral fundamental generator gives rational Betti number one
in the same degree, using the original singular homology coefficients. -/
theorem bettiNumber_eq_one_of_integral_generator (X : TopCat.{0}) (n : ℕ)
    (a : integralSingularHomology n X)
    (ha : Bijective (fun k : ℤ => k • a)) :
    Module.finrank ℚ (((singularHomologyFunctor (ModuleCat.{0} ℚ) n).obj (ModuleCat.of ℚ ℚ)).obj X) = 1 := by
  have h := (rationalHomologyUnitIso_of_integral_generator X n a ha).toLinearEquiv.finrank_eq
  simpa only [Module.finrank_self] using h

/-- The rational Betti number is transported by the actual homeomorphism,
so it applies to the same finite geometric triangulation. -/
theorem bettiNumber_eq_one_of_homeomorph (X Y : TopCat.{0})
    (e : X ≃ₜ Y) (n : ℕ) (hY : Module.finrank ℚ (((singularHomologyFunctor (ModuleCat.{0} ℚ) n).obj (ModuleCat.of ℚ ℚ)).obj Y) = 1) :
    Module.finrank ℚ (((singularHomologyFunctor (ModuleCat.{0} ℚ) n).obj (ModuleCat.of ℚ ℚ)).obj X) = 1 := by
  let F := (singularHomologyFunctor (ModuleCat.{0} ℚ) n).obj (ModuleCat.of ℚ ℚ)
  have h := (F.mapIso (TopCat.isoOfHomeo e)).toLinearEquiv.finrank_eq
  exact h.trans hY

/-- The actual compact finite filling has rational second Betti number one.
The integral orientation family was constructed on that very filling. -/
theorem actual_filling_betti_two_eq_one
    {X : Type} [TopologicalSpace X] [T2Space X]
    [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]
    (S : Set X) (hS : IsOpen S) (K : Finset (Set (closure S)))
    (hcover : (⋃ C ∈ K, C) = {x : closure S | x.val ∈ frontier S})
    (hJordan : ∀ C ∈ K, TauCeti.IsJordanCurve C)
    (hdis : ∀ C ∈ K, ∀ E ∈ K, C ≠ E → Disjoint C E)
    (hboundary : ∀ p ∈ frontier S, ∃ e : OpenPartialHomeomorph X ℂ,
      p ∈ e.source ∧ ∀ x ∈ e.source, x ∈ S ↔ 0 < (e x).re)
    {P : TopCat} [T2Space P] [ChartedSpace ℂ P] [CompactSpace P] [ConnectedSpace P]
    {i : TopCat.of (closure S) ⟶ P}
    (steps : JordanTriangleAttachments (TopCat.of (closure S)) P i K.toList) :
    Module.finrank ℚ (((singularHomologyFunctor (ModuleCat.{0} ℚ) 2).obj (ModuleCat.of ℚ ℚ)).obj P) = 1 := by
  obtain ⟨a,ha⟩ := exists_integral_fundamental_generator_for_actual_filling
    S hS K hcover hJordan hdis hboundary steps
  exact bettiNumber_eq_one_of_integral_generator P 2 a ha

end MCWDClassification
#print axioms MCWDClassification.bettiNumber_eq_one_of_integral_generator
#print axioms MCWDClassification.bettiNumber_eq_one_of_homeomorph
#print axioms MCWDClassification.actual_filling_betti_two_eq_one
