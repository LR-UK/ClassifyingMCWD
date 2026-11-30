module
public import StatementSections.Section07
public import DefinitionSections.External

/-!
# Major additional results — statement companion

These are the planar Riemann–Hurwitz and nonproper Bolsch connectivity results
formalised for this development. They are retained for reading but are not
selected by the introduction-only Palomar Comparator configuration.
The deliberate sorry placeholders are statement-only; proofs are in SectionSolutions.lean.
-/
@[expose] public section
noncomputable section
namespace MCWDClassificationPalomar
open Set Function Filter Metric Topology TopologicalSpace MeasureTheory MCWDClassification AreaDeficit.Surfaces
open scoped Manifold ContDiff ENNReal BigOperators


theorem external_proper_planar_riemann_hurwitz
    {f : ℂ → ℂ} (U V : TopologicalSpace.Opens ℂ)
    (hUc : IsConnected (U : Set ℂ)) (hVc : IsConnected (V : Set ℂ))
    (hm : MapsTo f U V) (hf : DifferentiableOn ℂ f U)
    (hp : IsProperMap (hm.restrict f U V)) (ho : IsOpenMap (hm.restrict f U V)) :
    ∃ d r : ℕ, 0 < d ∧ (∀ y : V, fibreMultiplicity f U y = (d : ℕ∞)) ∧
      totalRamification f (U : Set ℂ) = (r : ℕ∞) ∧ r ≤ 2 * d - 2 ∧
      (sphereConnectivity (U : Set ℂ) < ⊤ ↔ sphereConnectivity (V : Set ℂ) < ⊤) ∧
      (sphereConnectivity (U : Set ℂ) = ⊤ ↔ sphereConnectivity (V : Set ℂ) = ⊤) ∧
      (sphereConnectivity (U : Set ℂ) < ⊤ →
        ((sphereConnectivity (U : Set ℂ)).toNat : ℤ) - 2 =
          (d : ℤ) * (((sphereConnectivity (V : Set ℂ)).toNat : ℤ) - 2) + (r : ℤ)) := by
  sorry

theorem external_compact_planar_riemann_hurwitz
    (k : Type) [Field k] {f : ℂ → ℂ} (U V : TopologicalSpace.Opens ℂ)
    [Nonempty U] [PreconnectedSpace V] (hm : MapsTo f U V)
    (hf : DifferentiableOn ℂ f U) (hp : IsProperMap (hm.restrict f U V))
    (ho : IsOpenMap (hm.restrict f U V)) (Ω : Set ℂ) (hΩ : IsOpen Ω)
    (hΩconn : IsConnected Ω) (hΩc : IsCompact (closure Ω)) (hΩV : closure Ω ⊆ V)
    (b : Finset (Set ℂ)) (hB : ∀ C ∈ b, TauCeti.IsJordanCurve C)
    (hBD : ∀ C ∈ b, ∀ D ∈ b, C ≠ D → Disjoint C D)
    (hΩfront : frontier Ω = ⋃ C ∈ b, C)
    (hreg : ∀ z ∈ U, f z ∈ frontier Ω → deriv f z ≠ 0) :
    ∃ d r : ℕ, 0 < d ∧
      (∀ y : V, fibreMultiplicity f U y = (d : ℕ∞)) ∧
      DifferentialGeometry.Homology.finiteHomologyType k (TopCat.of ↥(closure Ω)) ∧
      DifferentialGeometry.Homology.finiteHomologyType k (TopCat.of ↥((U : Set ℂ) ∩ f ⁻¹' closure Ω)) ∧
      totalRamification f ((U : Set ℂ) ∩ f ⁻¹' closure Ω) = (r : ℕ∞) ∧
      DifferentialGeometry.Homology.eulerChar k (TopCat.of ↥((U : Set ℂ) ∩ f ⁻¹' closure Ω)) =
        (d : ℤ) * DifferentialGeometry.Homology.eulerChar k (TopCat.of ↥(closure Ω)) - (r : ℤ) := by
  sorry

theorem external_nonproper_bolsch_connectivity
    (f : ℂ → ℂ) (hf : IsTranscendentalMeromorphic f)
    {z : ℂ} (hz : z ∈ fatouSet f) (n : ℕ)
    (g : fatouComponent f (f^[n] z) → fatouComponent f (f^[n + 1] z))
    (hg : ∀ x, (g x : ℂ) = f x) (hp : ¬ IsProperMap g)
    (hthree : 3 ≤ connectivity (fatouComponent f (f^[n + 1] z))) :
    connectivity (fatouComponent f (f^[n] z)) = ⊤ := by
  sorry


end MCWDClassificationPalomar
