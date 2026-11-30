module
public import MCWDClassification.ClosedHalfSpaceCharts
public import MCWDClassification.HomologicalPunctureEuler
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section
set_option backward.isDefEq.respectTransparency false
open Set Function Topology CategoryTheory
noncomputable section
namespace MCWDClassification
open DifferentialGeometry.Homology

/-- A point in the ambient interior of a subspace of a complex-charted
surface has an actual Euclidean two-dimensional partial chart. No
global manifold atlas on that subspace is assumed. -/
theorem exists_surface_subspace_interior_chart
    {N : Type*} [TopologicalSpace N] [ChartedSpace ℂ N]
    {X : Set N} {p : X} (hp : p.val ∈ interior X) :
    ∃ e : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin 2)), p ∈ e.source := by
  let W : Set X := (Subtype.val : X → N) ⁻¹' interior X
  have hW : IsOpen W := isOpen_interior.preimage continuous_subtype_val
  have hrange : interior X ⊆ range (Subtype.val : X → N) := by
    intro z hz
    exact ⟨⟨z, interior_subset hz⟩, rfl⟩
  let h : W ≃ₜ interior X := Topology.IsEmbedding.subtypeVal.homeomorphOfSubsetRange hrange
  obtain ⟨e, he, hef⟩ := exists_partial_chart_of_open_region_homeomorph hW isOpen_interior h hp
  let c := (chartAt ℂ p.val).trans
    Complex.orthonormalBasisOneI.repr.toHomeomorph.toOpenPartialHomeomorph
  have hep : e p = p.val := hef ⟨p, hp⟩
  refine ⟨e.trans c, ⟨he, ?_⟩⟩
  change e p ∈ c.source
  rw [hep]
  exact ⟨mem_chart_source ℂ p.val, mem_univ _⟩

/-- Local relative homology at an actual surface-subspace interior
point has finite type, via its constructed Euclidean chart. -/
theorem finiteHomologyType_local_surface_subspace_interior
    (k : Type) [Field k] {N : Type} [TopologicalSpace N] [ChartedSpace ℂ N] [T2Space N]
    {X : Set N} (p : X) (hp : p.val ∈ interior X) :
    DifferentialGeometry.HomologicalComplex.finiteHomologyType
      (relativeChainComplex (TopCat.of X) ({p}ᶜ : Set X) (ModuleCat.of k k)) := by
  obtain ⟨e, he⟩ := exists_surface_subspace_interior_chart hp
  exact (finiteHomologyType_chart_iff (X := TopCat.of X)
    (Y := TopCat.of (EuclideanSpace ℝ (Fin 2))) e p he k).mpr
      (finiteHomologyType_localEuclidean_at k 2 (e p))

/-- Each actual interior puncture contributes +1 to the restored Euler
characteristic on a two-dimensional surface subspace. -/
theorem relativeEulerChar_local_surface_subspace_interior
    (k : Type) [Field k] {N : Type} [TopologicalSpace N] [ChartedSpace ℂ N] [T2Space N]
    {X : Set N} (p : X) (hp : p.val ∈ interior X) :
    relativeEulerChar (TopCat.of X) ({p}ᶜ : Set X) k = 1 := by
  obtain ⟨e, he⟩ := exists_surface_subspace_interior_chart hp
  exact (relativeEulerChar_chart (X := TopCat.of X)
    (Y := TopCat.of (EuclideanSpace ℝ (Fin 2))) e p he k).trans
      (by simpa using relativeEulerChar_localEuclidean_at k 2 (e p))

/-- Restore finitely many actual ambient-interior punctures in a
surface subspace. Finite homology of the restored space is a conclusion.
The punctured subspace is not assumed to be compact. -/
theorem finite_surface_subspace_puncture_euler_restoration
    (k : Type) [Field k] {N : Type} [TopologicalSpace N] [ChartedSpace ℂ N] [T2Space N]
    (X : Set N) (Z : Set X) (hZ : Z.Finite)
    (hI : ∀ p ∈ Z, p.val ∈ interior X)
    (hpunct : finiteHomologyType k (TopCat.of ↥(Zᶜ))) :
    finiteHomologyType k (TopCat.of X) ∧
      eulerChar k (TopCat.of X) =
        eulerChar k (TopCat.of ↥(Zᶜ)) + (Nat.card Z : ℤ) := by
  let := hZ.fintype
  have hlocal (p : Z) :=
    finiteHomologyType_local_surface_subspace_interior k p.val (hI p.val p.property)
  have hrel := finiteHomologyType_finitePuncture (TopCat.of X) Z hZ k hlocal
  have hX : finiteHomologyType k (TopCat.of X) :=
    DifferentialGeometry.HomologicalComplex.finiteHomologyType_middle
      (relativeShortComplex (TopCat.of X) Zᶜ (ModuleCat.of k k))
      (relativeShortExact (TopCat.of X) Zᶜ (ModuleCat.of k k)) hpunct hrel
  have hχrel : relativeEulerChar (TopCat.of X) Zᶜ k = (Nat.card Z : ℤ) := by
    calc
      _ = ∑ᶠ p : Z, relativeEulerChar (TopCat.of X) ({p.val}ᶜ : Set X) k :=
        relativeEulerChar_finitePuncture (TopCat.of X) Z hZ k hlocal
      _ = ∑ _p : Z, (1 : ℤ) := by
        rw [finsum_eq_sum_of_fintype]
        exact Finset.sum_congr rfl (fun p _ =>
          relativeEulerChar_local_surface_subspace_interior k p.val (hI p.val p.property))
      _ = _ := by simp [Nat.card_eq_fintype_card]
  have hsub := relativeEulerChar_eq_sub (TopCat.of X) Zᶜ k hpunct hX
  exact ⟨hX, by omega⟩

#print axioms exists_surface_subspace_interior_chart
#print axioms finiteHomologyType_local_surface_subspace_interior
#print axioms relativeEulerChar_local_surface_subspace_interior
#print axioms finite_surface_subspace_puncture_euler_restoration
end MCWDClassification
