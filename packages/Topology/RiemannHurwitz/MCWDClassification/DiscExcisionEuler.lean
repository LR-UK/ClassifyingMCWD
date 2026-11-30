module
public import MCWDClassification.HomologicalPunctureEuler
public import MCWDClassification.FiniteDiscPunctureRetraction

@[expose] public section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Metric Function CategoryTheory
open scoped Manifold
namespace MCWDClassification
open DifferentialGeometry.Homology DifferentialGeometry.Topology

/-- Euler restoration for the actual finite disjoint disc family in an
ambient planar surface with boundary. The finite homology and interior
conditions are stated for the original ambient subspace; no Euler formula
or triangulation of the excised space is assumed. -/
theorem finite_disc_excision_euler_characteristic
    (k : Type) [Field k] {ι : Type*} [Fintype ι]
    (X : Set ℂ) [ChartedSpace (EuclideanHalfSpace 2) X]
    (K : ι → Set ℂ) (hK : ∀ i, IsClosedTopologicalDisc (K i))
    (hdis : Pairwise (fun i j => Disjoint (K i) (K j)))
    (hsub : ∀ i, K i ⊆ X)
    (hin : ∀ i (x : X), (x : ℂ) ∈ K i → (𝓡∂ 2).IsInteriorPoint x)
    (hX : finiteHomologyType k (TopCat.of X)) :
    finiteHomologyType k (TopCat.of ↥(X \ ⋃ i, interior (K i))) ∧
      eulerChar k (TopCat.of ↥(X \ ⋃ i, interior (K i))) =
        eulerChar k (TopCat.of X) - (Fintype.card ι : ℤ) := by
  classical
  obtain ⟨p, hp, hpi, hret⟩ := finite_disjoint_disc_puncture_retraction K X hK hdis hsub
  let q : ι → X := fun i => ⟨p i, hsub i (interior_subset (hp i))⟩
  have hqi : Injective q := fun i j h => hpi (congrArg Subtype.val h)
  let Z : Set X := range q
  have hZ : Z.Finite := finite_range q
  have hZi : ∀ x ∈ Z, (𝓡∂ 2).IsInteriorPoint x := by
    rintro x ⟨i, rfl⟩
    exact hin i (q i) (interior_subset (hp i))
  obtain ⟨hfinZ, hEulerZ⟩ :=
    finite_puncture_euler_characteristic k (𝓡∂ 2) Z hZ hZi hX
  have hcard : Nat.card Z = Fintype.card ι := by
    exact (Nat.card_congr (Equiv.ofInjective q hqi)).symm.trans Nat.card_eq_fintype_card
  let B : Set ℂ := X \ range p
  let e : ↥(Zᶜ) ≃ₜ ↥B := {
    toFun := fun x => ⟨x.val.val, x.val.property, by
      rintro ⟨i, hi⟩
      apply x.property
      exact ⟨i, Subtype.ext hi⟩⟩
    invFun := fun x => ⟨⟨x.val, x.property.1⟩, by
      rintro ⟨i, hi⟩
      exact x.property.2 ⟨i, congrArg Subtype.val hi⟩⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    continuous_toFun := by fun_prop
    continuous_invFun := by fun_prop }
  have hfinB : finiteHomologyType k (TopCat.of B) :=
    (finiteHomologyType_iff_of_homeomorph k
      (X := TopCat.of ↥(Zᶜ)) (Y := TopCat.of B) e).mp hfinZ
  have hEulerB : eulerChar k (TopCat.of B) =
      eulerChar k (TopCat.of X) - (Fintype.card ι : ℤ) := by
    rw [← eulerChar_eq_of_homeomorph k
      (X := TopCat.of ↥(Zᶜ)) (Y := TopCat.of B) e]
    rw [hcard] at hEulerZ
    simpa using hEulerZ
  obtain ⟨er, _⟩ := hret
  refine ⟨(finiteHomologyType_iff_of_homotopyEquiv k
    (X := TopCat.of ↥(X \ ⋃ i, interior (K i))) (Y := TopCat.of B) er).mpr hfinB, ?_⟩
  exact (eulerChar_eq_of_homotopyEquiv k
    (X := TopCat.of ↥(X \ ⋃ i, interior (K i))) (Y := TopCat.of B) er).trans hEulerB

end MCWDClassification
