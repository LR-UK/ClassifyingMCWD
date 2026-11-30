module
public import MCWDClassification.PlanarInteriorLocalEuler
public import MCWDClassification.FiniteDiscPunctureRetraction

@[expose] public section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Topology CategoryTheory
namespace MCWDClassification
open DifferentialGeometry.Homology DifferentialGeometry.Topology

/-- Restore finitely many actual plane-interior punctures. Finite homology
of the restored space is a conclusion, not an input assumption. -/
theorem finite_plane_puncture_euler_restoration
    (k : Type) [Field k] (X : Set ℂ) (Z : Set X) (hZ : Z.Finite)
    (hI : ∀ p ∈ Z, (p : ℂ) ∈ interior X)
    (hpunct : finiteHomologyType k (TopCat.of ↥(Zᶜ))) :
    finiteHomologyType k (TopCat.of X) ∧
      eulerChar k (TopCat.of X) =
        eulerChar k (TopCat.of ↥(Zᶜ)) + (Nat.card Z : ℤ) := by
  let := hZ.fintype
  have hlocal (p : Z) := finiteHomologyType_local_plane_interior k p.val (hI p.val p.property)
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
          relativeEulerChar_local_plane_interior k p.val (hI p.val p.property))
      _ = _ := by simp [Nat.card_eq_fintype_card]
  have hsub := relativeEulerChar_eq_sub (TopCat.of X) Zᶜ k hpunct hX
  exact ⟨hX, by omega⟩

/-- Restore an actual finite disjoint family of planar closed discs.
Only the excised core's finite homology is assumed; the restored ambient
space need not be connected or equipped with a global manifold atlas. -/
theorem finite_plane_disc_euler_restoration
    (k : Type) [Field k] {ι : Type*} [Fintype ι]
    (X : Set ℂ) (K : ι → Set ℂ) (hK : ∀ i, IsClosedTopologicalDisc (K i))
    (hdis : Pairwise (fun i j => Disjoint (K i) (K j))) (hsub : ∀ i, K i ⊆ X)
    (hcore : finiteHomologyType k (TopCat.of ↥(X \ ⋃ i, interior (K i)))) :
    finiteHomologyType k (TopCat.of X) ∧
      eulerChar k (TopCat.of X) =
        eulerChar k (TopCat.of ↥(X \ ⋃ i, interior (K i))) + (Fintype.card ι : ℤ) := by
  classical
  obtain ⟨p, hp, hpi, hret⟩ := finite_disjoint_disc_puncture_retraction K X hK hdis hsub
  let q : ι → X := fun i => ⟨p i, hsub i (interior_subset (hp i))⟩
  have hqi : Injective q := fun i j h => hpi (congrArg Subtype.val h)
  let Z : Set X := range q
  have hZ : Z.Finite := finite_range q
  have hZi : ∀ x ∈ Z, (x : ℂ) ∈ interior X := by
    rintro x ⟨i, rfl⟩
    exact interior_mono (hsub i) (hp i)
  have hcard : Nat.card Z = Fintype.card ι :=
    (Nat.card_congr (Equiv.ofInjective q hqi)).symm.trans Nat.card_eq_fintype_card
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
  obtain ⟨er, _⟩ := hret
  have hfinB : finiteHomologyType k (TopCat.of B) :=
    (finiteHomologyType_iff_of_homotopyEquiv k
      (X := TopCat.of ↥(X \ ⋃ i, interior (K i))) (Y := TopCat.of B) er).mp hcore
  have hfinZ : finiteHomologyType k (TopCat.of ↥(Zᶜ)) :=
    (finiteHomologyType_iff_of_homeomorph k
      (X := TopCat.of ↥(Zᶜ)) (Y := TopCat.of B) e).mpr hfinB
  obtain ⟨hX, hχ⟩ := finite_plane_puncture_euler_restoration k X Z hZ hZi hfinZ
  have hχpunct : eulerChar k (TopCat.of ↥(Zᶜ)) =
      eulerChar k (TopCat.of ↥(X \ ⋃ i, interior (K i))) :=
    (eulerChar_eq_of_homeomorph k (X := TopCat.of ↥(Zᶜ)) (Y := TopCat.of B) e).trans
      (eulerChar_eq_of_homotopyEquiv k
        (X := TopCat.of ↥(X \ ⋃ i, interior (K i))) (Y := TopCat.of B) er).symm
  rw [hχpunct, hcard] at hχ
  exact ⟨hX, hχ⟩

end MCWDClassification
