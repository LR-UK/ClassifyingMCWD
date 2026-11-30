module
public import MCWDClassification.SurfaceSubspaceInteriorEuler
public import MCWDClassification.FiniteSurfaceDiscPunctureRetraction

@[expose] public section
set_option backward.isDefEq.respectTransparency false
open Set Function Metric CategoryTheory
noncomputable section
namespace MCWDClassification
open DifferentialGeometry.Homology DifferentialGeometry.Topology

/-- Restore finitely many actual disjoint round surface chart discs.
Only finite homology of the actual excised core is assumed. The
restored ambient surface subspace may have further boundary and need
not be connected or carry a preassigned global atlas. -/
theorem finite_surface_chart_disc_euler_restoration
    (k : Type) [Field k]
    {N : Type} [TopologicalSpace N] [ChartedSpace ℂ N] [T2Space N]
    {ι : Type*} [Fintype ι]
    (X : Set N) (c : ι → N) (r : ι → ℝ) (hr : ∀ i, 0 < r i)
    (ht : ∀ i, closedBall (chartAt ℂ (c i) (c i)) (r i) ⊆ (chartAt ℂ (c i)).target)
    (hsub : ∀ i, (chartAt ℂ (c i)).symm ''
      closedBall (chartAt ℂ (c i) (c i)) (r i) ⊆ X)
    (hdis : Pairwise (Disjoint on fun i =>
      (chartAt ℂ (c i)).symm '' closedBall (chartAt ℂ (c i) (c i)) (r i)))
    (hcore : finiteHomologyType k (TopCat.of ↥(X \ ⋃ i,
      (chartAt ℂ (c i)).symm '' ball (chartAt ℂ (c i) (c i)) (r i)))) :
    finiteHomologyType k (TopCat.of X) ∧
      eulerChar k (TopCat.of X) =
        eulerChar k (TopCat.of ↥(X \ ⋃ i,
          (chartAt ℂ (c i)).symm '' ball (chartAt ℂ (c i) (c i)) (r i))) +
            (Fintype.card ι : ℤ) := by
  classical
  let D := fun i => (chartAt ℂ (c i)).symm ''
    ball (chartAt ℂ (c i) (c i)) (r i)
  let K := fun i => (chartAt ℂ (c i)).symm ''
    closedBall (chartAt ℂ (c i) (c i)) (r i)
  have hgeom (i : ι) := surface_chart_disc_closure_frontier (c i) (r i) (hr i) (ht i)
  have hcD (i : ι) : c i ∈ D i := (hgeom i).2.1
  have hDo (i : ι) : IsOpen (D i) := (hgeom i).1
  have hDK (i : ι) : D i ⊆ K i := image_mono ball_subset_closedBall
  have hcK (i : ι) : c i ∈ K i := hDK i (hcD i)
  obtain ⟨hci, hret⟩ := finite_surface_chart_disc_puncture_retraction c r hr ht X hsub hdis
  let q : ι → X := fun i => ⟨c i, hsub i (hcK i)⟩
  have hqi : Injective q := fun i j h => hci (congrArg Subtype.val h)
  let Z : Set X := range q
  have hZ : Z.Finite := finite_range q
  have hZi : ∀ x ∈ Z, x.val ∈ interior X := by
    rintro x ⟨i, rfl⟩
    exact interior_mono ((hDK i).trans (hsub i)) ((hDo i).interior_eq.symm ▸ hcD i)
  have hcard : Nat.card Z = Fintype.card ι :=
    (Nat.card_congr (Equiv.ofInjective q hqi)).symm.trans Nat.card_eq_fintype_card
  let B : Set N := X \ range c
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
      (X := TopCat.of ↥(X \ ⋃ i, D i)) (Y := TopCat.of B) er).mp hcore
  have hfinZ : finiteHomologyType k (TopCat.of ↥(Zᶜ)) :=
    (finiteHomologyType_iff_of_homeomorph k
      (X := TopCat.of ↥(Zᶜ)) (Y := TopCat.of B) e).mpr hfinB
  obtain ⟨hX, hχ⟩ := finite_surface_subspace_puncture_euler_restoration k X Z hZ hZi hfinZ
  have hχpunct : eulerChar k (TopCat.of ↥(Zᶜ)) =
      eulerChar k (TopCat.of ↥(X \ ⋃ i, D i)) :=
    (eulerChar_eq_of_homeomorph k (X := TopCat.of ↥(Zᶜ)) (Y := TopCat.of B) e).trans
      (eulerChar_eq_of_homotopyEquiv k
        (X := TopCat.of ↥(X \ ⋃ i, D i)) (Y := TopCat.of B) er).symm
  rw [hχpunct, hcard] at hχ
  exact ⟨hX, hχ⟩

#print axioms finite_surface_chart_disc_euler_restoration
end MCWDClassification
