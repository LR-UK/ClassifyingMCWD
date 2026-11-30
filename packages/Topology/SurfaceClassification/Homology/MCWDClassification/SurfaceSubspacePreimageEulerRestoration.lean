module
public import MCWDClassification.FiniteSurfaceDiscCoveringRetraction
public import MCWDClassification.SurfaceSubspaceInteriorEuler
public import Mathlib.Data.Set.Finite.Lattice
public import Mathlib.Topology.Homeomorph.Lemmas

@[expose] public section
set_option backward.isDefEq.respectTransparency false
open Set Function Metric CategoryTheory
open scoped Topology ContinuousMap
noncomputable section
namespace MCWDClassification
open DifferentialGeometry.Homology DifferentialGeometry.Topology

/-- Restore the finite interior branch fibres on an actual surface subspace
such as one connected source-component closure. The covering is required
only over the punctured target; no source-disc decomposition or compactness
of a point-punctured space is assumed. -/
theorem surface_subspace_chart_disc_preimage_euler_restoration
    (k : Type) [Field k]
    {M N : Type} {ι : Type*}
    [TopologicalSpace M] [ChartedSpace ℂ M] [T2Space M]
    [TopologicalSpace N] [ChartedSpace ℂ N] [T2Space N] [Finite ι]
    (f : M → N) (P : Set M) (X : Set N) (hm : MapsTo f P X)
    (c : ι → N) (r : ι → ℝ) (hr : ∀ i, 0 < r i)
    (ht : ∀ i, closedBall (chartAt ℂ (c i) (c i)) (r i) ⊆ (chartAt ℂ (c i)).target)
    (hsub : ∀ i, (chartAt ℂ (c i)).symm ''
      closedBall (chartAt ℂ (c i) (c i)) (r i) ⊆ X)
    (hdis : Pairwise (Disjoint on fun i =>
      (chartAt ℂ (c i)).symm '' closedBall (chartAt ℂ (c i) (c i)) (r i)))
    (hfin : ∀ i, (f ⁻¹' {c i}).Finite)
    (hinterior : ∀ x ∈ P, f x ∈ range c → x ∈ interior P)
    (hcover : IsCoveringMap (fun x : ↥(P ∩ f ⁻¹' (X \ range c)) =>
      (⟨f x.val, x.property.2⟩ : ↥(X \ range c))))
    (hcore : finiteHomologyType k (TopCat.of ↥(P ∩ f ⁻¹' (X \ ⋃ i,
      (chartAt ℂ (c i)).symm '' ball (chartAt ℂ (c i) (c i)) (r i))))) :
    finiteHomologyType k (TopCat.of P) ∧
      eulerChar k (TopCat.of P) =
        eulerChar k (TopCat.of ↥(P ∩ f ⁻¹' (X \ ⋃ i,
          (chartAt ℂ (c i)).symm '' ball (chartAt ℂ (c i) (c i)) (r i)))) +
          (Nat.card {x : P | f x.val ∈ range c} : ℤ) := by
  classical
  let D := fun i => (chartAt ℂ (c i)).symm ''
    ball (chartAt ℂ (c i) (c i)) (r i)
  let B := X \ range c
  let K := X \ ⋃ i, D i
  let T := P ∩ f ⁻¹' B
  let p : T → B := fun x => ⟨f x.val, x.property.2⟩
  let Z : Set P := {x | f x.val ∈ range c}
  have hKB : K ⊆ B := by
    intro z hz
    refine ⟨hz.1, ?_⟩
    rintro ⟨i, rfl⟩
    have hcD : c i ∈ D i :=
      (surface_chart_disc_closure_frontier (c i) (r i) (hr i) (ht i)).2.1
    exact hz.2 (mem_iUnion.mpr ⟨i, hcD⟩)
  obtain ⟨er, _⟩ := finite_surface_chart_disc_covering_puncture_retraction
    X c r hr ht hsub hdis p hcover
  let eA : ↥(p ⁻¹' ((Subtype.val : B → N) ⁻¹' K)) ≃ₜ ↥(P ∩ f ⁻¹' K) := {
    toFun := fun x => ⟨x.val.val, x.val.property.1, x.property⟩
    invFun := fun x => ⟨⟨x.val, x.property.1, hKB x.property.2⟩, x.property.2⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    continuous_toFun := by fun_prop
    continuous_invFun := by fun_prop }
  let erest : ↥(P ∩ f ⁻¹' K) ≃ₕ T :=
    eA.symm.toHomotopyEquiv.trans (er.trans (Homeomorph.Set.univ T).toHomotopyEquiv)
  have hfinT : finiteHomologyType k (TopCat.of T) :=
    (finiteHomologyType_iff_of_homotopyEquiv k
      (X := TopCat.of ↥(P ∩ f ⁻¹' K)) (Y := TopCat.of T) erest).mp hcore
  have hfinite : (f ⁻¹' range c).Finite := by
    apply (Set.finite_iUnion hfin).subset
    rintro x ⟨i, hi⟩
    exact mem_iUnion.mpr ⟨i, hi.symm⟩
  have hZ : Z.Finite := by
    change ((Subtype.val : P → M) ⁻¹' (f ⁻¹' range c)).Finite
    exact hfinite.preimage Subtype.val_injective.injOn
  have hZi : ∀ x ∈ Z, x.val ∈ interior P := fun x hx =>
    hinterior x.val x.property hx
  let e : ↥(Zᶜ) ≃ₜ T := {
    toFun := fun x => ⟨x.val.val, x.val.property, hm x.val.property, x.property⟩
    invFun := fun x => ⟨⟨x.val, x.property.1⟩, x.property.2.2⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    continuous_toFun := by fun_prop
    continuous_invFun := by fun_prop }
  have hfinZ : finiteHomologyType k (TopCat.of ↥(Zᶜ)) :=
    (finiteHomologyType_iff_of_homeomorph k
      (X := TopCat.of ↥(Zᶜ)) (Y := TopCat.of T) e).mpr hfinT
  obtain ⟨hP, hχ⟩ := finite_surface_subspace_puncture_euler_restoration k P Z hZ hZi hfinZ
  have hχpunct : eulerChar k (TopCat.of ↥(Zᶜ)) =
      eulerChar k (TopCat.of ↥(P ∩ f ⁻¹' K)) :=
    (eulerChar_eq_of_homeomorph k (X := TopCat.of ↥(Zᶜ)) (Y := TopCat.of T) e).trans
      (eulerChar_eq_of_homotopyEquiv k
        (X := TopCat.of ↥(P ∩ f ⁻¹' K)) (Y := TopCat.of T) erest).symm
  rw [hχpunct] at hχ
  exact ⟨hP, hχ⟩

#print axioms surface_subspace_chart_disc_preimage_euler_restoration
end MCWDClassification
