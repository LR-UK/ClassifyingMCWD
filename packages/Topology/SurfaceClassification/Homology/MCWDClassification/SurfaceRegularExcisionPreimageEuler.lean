module
public import MCWDClassification.SurfaceRegularExcisionPreimageHomotopy
public import MCWDClassification.SurfaceSubspaceInteriorEuler
public import Mathlib.Data.Set.Finite.Lattice

@[expose] public section
set_option backward.isDefEq.respectTransparency false
open Set Function Metric CategoryTheory
open scoped Topology ContinuousMap Manifold
noncomputable section
namespace MCWDClassification
open DifferentialGeometry.Homology DifferentialGeometry.Topology

/-- Restore the actual finite fibres over the specified excised chart-disc
centres. The restored source is the full preimage, not an assumed union
of source chart discs. Compactness is not asserted for punctured spaces. -/
theorem surface_regular_chart_disc_preimage_euler_restoration
    (k : Type) [Field k]
    {M N : Type} {ι : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    [IsManifold 𝓘(ℂ) 1 M] [TopologicalSpace N] [ChartedSpace ℂ N]
    [IsManifold 𝓘(ℂ) 1 N] [T2Space M] [T2Space N] [Finite ι]
    (f : M → N) (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f)
    (ho : IsOpenMap f) (hp : IsProperMap f)
    (X : Set N) (c : ι → N) (r : ι → ℝ) (hr : ∀ i, 0 < r i)
    (ht : ∀ i, closedBall (chartAt ℂ (c i) (c i)) (r i) ⊆ (chartAt ℂ (c i)).target)
    (hsub : ∀ i, (chartAt ℂ (c i)).symm ''
      closedBall (chartAt ℂ (c i) (c i)) (r i) ⊆ X)
    (hdis : Pairwise (Disjoint on fun i =>
      (chartAt ℂ (c i)).symm '' closedBall (chartAt ℂ (c i) (c i)) (r i)))
    (hreg : ∀ x, f x ∈ X \ range c →
      deriv (surfaceMapInCharts f x) (chartAt ℂ x x) ≠ 0)
    (hcore : finiteHomologyType k (TopCat.of ↥(f ⁻¹' (X \ ⋃ i,
      (chartAt ℂ (c i)).symm '' ball (chartAt ℂ (c i) (c i)) (r i))))) :
    finiteHomologyType k (TopCat.of ↥(f ⁻¹' X)) ∧
      eulerChar k (TopCat.of ↥(f ⁻¹' X)) =
        eulerChar k (TopCat.of ↥(f ⁻¹' (X \ ⋃ i,
          (chartAt ℂ (c i)).symm '' ball (chartAt ℂ (c i) (c i)) (r i)))) +
          (Nat.card {x : ↥(f ⁻¹' X) | f x.val ∈ range c} : ℤ) := by
  classical
  let D := fun i => (chartAt ℂ (c i)).symm ''
    ball (chartAt ℂ (c i) (c i)) (r i)
  let K := fun i => (chartAt ℂ (c i)).symm ''
    closedBall (chartAt ℂ (c i) (c i)) (r i)
  let P := f ⁻¹' X
  let T := f ⁻¹' (X \ range c)
  let Z : Set P := {x | f x.val ∈ range c}
  have hgeom (i : ι) := surface_chart_disc_closure_frontier (c i) (r i) (hr i) (ht i)
  have hcD (i : ι) : c i ∈ D i := (hgeom i).2.1
  have hDo (i : ι) : IsOpen (D i) := (hgeom i).1
  have hDK (i : ι) : D i ⊆ K i := image_mono ball_subset_closedBall
  obtain ⟨er⟩ := surface_regular_chart_disc_preimage_homotopyEquiv
    f hf ho hp X c r hr ht hsub hdis hreg
  have hfinT : finiteHomologyType k (TopCat.of T) :=
    (finiteHomologyType_iff_of_homotopyEquiv k
      (X := TopCat.of ↥(f ⁻¹' (X \ ⋃ i, D i))) (Y := TopCat.of T) er).mp hcore
  have hfinite : (f ⁻¹' range c).Finite := by
    have h := Set.finite_iUnion (fun i : ι =>
      finite_fibre_of_proper_open_holomorphic hp ho hf (c i))
    apply h.subset
    rintro x ⟨i, hi⟩
    exact mem_iUnion.mpr ⟨i, hi.symm⟩
  have hZ : Z.Finite := by
    change ((Subtype.val : P → M) ⁻¹' (f ⁻¹' range c)).Finite
    exact hfinite.preimage Subtype.val_injective.injOn
  have hZi : ∀ x ∈ Z, x.val ∈ interior P := by
    rintro x ⟨i, hi⟩
    have hx : x.val ∈ f ⁻¹' D i := by
      change f x.val ∈ D i
      rw [← hi]
      exact hcD i
    exact interior_mono (preimage_mono ((hDK i).trans (hsub i)))
      ((hDo i).preimage hf.continuous |>.interior_eq.symm ▸ hx)
  let e : ↥(Zᶜ) ≃ₜ ↥T := {
    toFun := fun x => ⟨x.val.val, x.val.property, x.property⟩
    invFun := fun x => ⟨⟨x.val, x.property.1⟩, x.property.2⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    continuous_toFun := by fun_prop
    continuous_invFun := by fun_prop }
  have hfinZ : finiteHomologyType k (TopCat.of ↥(Zᶜ)) :=
    (finiteHomologyType_iff_of_homeomorph k
      (X := TopCat.of ↥(Zᶜ)) (Y := TopCat.of T) e).mpr hfinT
  obtain ⟨hP, hχ⟩ := finite_surface_subspace_puncture_euler_restoration k P Z hZ hZi hfinZ
  have hχpunct : eulerChar k (TopCat.of ↥(Zᶜ)) =
      eulerChar k (TopCat.of ↥(f ⁻¹' (X \ ⋃ i, D i))) :=
    (eulerChar_eq_of_homeomorph k (X := TopCat.of ↥(Zᶜ)) (Y := TopCat.of T) e).trans
      (eulerChar_eq_of_homotopyEquiv k
        (X := TopCat.of ↥(f ⁻¹' (X \ ⋃ i, D i))) (Y := TopCat.of T) er).symm
  rw [hχpunct] at hχ
  exact ⟨hP, hχ⟩

#print axioms surface_regular_chart_disc_preimage_euler_restoration
end MCWDClassification
