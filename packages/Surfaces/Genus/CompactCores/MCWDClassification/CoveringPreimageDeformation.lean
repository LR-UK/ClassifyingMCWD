module
public import MCWDClassification.External.DifferentialGeometry.Topology.Homology.Punctures.ChartDiskRetract
public import Mathlib.Topology.Homotopy.Lifting

@[expose] public section
set_option backward.isDefEq.respectTransparency false
open Set Function
open scoped Topology ContinuousMap
noncomputable section
namespace MCWDClassification
open DifferentialGeometry.Topology

/-- A stationary deformation onto a subspace lifts through an actual
covering to a deformation onto its full preimage. Mathlib supplies the
continuous homotopy lift; uniqueness of path lifts proves stationarity
upstairs. Neither normality nor connectedness of the covering space is
assumed. -/
theorem covering_preimage_homotopyEquivInclusion_of_deformation
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (p : X → Y) (hp : IsCoveringMap p)
    (A : Set Y) (H : C(unitInterval × Y, Y))
    (hzero : ∀ y, H (0, y) = y)
    (hone : ∀ y, H (1, y) ∈ A)
    (hfix : ∀ t, ∀ y ∈ A, H (t, y) = y) :
    isHomotopyEquivInclusion (p ⁻¹' A) (univ : Set X) := by
  let G : C(unitInterval × X, Y) :=
    ⟨fun q => H (q.1, p q.2),
      H.continuous.comp (continuous_fst.prodMk (hp.continuous.comp continuous_snd))⟩
  let f0 : C(X, X) := ContinuousMap.id X
  have hG0 (x : X) : G (0, x) = p (f0 x) := hzero (p x)
  let Γ := hp.liftHomotopy G f0 hG0
  have hΓproj (t : unitInterval) (x : X) : p (Γ (t, x)) = H (t, p x) :=
    congrFun (hp.liftHomotopy_lifts G f0 hG0) (t, x)
  have hΓzero (x : X) : Γ (0, x) = x := hp.liftHomotopy_zero G f0 hG0 x
  have hΓfix (t : unitInterval) (x : X) (hx : p x ∈ A) : Γ (t, x) = x := by
    have heq : (fun u : unitInterval => Γ (u, x)) = fun _ => x :=
      hp.eq_of_comp_eq
        (Γ.continuous.comp (continuous_id.prodMk continuous_const)) continuous_const
        (by funext u; exact (hΓproj u x).trans (hfix u (p x) hx)) 0 (hΓzero x)
    exact congrFun heq t
  refine isHomotopyEquivInclusion_of_deformation (subset_univ _)
    Γ Γ.continuous.continuousOn (fun x _ => hΓzero x) ?_
    (fun _ _ _ => mem_univ _) (fun t x hx => hΓfix t x hx)
  intro x _
  change p (Γ (1, x)) ∈ A
  rw [hΓproj]
  exact hone (p x)

#print axioms covering_preimage_homotopyEquivInclusion_of_deformation
end MCWDClassification
