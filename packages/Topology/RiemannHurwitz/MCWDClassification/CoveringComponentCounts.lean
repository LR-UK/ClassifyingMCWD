module
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Basic.Finite.Sigma
public import Mathlib.SetTheory.Cardinal.Finite

@[expose] public section
open Set Function Topology
open scoped BigOperators
noncomputable section
namespace MCWDClassification

/-- One chosen fibre over each path-connected piece of a disjoint-union
base meets every connected component of the covering space. The points
are obtained by actual path lifting, with no normality assumption. -/
theorem covering_selected_fibres_components_surjective
    {E : Type*} [TopologicalSpace E] {J : Type*} {Y : J → Type*}
    [∀ j, TopologicalSpace (Y j)] [∀ j, PathConnectedSpace (Y j)]
    (p : E → Σ j, Y j) (hc : IsCoveringMap p) (y : ∀ j, Y j) :
    Surjective (fun a : Σ j, ↥(p ⁻¹' {Sigma.mk j (y j)}) =>
      ConnectedComponents.mk a.2.val) := by
  intro c
  obtain ⟨e, rfl⟩ := ConnectedComponents.surjective_coe c
  let j : J := (p e).1
  let γ : Path (p e) (Sigma.mk j (y j)) :=
    (PathConnectedSpace.somePath (p e).2 (y j)).map continuous_sigmaMk
  have hzero : γ 0 = p e := γ.source
  let Γ := hc.liftPath γ.toContinuousMap e hzero
  have hΓzero : Γ 0 = e := hc.liftPath_zero γ.toContinuousMap e hzero
  have hΓone : p (Γ 1) = Sigma.mk j (y j) :=
    (congrFun (hc.liftPath_lifts γ.toContinuousMap e hzero) 1).trans γ.target
  refine ⟨⟨j, ⟨Γ 1, hΓone⟩⟩, ?_⟩
  apply ConnectedComponents.coe_eq_coe'.mpr
  have hpre : IsPreconnected (range Γ) := isPreconnected_range Γ.continuous
  exact (hpre.subset_connectedComponent ⟨0, hΓzero⟩) ⟨1, rfl⟩

/-- The number of connected components upstairs is bounded by the number
of sheets times the number of path-connected base pieces. Finiteness of
all selected fibres is explicit, and finiteness of the component set is
proved before using its natural-number cardinality. This is the boundary-
component count used in Bolsch's inequality (3.15), once the actual boundary
cover and its Jordan-component decomposition have been supplied. -/
theorem covering_components_finite_and_card_le
    {E : Type*} [TopologicalSpace E] {J : Type*} [Finite J] {Y : J → Type*}
    [∀ j, TopologicalSpace (Y j)] [∀ j, PathConnectedSpace (Y j)]
    (p : E → Σ j, Y j) (hc : IsCoveringMap p) (y : ∀ j, Y j)
    [∀ j, Finite ↥(p ⁻¹' {Sigma.mk j (y j)})]
    (d : ℕ) (hd : ∀ j, Nat.card ↥(p ⁻¹' {Sigma.mk j (y j)}) = d) :
    Finite (ConnectedComponents E) ∧ Nat.card (ConnectedComponents E) ≤ d * Nat.card J := by
  classical
  let q := fun a : Σ j, ↥(p ⁻¹' {Sigma.mk j (y j)}) => ConnectedComponents.mk a.2.val
  have hq : Surjective q := covering_selected_fibres_components_surjective p hc y
  have hfinite : Finite (ConnectedComponents E) := Finite.of_surjective q hq
  refine ⟨hfinite, ?_⟩
  calc
    Nat.card (ConnectedComponents E) ≤ Nat.card (Σ j, ↥(p ⁻¹' {Sigma.mk j (y j)})) :=
      Nat.card_le_card_of_surjective q hq
    _ = d * Nat.card J := by
      let := Fintype.ofFinite J
      rw [Nat.card_sigma]
      simp only [hd, Finset.sum_const, nsmul_eq_mul]
      simp [Nat.card_eq_fintype_card, Nat.mul_comm]

end MCWDClassification
