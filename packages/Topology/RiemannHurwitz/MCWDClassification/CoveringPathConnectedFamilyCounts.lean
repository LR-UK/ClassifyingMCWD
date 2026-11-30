module
public import MCWDClassification.CoveringComponentCounts

@[expose] public section
open Set Function Topology
noncomputable section
namespace MCWDClassification

/-- Selected fibres over a path-connected cover of the actual base meet
every source component. Unlike a disjoint-union model, the base and its
subsets keep their original topology. Mathlib supplies the actual lifts. -/
theorem covering_fibres_components_surjective_of_pathConnected_cover
    {E Y J : Type*} [TopologicalSpace E] [TopologicalSpace Y]
    (p : E → Y) (hc : IsCoveringMap p) (S : J → Set Y)
    (hS : ∀ j, IsPathConnected (S j)) (hcover : ∀ b, ∃ j, b ∈ S j)
    (y : J → Y) (hy : ∀ j, y j ∈ S j) :
    Surjective (fun a : Σ j, ↥(p ⁻¹' {y j}) => ConnectedComponents.mk a.2.val) := by
  intro c
  obtain ⟨e, rfl⟩ := ConnectedComponents.surjective_coe c
  obtain ⟨j, he⟩ := hcover (p e)
  obtain ⟨γ, _⟩ := (hS j).joinedIn (p e) he (y j) (hy j)
  let Γ := hc.liftPath γ.toContinuousMap e γ.source
  have hzero : Γ 0 = e := hc.liftPath_zero γ.toContinuousMap e γ.source
  have hone : p (Γ 1) = y j :=
    (congrFun (hc.liftPath_lifts γ.toContinuousMap e γ.source) 1).trans γ.target
  refine ⟨⟨j, ⟨Γ 1, hone⟩⟩, ?_⟩
  apply ConnectedComponents.coe_eq_coe'.mpr
  exact ((isPreconnected_range Γ.continuous).subset_connectedComponent ⟨0, hzero⟩) ⟨1, rfl⟩

/-- A finite path-connected base cover and finite selected fibres give
the actual source-component bound. Finiteness is proved before `Nat.card`
is used. The cover need not be normal and its pieces need not be disjoint. -/
theorem covering_components_bound_of_pathConnected_cover
    {E Y J : Type*} [TopologicalSpace E] [TopologicalSpace Y] [Finite J]
    (p : E → Y) (hc : IsCoveringMap p) (S : J → Set Y)
    (hS : ∀ j, IsPathConnected (S j)) (hcover : ∀ b, ∃ j, b ∈ S j)
    (y : J → Y) (hy : ∀ j, y j ∈ S j) [∀ j, Finite ↥(p ⁻¹' {y j})]
    (d : ℕ) (hd : ∀ j, Nat.card ↥(p ⁻¹' {y j}) = d) :
    Finite (ConnectedComponents E) ∧ Nat.card (ConnectedComponents E) ≤ d * Nat.card J := by
  classical
  let q := fun a : Σ j, ↥(p ⁻¹' {y j}) => ConnectedComponents.mk a.2.val
  have hq : Surjective q :=
    covering_fibres_components_surjective_of_pathConnected_cover p hc S hS hcover y hy
  refine ⟨Finite.of_surjective q hq, ?_⟩
  calc
    Nat.card (ConnectedComponents E) ≤ Nat.card (Σ j, ↥(p ⁻¹' {y j})) :=
      Nat.card_le_card_of_surjective q hq
    _ = d * Nat.card J := by
      let := Fintype.ofFinite J
      rw [Nat.card_sigma]
      simp only [hd, Finset.sum_const, nsmul_eq_mul]
      simp [Nat.card_eq_fintype_card, Nat.mul_comm]

end MCWDClassification
