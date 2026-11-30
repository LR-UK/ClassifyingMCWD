module
public import MCWDClassification.FiniteRamificationSupport
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

@[expose] public section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function
open scoped BigOperators
namespace MCWDClassification

/-- Partition the supported ramification by its actual finite target
values, including regular points in those fibres with contribution zero. -/
theorem totalRamification_eq_sum_fibres
    {f : ℂ → ℂ} {U M : Set ℂ} (s : Finset ℂ)
    (hfin : ∀ y : ↥(s : Set ℂ), (U ∩ f ⁻¹' {(y : ℂ)}).Finite)
    (hsub : U ∩ f ⁻¹' (s : Set ℂ) ⊆ M) (hMU : M ⊆ U)
    (hzero : ∀ z ∈ M, f z ∉ (s : Set ℂ) → ramificationMultiplicity f z = 0) :
    totalRamification f M =
      ∑ y : ↥(s : Set ℂ), totalRamification f (U ∩ f ⁻¹' {(y : ℂ)}) := by
  classical
  let I := ↥(s : Set ℂ)
  let _ (y : I) : Fintype ↥(U ∩ f ⁻¹' {(y : ℂ)}) := (hfin y).fintype
  let J := Σ y : I, ↥(U ∩ f ⁻¹' {(y : ℂ)})
  let T := U ∩ f ⁻¹' (s : Set ℂ)
  let e : T ≃ J := {
    toFun := fun z => ⟨⟨f z, z.property.2⟩, ⟨z.val, z.property.1, rfl⟩⟩
    invFun := fun a => ⟨a.2.val, a.2.property.1, by
      change f a.2.val ∈ (s : Set ℂ)
      rw [show f a.2.val = (a.1 : ℂ) from a.2.property.2]
      exact a.1.property⟩
    left_inv := fun _ => rfl
    right_inv := by
      rintro ⟨⟨y, hy⟩, ⟨z, hzU, hzy⟩⟩
      change f z = y at hzy
      subst y
      rfl }
  let : Finite T := Finite.of_equiv J e.symm
  have hT : T.Finite := Set.toFinite T
  let := hT.fintype
  have hzeroT : ∀ z ∈ M, z ∉ T → ramificationMultiplicity f z = 0 := by
    intro z hz hzT
    exact hzero z hz (fun hzs => hzT ⟨hMU hz, hzs⟩)
  calc
    totalRamification f M = ∑ z ∈ hT.toFinset, ramificationMultiplicity f z :=
      totalRamification_eq_sum_of_finite_support hT hsub hzeroT
    _ = ∑ z : T, ramificationMultiplicity f z :=
      Finset.sum_subtype hT.toFinset (fun _ => Set.mem_toFinset) (ramificationMultiplicity f)
    _ = ∑ a : J, ramificationMultiplicity f a.2 :=
      e.sum_comp (fun a : J => ramificationMultiplicity f a.2)
    _ = ∑ y : I, ∑ z : ↥(U ∩ f ⁻¹' {(y : ℂ)}), ramificationMultiplicity f z :=
      Fintype.sum_sigma _
    _ = _ := by
      apply Finset.sum_congr rfl
      intro y _
      exact ((Finset.sum_subtype (hfin y).toFinset (fun _ => Set.mem_toFinset)
        (ramificationMultiplicity f)).symm).trans
          (totalRamification_eq_sum_of_finite (hfin y)).symm

end MCWDClassification
