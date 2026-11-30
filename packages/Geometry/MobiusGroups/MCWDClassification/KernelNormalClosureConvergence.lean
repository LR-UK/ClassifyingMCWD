module
public import MCWDClassification.GeometricAlgebraicBridge
public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Order.Filter.Finite

@[expose] public section
open Set Filter Topology
noncomputable section
namespace MCWDClassification

/-- The normal closure of a kernel element stays in the kernel. -/
theorem normalClosure_singleton_le_ker {A G : Type*} [Group A] [Group G]
    (ρ : A →* G) (w : A) (hw : ρ w = 1) :
    Subgroup.normalClosure ({w} : Set A) ≤ ρ.ker := by
  apply Subgroup.normalClosure_le_normal
  intro x hx
  have hxw : x = w := Set.mem_singleton_iff.mp hx
  simpa [hxw] using hw

/-- Algebraic convergence sends every element of this normal closure to the identity. -/
theorem normalClosure_kernel_tendsto {A G : Type*} [Group A] [Group G]
    [TopologicalSpace G] (ρ : ℕ → A →* G) (ρLimit : A →* G)
    (hlim : ∀ x, Tendsto (fun n => ρ n x) atTop (𝓝 (ρLimit x)))
    (w : A) (hw : ρLimit w = 1)
    (x : A) (hx : x ∈ Subgroup.normalClosure ({w} : Set A)) :
    Tendsto (fun n => ρ n x) atTop (𝓝 1) := by
  have hker : ρLimit x = 1 := normalClosure_singleton_le_ker ρLimit w hw hx
  simpa only [hker] using hlim x

/-- Any finite subset of the normal closure eventually enters each prescribed
identity neighbourhood simultaneously. This is the finite input for Zassenhaus. -/
theorem finite_normalClosure_eventually_mem {A G : Type*} [Group A] [Group G]
    [TopologicalSpace G] (ρ : ℕ → A →* G) (ρLimit : A →* G)
    (hlim : ∀ x, Tendsto (fun n => ρ n x) atTop (𝓝 (ρLimit x)))
    (w : A) (hw : ρLimit w = 1) (S : Finset A)
    (hS : ∀ x ∈ S, x ∈ Subgroup.normalClosure ({w} : Set A))
    (U : Set G) (hU : U ∈ 𝓝 (1 : G)) :
    ∀ᶠ n in atTop, ∀ x ∈ S, ρ n x ∈ U := by
  apply (eventually_all_finset S).mpr
  intro x hx
  exact (normalClosure_kernel_tendsto ρ ρLimit hlim w hw x (hS x hx)).eventually hU

end MCWDClassification
