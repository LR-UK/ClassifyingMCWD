module
public import MCWDClassification.MeromorphicWanderingPoints
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Topology.Homeomorph.Lemmas
public import Mathlib.Topology.Compactification.OnePoint.Basic

@[expose] public section
open Set Function
open scoped OnePoint
noncomputable section
namespace MCWDClassification

/-- The complement in the sphere, including infinity, of a plane domain.
Keeping infinity is essential for the ordinary notion of connectivity. -/
def sphereComplement (U : Set ℂ) : Set (OnePoint ℂ) :=
  (((↑) : ℂ → OnePoint ℂ) '' U)ᶜ

/-- Connectivity is the number of complementary sphere components. Every
infinite number of components is recorded as top in ℕ∞, never as zero. -/
def sphereConnectivity (U : Set ℂ) : ℕ∞ :=
  ENat.card (ConnectedComponents (sphereComplement U))

@[simp] theorem infinity_mem_sphereComplement (U : Set ℂ) :
    (∞ : OnePoint ℂ) ∈ sphereComplement U := by
  simp [sphereComplement]

theorem one_le_sphereConnectivity (U : Set ℂ) : 1 ≤ sphereConnectivity U := by
  apply (ENat.one_le_card_iff_nonempty _).mpr
  exact ⟨ConnectedComponents.mk ⟨∞, infinity_mem_sphereComplement U⟩⟩

@[simp] theorem sphereConnectivity_eq_top (U : Set ℂ) :
    sphereConnectivity U = ⊤ ↔ Infinite (ConnectedComponents (sphereComplement U)) :=
  ENat.card_eq_top

@[simp] theorem sphereConnectivity_lt_top (U : Set ℂ) :
    sphereConnectivity U < ⊤ ↔ Finite (ConnectedComponents (sphereComplement U)) :=
  ENat.card_lt_top

/-- The component count only depends on the actual topology of the
complement; reuse Mathlib's induced homeomorphism on connected components. -/
theorem sphereConnectivity_eq_of_complement_homeomorph {U V : Set ℂ}
    (e : sphereComplement U ≃ₜ sphereComplement V) :
    sphereConnectivity U = sphereConnectivity V := by
  have hfibre : ∀ y, IsConnected (e ⁻¹' {y}) := by
    intro y
    have heq : e ⁻¹' {y} = {e.symm y} := by
      ext x
      simp only [mem_preimage, mem_singleton_iff]
      constructor
      · intro h
        exact e.injective (h.trans (e.apply_symm_apply y).symm)
      · intro h
        exact (congrArg e h).trans (e.apply_symm_apply y)
    rw [heq]
    exact isConnected_singleton
  exact ENat.card_congr
    ((e.isQuotientMap.isCoinducing).connectedComponentsHomeomorph hfibre).toEquiv

/-- Component cardinality one is precisely connectedness, including
nonemptiness. This separates the elementary component-count bridge from
the further planar simple-connectivity theorem needed later. -/
theorem connectedComponents_card_eq_one_iff {X : Type*} [TopologicalSpace X] :
    ENat.card (ConnectedComponents X) = 1 ↔ ConnectedSpace X := by
  constructor
  · intro h
    have hsub : Subsingleton (ConnectedComponents X) :=
      (ENat.card_le_one_iff_subsingleton _).mp (le_of_eq h)
    have hne : Nonempty (ConnectedComponents X) :=
      (ENat.one_le_card_iff_nonempty _).mp (ge_of_eq h)
    obtain ⟨x⟩ := ConnectedComponents.nonempty_iff_nonempty.mp hne
    apply connectedSpace_iff_connectedComponent.mpr
    refine ⟨x, eq_univ_iff_forall.mpr (fun y => ?_)⟩
    exact ConnectedComponents.coe_eq_coe'.mp (hsub.elim (ConnectedComponents.mk y)
      (ConnectedComponents.mk x))
  · intro h
    let := h
    exact le_antisymm ENat.card_le_one
      ((ENat.one_le_card_iff_nonempty _).mpr inferInstance)

@[simp] theorem sphereConnectivity_eq_one (U : Set ℂ) :
    sphereConnectivity U = 1 ↔ IsConnected (sphereComplement U) := by
  rw [sphereConnectivity, connectedComponents_card_eq_one_iff, isConnected_iff_connectedSpace]

end MCWDClassification

namespace WanderingDynamics.PlaneMeromorphicMap

/-- The connectivity sequence of the actual forward Fatou components,
with the same auxiliary point used by all wandering-system interfaces. -/
def wanderingConnectivity (f : PlaneMeromorphicMap) {U : Set ℂ}
    (hU : f.IsWanderingDomain U) (n : ℕ) : ℕ∞ :=
  MCWDClassification.sphereConnectivity (f.forwardComponent (f.wanderingBasePoint hU) n)

/-- Eventual connectivity retains both finite values and infinity. -/
def HasEventualConnectivity (f : PlaneMeromorphicMap) {U : Set ℂ}
    (hU : f.IsWanderingDomain U) (c : ℕ∞) : Prop :=
  ∃ N : ℕ, ∀ n ≥ N, f.wanderingConnectivity hU n = c

@[simp] theorem wanderingConnectivity_zero (f : PlaneMeromorphicMap) {U : Set ℂ}
    (hU : f.IsWanderingDomain U) :
    f.wanderingConnectivity hU 0 = MCWDClassification.sphereConnectivity U := by
  unfold wanderingConnectivity
  rw [f.forwardComponent_zero_eq hU (f.wanderingBasePoint hU).property]

theorem one_le_wanderingConnectivity (f : PlaneMeromorphicMap) {U : Set ℂ}
    (hU : f.IsWanderingDomain U) (n : ℕ) : 1 ≤ f.wanderingConnectivity hU n :=
  MCWDClassification.one_le_sphereConnectivity _

end WanderingDynamics.PlaneMeromorphicMap
