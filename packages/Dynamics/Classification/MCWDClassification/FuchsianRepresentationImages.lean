module
public import MCWDClassification.FuchsianGroups
public import MCWDClassification.GeometricAlgebraicBridge
public import Mathlib.Topology.Order
public import Mathlib.GroupTheory.Finiteness

@[expose] public section
open Set Filter
open scoped Topology
noncomputable section
namespace MCWDClassification

/-- Torsion-freeness is inherited by subgroups, using the ordinary
nontrivial-finite-order definition used by the manuscript. -/
theorem torsionFreeSubgroup_of_le {G : Type*} [Group G]
    {K H : Subgroup G} (hKH : K ≤ H) (hH : IsTorsionFreeSubgroup H) :
    IsTorsionFreeSubgroup K := by
  apply (isTorsionFreeSubgroup_iff K).mpr
  intro g n hn hp
  let e : H := ⟨g.val, hKH g.property⟩
  have he : e ^ n = 1 := Subtype.ext (congrArg (fun x : K => (x : G)) hp)
  have he1 := (isTorsionFreeSubgroup_iff H).mp hH e n hn he
  exact Subtype.ext (congrArg (fun x : H => (x : G)) he1)

/-- A subgroup of a discrete subgroup is discrete in its ambient subtype topology. -/
theorem discreteTopology_subgroup_of_le {G : Type*} [Group G] [TopologicalSpace G]
    {K H : Subgroup G} (hKH : K ≤ H) (hH : DiscreteTopology H) : DiscreteTopology K := by
  let := hH
  let f : K → H := fun g => ⟨g.val, hKH g.property⟩
  have hc : Continuous f := continuous_subtype_val.subtype_mk _
  have hi : Function.Injective f := by
    intro a b hab
    exact Subtype.ext (congrArg (fun x : H => (x : G)) hab)
  exact DiscreteTopology.of_continuous_injective hc hi

/-- The finitely generated representation images used in the alternative
reference inherit both required properties from their Fuchsian containers. -/
theorem fuchsian_representation_range {A : Type*} [Group A]
    (H : ClosedSubgroup DiscAut) (hH : IsTorsionFreeFuchsian H)
    (ρ : A →* DiscAut) (hρ : ρ.range ≤ H.toSubgroup) :
    DiscreteTopology ρ.range ∧ IsTorsionFreeSubgroup ρ.range :=
  ⟨discreteTopology_subgroup_of_le hρ hH.1, torsionFreeSubgroup_of_le hρ hH.2⟩

/-- Algebraically convergent finite-generator representations whose images
are discrete and torsion-free, with the distinguished kernel-limit generator.
The external elementary-group conclusion is not assumed here. -/
theorem fuchsian_three_generator_representations
    (H : ℕ → ClosedSubgroup DiscAut) (D : Set DiscAut)
    (hH : ∀ n, IsTorsionFreeFuchsian (H n))
    (hlim : EventuallyGeometricallyConverges (fun n => (H n : Set DiscAut)) D)
    (g : ∀ n, H n) (hg : ∀ n, g n ≠ 1)
    (ht : Tendsto (fun n => (g n : DiscAut)) atTop (𝓝 1))
    (a b : DiscAut) (ha : a ∈ D) (hb : b ∈ D) :
    ∃ (ρ : ℕ → FreeGroup (Fin 3) →* DiscAut) (ρLimit : FreeGroup (Fin 3) →* DiscAut),
      (∀ w, Tendsto (fun n => ρ n w) atTop (𝓝 (ρLimit w))) ∧
      (∀ n, (ρ n).range ≤ (H n).toSubgroup) ∧
      (∀ n, DiscreteTopology (ρ n).range ∧ IsTorsionFreeSubgroup (ρ n).range ∧
        Group.FG (ρ n).range) ∧
      (∀ n, ρ n (FreeGroup.of 0) = (g n : DiscAut)) ∧
      (∀ n, ρ n (FreeGroup.of 0) ≠ 1) ∧
      ρLimit (FreeGroup.of 0) = 1 ∧ ρLimit (FreeGroup.of 1) = a ∧ ρLimit (FreeGroup.of 2) = b := by
  obtain ⟨ρ, ρLimit, hconv, hrange, hzero, hne, hlimzero, hlima, hlimb⟩ :=
    geometric_limit_three_generator_representations (fun n => (H n).toSubgroup)
      D hlim g hg ht a b ha hb
  refine ⟨ρ, ρLimit, hconv, hrange, ?_, hzero, hne, hlimzero, hlima, hlimb⟩
  intro n
  have h := fuchsian_representation_range (H n) (hH n) (ρ n) (hrange n)
  exact ⟨h.1, h.2, inferInstance⟩
end MCWDClassification


