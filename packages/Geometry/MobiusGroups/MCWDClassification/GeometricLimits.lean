module
public import MCWDClassification.Definitions
public import Mathlib.Topology.Algebra.Group.ClosedSubgroup

@[expose] public section
open Set Filter Function
open scoped Topology
namespace MCWDClassification

/-- Any convergent full sequence of selected points belongs to the geometric
limit, by clause (i) with the identity subsequence. -/
theorem GeometricallyConverges.mem_of_tendsto {X : Type*} [TopologicalSpace X]
    {C : ℕ → Set X} {D : Set X} (h : GeometricallyConverges C D)
    {u : ℕ → X} {a : X} (hu : ∀ n, u n ∈ C n) (ht : Tendsto u atTop (𝓝 a)) : a ∈ D :=
  h.1 id strictMono_id u a hu ht

/-- The two source clauses determine at most one geometric limit. -/
theorem GeometricallyConverges.unique {X : Type*} [TopologicalSpace X]
    {C : ℕ → Set X} {D E : Set X} (hD : GeometricallyConverges C D)
    (hE : GeometricallyConverges C E) : D = E := by
  apply Subset.antisymm
  · intro a ha
    obtain ⟨u, hu, ht⟩ := hD.2 a ha
    exact hE.mem_of_tendsto hu ht
  · intro a ha
    obtain ⟨u, hu, ht⟩ := hE.2 a ha
    exact hD.mem_of_tendsto hu ht

/-- Geometric convergence passes to subsequences without changing either
clause of the author's definition. -/
theorem GeometricallyConverges.subsequence {X : Type*} [TopologicalSpace X]
    {C : ℕ → Set X} {D : Set X} (h : GeometricallyConverges C D)
    {k : ℕ → ℕ} (hk : StrictMono k) : GeometricallyConverges (C ∘ k) D := by
  constructor
  · intro j hj u a hu ht
    exact h.1 (k ∘ j) (hk.comp hj) u a hu ht
  · intro a ha
    obtain ⟨u, hu, ht⟩ := h.2 a ha
    exact ⟨u ∘ k, fun n => hu (k n), ht.comp hk.tendsto_atTop⟩

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

omit [IsTopologicalGroup G] in
/-- Identity survives geometric limits of subgroups. -/
theorem geometric_limit_one_mem {H : ℕ → Subgroup G} {D : Set G}
    (h : GeometricallyConverges (fun n => (H n : Set G)) D) : (1 : G) ∈ D :=
  h.mem_of_tendsto (fun n => (H n).one_mem) tendsto_const_nhds

/-- Multiplication survives geometric limits: approximate both factors along
the full sequence, multiply, then apply clause (i). -/
theorem geometric_limit_mul_mem {H : ℕ → Subgroup G} {D : Set G}
    (h : GeometricallyConverges (fun n => (H n : Set G)) D)
    {a b : G} (ha : a ∈ D) (hb : b ∈ D) : a * b ∈ D := by
  obtain ⟨u, hu, htu⟩ := h.2 a ha
  obtain ⟨v, hv, htv⟩ := h.2 b hb
  exact h.mem_of_tendsto (fun n => (H n).mul_mem (hu n) (hv n)) (htu.mul htv)

/-- Inversion survives geometric limits by continuity of inversion. -/
theorem geometric_limit_inv_mem {H : ℕ → Subgroup G} {D : Set G}
    (h : GeometricallyConverges (fun n => (H n : Set G)) D)
    {a : G} (ha : a ∈ D) : a⁻¹ ∈ D := by
  obtain ⟨u, hu, ht⟩ := h.2 a ha
  exact h.mem_of_tendsto (fun n => (H n).inv_mem (hu n)) ht.inv

/-- A closed geometric limit of subgroups is a closed subgroup. This supplies
the subgroup-preservation step needed for the compactness input in Theorem 2.8. -/
def geometricLimitClosedSubgroup (H : ℕ → Subgroup G) (D : Set G)
    (hD : IsClosed D) (h : GeometricallyConverges (fun n => (H n : Set G)) D) :
    ClosedSubgroup G where
  carrier := D
  one_mem' := geometric_limit_one_mem h
  mul_mem' := geometric_limit_mul_mem h
  inv_mem' := geometric_limit_inv_mem h
  isClosed' := hD

@[simp] theorem geometricLimitClosedSubgroup_coe (H : ℕ → Subgroup G) (D : Set G)
    (hD : IsClosed D) (h : GeometricallyConverges (fun n => (H n : Set G)) D) :
    (geometricLimitClosedSubgroup H D hD h : Set G) = D := rfl

end MCWDClassification
