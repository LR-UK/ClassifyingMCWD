module
public import MCWDClassification.CommutationLimits
public import Mathlib.Tactic.Group

@[expose] public section
open Filter Topology
namespace MCWDClassification

/-- Conjugates of a fixed nonidentity element cannot converge to the identity
inside a discrete subgroup. -/
theorem eq_one_of_discrete_conjugates_tendsto
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (H : Subgroup G) [DiscreteTopology H] (e d : H)
    (ht : Tendsto (fun n : ℕ => (e.val ^ n) * d.val * (e.val ^ n)⁻¹)
      atTop (𝓝 1)) : d = 1 := by
  have hsub : Tendsto (fun n : ℕ => e ^ n * d * (e ^ n)⁻¹) atTop (𝓝 (1 : H)) :=
    tendsto_subtype_rng.mpr ht
  have hev : ∀ᶠ n in atTop, e ^ n * d * (e ^ n)⁻¹ = 1 :=
    hsub.eventually ((isOpen_discrete ({1} : Set H)).mem_nhds (by simp))
  obtain ⟨n, hn⟩ := hev.exists
  have heq := congrArg (fun x : H => (e ^ n)⁻¹ * x * e ^ n) hn
  simpa only [mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one, mul_inv_cancel,
    one_mul] using heq

end MCWDClassification
