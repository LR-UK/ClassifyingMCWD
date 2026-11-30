module
public import MCWDClassification.DiscreteGroupPowers
public import MCWDClassification.GeometricLimits
public import Mathlib.Topology.Sequences

@[expose] public section
open Set Function Filter Topology
open scoped Topology
noncomputable section
namespace MCWDClassification

/-- The last power inside a set before its first exit. -/
theorem exists_last_power_in_set {G : Type*} [Monoid G] (g : G) {K : Set G}
    (h1 : 1 ∈ K) (hex : ∃ n : ℕ, g ^ n ∉ K) :
    ∃ m : ℕ, g ^ m ∈ K ∧ g ^ (m + 1) ∉ K := by
  classical
  have hn : Nat.find hex ≠ 0 := by
    intro hz
    have h := Nat.find_spec hex
    rw [hz, pow_zero] at h
    exact h h1
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hn
  refine ⟨m, ?_, ?_⟩
  · by_contra h
    have hle := Nat.find_min' hex h
    omega
  · simpa only [hm, Nat.succ_eq_add_one] using Nat.find_spec hex

/-- A first-exit argument for the nondiscreteness step at source line 490.
 A geometric limit contains a nonidentity element in each compact neighbourhood
 of the identity when nontrivial torsion-free discrete elements tend to identity. -/
theorem geometric_limit_nonidentity_in_compact {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [FirstCountableTopology G]
    (H : ℕ → ClosedSubgroup G) (D : Set G)
    (hlim : GeometricallyConverges (fun n => (H n : Set G)) D)
    (hdisc : ∀ n, DiscreteTopology (H n))
    (htors : ∀ n, IsTorsionFreeSubgroup (H n).toSubgroup)
    (g : ∀ n, H n) (hg : ∀ n, g n ≠ 1)
    (ht : Tendsto (fun n => (g n : G)) atTop (𝓝 1))
    {K : Set G} (hK : IsCompact K) (h1 : (1 : G) ∈ interior K) :
    ∃ a ∈ D, a ∈ K ∧ a ≠ 1 := by
  have hex (n : ℕ) : ∃ m : ℕ, (g n : G) ^ m ∉ K := by
    let := hdisc n
    exact torsionFree_discrete_exists_pow_outside (H n) (htors n) (g n) (hg n) hK
  choose m hm hmout using fun n =>
    exists_last_power_in_set (g n : G) (interior_subset h1) (hex n)
  obtain ⟨a, haK, k, hk, hta⟩ := hK.tendsto_subseq hm
  have haD : a ∈ D := hlim.1 k hk
    (fun n => (g (k n) : G) ^ m (k n)) a
    (fun n => (H (k n)).pow_mem (g (k n)).property _) hta
  have hnext : Tendsto (fun n => (g (k n) : G) ^ (m (k n) + 1))
      atTop (𝓝 a) := by
    simpa only [Function.comp_def, pow_succ, mul_one] using
      hta.mul (ht.comp hk.tendsto_atTop)
  have haout : a ∈ (interior K)ᶜ :=
    isOpen_interior.isClosed_compl.mem_of_tendsto hnext
      (Eventually.of_forall (fun n h => hmout (k n) (interior_subset h)))
  exact ⟨a, haD, haK, fun h => haout (h.symm ▸ h1)⟩

end MCWDClassification
