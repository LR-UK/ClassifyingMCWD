module
public import MCWDClassification.GeometricLimitFirstExit
public import MCWDClassification.DiscAutomorphismParameterTopology

@[expose] public section
open Set Function Filter Topology
open scoped Topology
noncomputable section
namespace MCWDClassification

/-- Retain the actual powers and subsequence in the compact first-exit
argument. This is used to compare the axes of small deck generators with
those of a nonidentity element of the retained geometric limit. -/
theorem prop52_geometric_limit_first_exit_power_witnesses
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [FirstCountableTopology G]
    (H : ℕ → ClosedSubgroup G) (D : Set G)
    (hlim : GeometricallyConverges (fun n => (H n : Set G)) D)
    (hdisc : ∀ n, DiscreteTopology (H n))
    (htors : ∀ n, IsTorsionFreeSubgroup (H n).toSubgroup)
    (g : ∀ n, H n) (hg : ∀ n, g n ≠ 1)
    (ht : Tendsto (fun n => (g n : G)) atTop (𝓝 1))
    {K : Set G} (hK : IsCompact K) (h1 : (1 : G) ∈ interior K) :
    ∃ (a : G) (m k : ℕ → ℕ), a ∈ D ∧ a ∈ K ∧
      a ∉ interior K ∧ a ≠ 1 ∧ StrictMono k ∧
      (∀ n, (g n : G) ^ m n ∈ K ∧ (g n : G) ^ (m n + 1) ∉ K) ∧
      Tendsto (fun n => (g (k n) : G) ^ m (k n)) atTop (𝓝 a) := by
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
  have haout : a ∉ interior K :=
    isOpen_interior.isClosed_compl.mem_of_tendsto hnext
      (Eventually.of_forall (fun n h => hmout (k n) (interior_subset h)))
  exact ⟨a, m, k, haD, haK, haout, fun h => haout (h.symm ▸ h1), hk,
    fun n => ⟨hm n, hmout n⟩, hta⟩

/-- The power witnesses can be chosen inside any prescribed neighbourhood
of identity; no coordinate convergence is used in their construction. -/
theorem prop52_geometric_limit_power_witnesses_in_nhds
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [FirstCountableTopology G] [LocallyCompactSpace G]
    (H : ℕ → ClosedSubgroup G) (D : Set G)
    (hlim : GeometricallyConverges (fun n => (H n : Set G)) D)
    (hdisc : ∀ n, DiscreteTopology (H n))
    (htors : ∀ n, IsTorsionFreeSubgroup (H n).toSubgroup)
    (g : ∀ n, H n) (hg : ∀ n, g n ≠ 1)
    (ht : Tendsto (fun n => (g n : G)) atTop (𝓝 1))
    {U : Set G} (hU : U ∈ 𝓝 (1 : G)) :
    ∃ (a : G) (m k : ℕ → ℕ), a ∈ D ∧ a ∈ U ∧ a ≠ 1 ∧
      StrictMono k ∧
      Tendsto (fun n => (g (k n) : G) ^ m (k n)) atTop (𝓝 a) := by
  obtain ⟨K, hKn, hKU, hK⟩ := local_compact_nhds hU
  obtain ⟨a, m, k, haD, haK, _, hane, hk, _, htpow⟩ :=
    prop52_geometric_limit_first_exit_power_witnesses H D hlim hdisc htors g hg ht
      hK (mem_interior_iff_mem_nhds.mpr hKn)
  exact ⟨a, m, k, haD, hKU haK, hane, hk, htpow⟩

end MCWDClassification
