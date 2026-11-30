module
public import MCWDClassification.GeometricLimitFirstExit
public import MCWDClassification.DiscAutomorphismParameterTopology
public import Mathlib.Topology.Compactness.LocallyCompact

@[expose] public section
open Set Function Filter Topology
open scoped Topology
noncomputable section
namespace MCWDClassification

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [FirstCountableTopology G] [LocallyCompactSpace G]

/-- The compact first-exit argument supplies nonidentity limit elements in
 every neighbourhood of identity, as asserted at manuscript line 490. -/
theorem geometric_limit_nonidentity_in_nhds
    (H : ℕ → ClosedSubgroup G) (D : Set G)
    (hlim : GeometricallyConverges (fun n => (H n : Set G)) D)
    (hdisc : ∀ n, DiscreteTopology (H n))
    (htors : ∀ n, IsTorsionFreeSubgroup (H n).toSubgroup)
    (g : ∀ n, H n) (hg : ∀ n, g n ≠ 1)
    (ht : Tendsto (fun n => (g n : G)) atTop (𝓝 1))
    {U : Set G} (hU : U ∈ 𝓝 (1 : G)) :
    ∃ a ∈ D, a ∈ U ∧ a ≠ 1 := by
  obtain ⟨K, hKn, hKU, hK⟩ := local_compact_nhds hU
  obtain ⟨a, haD, haK, hane⟩ := geometric_limit_nonidentity_in_compact
    H D hlim hdisc htors g hg ht hK (mem_interior_iff_mem_nhds.mpr hKn)
  exact ⟨a, haD, hKU haK, hane⟩

/-- Nondiscreteness of the limit in the setting used by Theorem 2.9.
 The separate commutativity and classification steps are not assumed or proved here. -/
theorem geometric_limit_not_discrete
    (H : ℕ → ClosedSubgroup G) (D : ClosedSubgroup G)
    (hlim : GeometricallyConverges (fun n => (H n : Set G)) (D : Set G))
    (hdisc : ∀ n, DiscreteTopology (H n))
    (htors : ∀ n, IsTorsionFreeSubgroup (H n).toSubgroup)
    (g : ∀ n, H n) (hg : ∀ n, g n ≠ 1)
    (ht : Tendsto (fun n => (g n : G)) atTop (𝓝 1)) :
    ¬ DiscreteTopology D := by
  intro hd
  let := hd
  obtain ⟨U, hUopen, hUeq⟩ := isOpen_induced_iff.mp (isOpen_discrete ({(1 : D)} : Set D))
  have h1U : (1 : G) ∈ U := by
    have h : (1 : D) ∈ (Subtype.val ⁻¹' U : Set D) := by
      rw [hUeq]
      exact mem_singleton 1
    exact h
  obtain ⟨a, haD, haU, hane⟩ := geometric_limit_nonidentity_in_nhds
    H (D : Set G) hlim hdisc htors g hg ht (hUopen.mem_nhds h1U)
  have ha : (⟨a, haD⟩ : D) ∈ (Subtype.val ⁻¹' U : Set D) := haU
  rw [hUeq] at ha
  exact hane (congrArg Subtype.val (mem_singleton_iff.mp ha))

/-- The nondiscreteness conclusion for the precise approximating groups in 2.9. -/
theorem fuchsian_geometric_limit_not_discrete
    (H : ℕ → ClosedSubgroup DiscAut) (D : ClosedSubgroup DiscAut)
    (hlim : GeometricallyConverges (fun n => (H n : Set DiscAut)) (D : Set DiscAut))
    (hH : ∀ n, IsTorsionFreeFuchsian (H n))
    (g : ∀ n, H n) (hg : ∀ n, g n ≠ 1)
    (ht : Tendsto (fun n => (g n : DiscAut)) atTop (𝓝 1)) :
    ¬ DiscreteTopology D :=
  geometric_limit_not_discrete H D hlim (fun n => (hH n).1)
    (fun n => (hH n).2) g hg ht

end MCWDClassification
