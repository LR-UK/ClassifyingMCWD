module
public import MCWDClassification.DiscAutomorphismActionCompactness
public import MCWDClassification.DiscreteGroupPowers
public import Mathlib.Topology.Order.Compact
public import Mathlib.Order.Filter.Finite

@[expose] public section
open Set Filter Topology AreaDeficit.Surfaces
open scoped Topology
noncomputable section
namespace MCWDClassification

/-- Only finitely many elements of a closed discrete disc group move a
compact set to meet itself, as used in the author's compact-uniform argument. -/
theorem finite_discGroup_compact_intersections
    (H : ClosedSubgroup DiscAut) [DiscreteTopology H]
    (K : Set unitDisc) (hK : IsCompact K) :
    {e : H | ∃ x ∈ K, e.val.val x ∈ K}.Finite := by
  obtain ⟨R, hR⟩ : ∃ R : ℝ, ∀ x ∈ K,
      RiemannDynamics.hyperbolicDistDisk (discZero : ℂ) (x : ℂ) ≤ R := by
    by_cases hne : K.Nonempty
    · obtain ⟨x, hx, hm⟩ := hK.exists_isMaxOn hne
        (disc_distance_continuous discZero).continuousOn
      exact ⟨_, hm⟩
    · exact ⟨0, fun x hx => (hne ⟨x, hx⟩).elim⟩
  apply (finite_subgroup_elements_in_compact H (isCompact_discAut_zero_displacement (R + R))).subset
  rintro e ⟨x, hx, hex⟩
  change RiemannDynamics.hyperbolicDistDisk (discZero : ℂ) (e.val.val discZero : ℂ) ≤ R + R
  have ht := RiemannDynamics.hyperbolicDistDisk_triangle discZero.property
    (e.val.val x).property (e.val.val discZero).property
  have hi := holomorphic_disc_homeomorph_distance e.val.val e.val.property.1
    e.val.property.2 x discZero
  rw [hi, RiemannDynamics.hyperbolicDistDisk_comm (x : ℂ) (discZero : ℂ)] at ht
  exact ht.trans (add_le_add (hR _ hex) (hR _ hx))

/-- An increasing exhaustion of a discrete disc group eventually contains
all elements whose translates meet a specified compact set. -/
theorem eventually_contains_compact_intersections
    (H : ClosedSubgroup DiscAut) [DiscreteTopology H]
    (A : ℕ → Subgroup DiscAut) (hmono : Monotone A)
    (hexhaust : ∀ e : H, ∃ n, e.val ∈ A n)
    (K : Set unitDisc) (hK : IsCompact K) :
    ∀ᶠ n in atTop, ∀ e : H, (∃ x ∈ K, e.val.val x ∈ K) → e.val ∈ A n := by
  apply (eventually_all_finite (finite_discGroup_compact_intersections H K hK)).mpr
  intro e he
  obtain ⟨N, hN⟩ := hexhaust e
  exact (eventually_ge_atTop N).mono (fun n hn => hmono hn hN)

end MCWDClassification
