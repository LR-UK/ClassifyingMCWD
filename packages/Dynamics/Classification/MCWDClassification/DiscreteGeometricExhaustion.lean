module
public import MCWDClassification.EventualGeometricLimits
public import MCWDClassification.CompactCoverDistanceStabilisation
public import Mathlib.Topology.Algebra.Group.ClosedSubgroup

@[expose] public section
open Set Filter
open scoped Topology
namespace MCWDClassification

/-- In a discrete containing group, geometrically approximating elements
are eventually equal to their limit. Thus every limit element belongs to
all sufficiently late approximating subgroups. -/
theorem eventually_mem_of_discrete_geometric_limit
    {G : Type*} [Group G] [TopologicalSpace G]
    (H : ClosedSubgroup G) [DiscreteTopology H]
    (A : ℕ → Subgroup G) (hAH : ∀ n, A n ≤ H.toSubgroup)
    (hlim : EventuallyGeometricallyConverges (fun n => (A n : Set G)) (H : Set G))
    (e : H) : ∀ᶠ n in atTop, e.val ∈ A n := by
  obtain ⟨x, hx, ht⟩ :=
    ((eventuallyGeometricallyConverges_subgroups_iff A (H : Set G)).mp hlim).2 e.val e.property
  obtain ⟨U, hU, heq⟩ := isOpen_induced_iff.mp (isOpen_discrete ({e} : Set H))
  have heU : e.val ∈ U := by
    have h : e ∈ (Subtype.val ⁻¹' U : Set H) := by rw [heq]; exact mem_singleton e
    exact h
  filter_upwards [ht.eventually (hU.mem_nhds heU)] with n hn
  have hmem : (⟨x n, hAH n (hx n)⟩ : H) ∈ (Subtype.val ⁻¹' U : Set H) := hn
  rw [heq] at hmem
  have hxe : x n = e.val := congrArg Subtype.val (mem_singleton_iff.mp hmem)
  rw [← hxe]
  exact hx n

/-- The exhaustion property required by compact-intersection stabilisation
is a consequence of discrete geometric convergence and subgroup inclusion. -/
theorem discrete_geometric_limit_exhaustion
    {G : Type*} [Group G] [TopologicalSpace G]
    (H : ClosedSubgroup G) [DiscreteTopology H]
    (A : ℕ → Subgroup G) (hAH : ∀ n, A n ≤ H.toSubgroup)
    (hlim : EventuallyGeometricallyConverges (fun n => (A n : Set G)) (H : Set G)) :
    ∀ e : H, ∃ n, e.val ∈ A n := by
  intro e
  exact (eventually_mem_of_discrete_geometric_limit H A hAH hlim e).exists

open AreaDeficit.Surfaces
open scoped Manifold

/-- The compact-uniform surface conclusion with exhaustion derived from
geometric convergence, as in the author's discrete-limit case. -/
theorem cover_distances_stabilise_of_discrete_geometric_limit
    {M : ℕ → Type*} [∀ n, TopologicalSpace (M n)] [∀ n, T1Space (M n)]
    [∀ n, ChartedSpace ℂ (M n)] [∀ n, IsManifold 𝓘(ℂ) 1 (M n)]
    (p : ∀ n, DiscCover (M n)) (T : ∀ n, M 0 → M n)
    (hT : ∀ n a, (p n).projection a = T n ((p 0).projection a))
    (H : ClosedSubgroup DiscAut) [DiscreteTopology H]
    (hmono : Monotone (fun n => discDeckGroup (p n)))
    (hsub : ∀ n, discDeckGroup (p n) ≤ H.toSubgroup)
    (hlim : EventuallyGeometricallyConverges
      (fun n => (discDeckGroup (p n) : Set DiscAut)) (H : Set DiscAut))
    (K : Set (M 0)) (hK : IsCompact K) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ x ∈ K, ∀ y ∈ K,
      coverDistance (p n) (T n x) (T n y) = coverDistance (p N) (T N x) (T N y) :=
  cover_distances_stabilise_on_compact p T hT H hmono hsub
    (discrete_geometric_limit_exhaustion H _ hsub hlim) K hK

end MCWDClassification
