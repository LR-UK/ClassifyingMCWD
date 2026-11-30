module
public import MCWDClassification.CoverCompactConnectedExhaustion

@[expose] public section
open Set Metric AreaDeficit.Surfaces
open scoped Topology Manifold
namespace MCWDClassification

/-- A compact surface set lies in the interior of a compact connected
projection of a smaller closed covering disc. -/
theorem exists_compact_connected_cover_neighborhood
    {M : Type*} [TopologicalSpace M] [T1Space M] [ChartedSpace ℂ M]
    [IsManifold 𝓘(ℂ) 1 M] (p : DiscCover M)
    (K : Set M) (hK : IsCompact K) :
    ∃ L : Set M, IsCompact L ∧ IsConnected L ∧ K ⊆ interior L := by
  obtain ⟨S, hS, hKS⟩ := exists_compact_cover_lifts p K hK
  obtain ⟨s, hs, hSs⟩ := compact_disc_norm_bound S hS
  let r : ℝ := (max 0 s + 1) / 2
  have hm : max 0 s < 1 := max_lt zero_lt_one hs
  have hr0 : 0 ≤ r := by dsimp [r]; linarith [le_max_left (0 : ℝ) s]
  have hr1 : r < 1 := by dsimp [r]; linarith
  have hsr : s < r := by dsimp [r]; linarith [le_max_right (0 : ℝ) s]
  let B : Set unitDisc := {a | ‖(a : ℂ)‖ < r}
  let C : Set unitDisc := {a | ‖(a : ℂ)‖ ≤ r}
  have hB : IsOpen B := isOpen_lt continuous_subtype_val.norm continuous_const
  have hBC : B ⊆ C := by
    intro a ha
    change ‖(a : ℂ)‖ ≤ r
    change ‖(a : ℂ)‖ < r at ha
    exact ha.le
  refine ⟨p.projection '' C,
    (isCompact_disc_norm_sublevel r hr1).image p.continuous,
    (isConnected_disc_norm_sublevel r hr0 hr1).image _ p.continuous.continuousOn, ?_⟩
  have hinside : p.projection '' B ⊆ interior (p.projection '' C) :=
    interior_maximal (image_mono hBC) (p.isOpenMap B hB)
  intro x hx
  obtain ⟨a, ha, rfl⟩ := hKS hx
  exact hinside ⟨a, (hSs a ha).trans_lt hsr, rfl⟩

end MCWDClassification
