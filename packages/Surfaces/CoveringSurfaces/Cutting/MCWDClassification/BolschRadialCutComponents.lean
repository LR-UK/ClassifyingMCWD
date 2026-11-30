module
public import MCWDClassification.CompactConnectedPlaneSeeds
public import Mathlib.Topology.Connected.LocallyConnected

@[expose] public section
noncomputable section
open Set Metric Filter
open scoped Topology

namespace MCWDClassification

/-- The actual connected radial cut of an open plane domain is an open
domain once the radius contains the marked point. -/
theorem bolsch_radial_cut_open_connected {G : Set ℂ} (hG : IsOpen G)
    {b c : ℂ} (hb : b ∈ G) {r : ℝ} (hr : dist b c < r) :
    IsOpen (connectedComponentIn (G ∩ ball c r) b) ∧
      IsConnected (connectedComponentIn (G ∩ ball c r) b) := by
  exact ⟨(hG.inter isOpen_ball).connectedComponentIn,
    isConnected_connectedComponentIn_iff.mpr ⟨hb, hr⟩⟩

/-- The actual marked components are nested, not merely the ambient discs. -/
theorem bolsch_radial_cut_mono (G : Set ℂ) (b c : ℂ) :
    Monotone (fun r : ℝ => connectedComponentIn (G ∩ ball c r) b) := by
  intro r s hrs
  exact connectedComponentIn_mono b (inter_subset_inter_right G (ball_subset_ball hrs))

/-- Every compact subset of a connected plane domain is eventually inside
the SAME marked cut component. Reuses the already checked connected compact
seed construction; no component-exhaustion property is assumed. -/
theorem bolsch_radial_cut_eventually_contains_compact {G K : Set ℂ}
    (hG : IsOpen G) (hGc : IsConnected G) (hK : IsCompact K) (hKG : K ⊆ G)
    {b : ℂ} (hb : b ∈ G) (c : ℂ) :
    ∀ᶠ r : ℝ in atTop, K ⊆ connectedComponentIn (G ∩ ball c r) b := by
  obtain ⟨L, hLk, hLc, hKL, hLG⟩ := exists_compact_connected_plane_seed
    (hK.union isCompact_singleton) hG hGc (union_subset hKG (singleton_subset_iff.mpr hb))
  obtain ⟨R, hR⟩ := hLk.isBounded.subset_ball c
  filter_upwards [eventually_ge_atTop R] with r hr
  apply (fun h => (subset_union_left.trans hKL).trans h)
  apply hLc.isPreconnected.subset_connectedComponentIn
    (hKL (Or.inr (mem_singleton b)))
  exact subset_inter hLG (hR.trans (ball_subset_ball hr))

/-- The relative boundary created by the actual connected radial cut lies
on its cutting circle. Boundary pieces already on the original domain are
excluded explicitly. This is the geometric support of Bolsch's moving-cut
length density, without a premature analytic-boundary regularity claim. -/
theorem bolsch_radial_cut_relative_frontier_subset_sphere {G : Set ℂ}
    (hG : IsOpen G) (b c : ℂ) (r : ℝ) :
    frontier (connectedComponentIn (G ∩ ball c r) b) ∩ G ⊆ sphere c r := by
  let F := G ∩ ball c r
  let C := connectedComponentIn F b
  have hF : IsOpen F := hG.inter isOpen_ball
  have hC : IsOpen C := hF.connectedComponentIn
  intro x hx
  have hxcl : x ∈ closure C := hx.1.1
  have hclosed : closure C ⊆ closedBall c r := by
    apply closure_minimal _ isClosed_closedBall
    exact (connectedComponentIn_subset F b).trans
      (inter_subset_right.trans ball_subset_closedBall)
  have hle : dist x c ≤ r := hclosed hxcl
  have hge : r ≤ dist x c := by
    by_contra hn
    have hxF : x ∈ F := ⟨hx.2, lt_of_not_ge hn⟩
    have hxD : x ∈ connectedComponentIn F x := mem_connectedComponentIn hxF
    obtain ⟨y, hyD, hyC⟩ := mem_closure_iff_nhds.mp hxcl
      (connectedComponentIn F x) (hF.connectedComponentIn.mem_nhds hxD)
    have heq : connectedComponentIn F x = C :=
      (connectedComponentIn_eq hyD).trans (connectedComponentIn_eq hyC).symm
    have hxC : x ∈ C := heq ▸ hxD
    exact hx.1.2 (hC.interior_eq.symm ▸ hxC)
  exact le_antisymm hle hge

end MCWDClassification
