module
public import MCWDClassification.BolschRadialCutComponents
public import Mathlib.Topology.MetricSpace.ProperSpace.Lemmas

@[expose] public section
noncomputable section
open Set Metric

namespace MCWDClassification

/-- A point of the marked radial cut is already in a strictly smaller cut.
Compact connected seeds inside the actual open component give the needed
uniform radius margin. -/
theorem bolsch_radial_cut_mem_at_smaller_radius {G : Set ℂ} (hG : IsOpen G)
    (b c : ℂ) {r : ℝ} {z : ℂ}
    (hz : z ∈ connectedComponentIn (G ∩ ball c r) b) :
    ∃ s < r, z ∈ connectedComponentIn (G ∩ ball c s) b := by
  let C := connectedComponentIn (G ∩ ball c r) b
  have hb : b ∈ G ∩ ball c r := connectedComponentIn_nonempty_iff.mp ⟨z, hz⟩
  have hbC : b ∈ C := mem_connectedComponentIn hb
  have hCo : IsOpen C := (hG.inter isOpen_ball).connectedComponentIn
  have hCc : IsConnected C := isConnected_connectedComponentIn_iff.mpr hb
  have hK : IsCompact ({b, z} : Set ℂ) := isCompact_singleton.insert b
  obtain ⟨L, hLk, hLc, hKL, hLC⟩ := exists_compact_connected_plane_seed
    hK hCo hCc (by simpa only [pair_subset_iff] using And.intro hbC hz)
  have hLG : L ⊆ G := hLC.trans ((connectedComponentIn_subset _ _).trans inter_subset_left)
  have hLball : L ⊆ ball c r :=
    hLC.trans ((connectedComponentIn_subset _ _).trans inter_subset_right)
  obtain ⟨s, hsr, hLs⟩ := exists_lt_subset_ball hLk.isClosed hLball
  have hbL : b ∈ L := hKL (by simp)
  have hzL : z ∈ L := hKL (by simp)
  exact ⟨s, hsr, hLc.isPreconnected.subset_connectedComponentIn hbL
    (subset_inter hLG hLs) hzL⟩

/-- Joint openness of the actual marked radial cuts in radius and plane
position. This supplies measurability for the moving boundary; it is proved,
not postulated as regularity of an exhaustion. -/
theorem bolsch_radial_cut_graph_isOpen {G : Set ℂ} (hG : IsOpen G) (b c : ℂ) :
    IsOpen {p : ℝ × ℂ | p.2 ∈ connectedComponentIn (G ∩ ball c p.1) b} := by
  have heq : {p : ℝ × ℂ | p.2 ∈ connectedComponentIn (G ∩ ball c p.1) b} =
      ⋃ s : ℝ, Ioi s ×ˢ connectedComponentIn (G ∩ ball c s) b := by
    ext p
    simp only [mem_ofPred_eq, mem_iUnion, mem_prod, mem_Ioi]
    constructor
    · intro hp
      exact bolsch_radial_cut_mem_at_smaller_radius hG b c hp
    · rintro ⟨s, hsp, hps⟩
      exact bolsch_radial_cut_mono G b c hsp.le hps
  rw [heq]
  exact isOpen_iUnion (fun s => isOpen_Ioi.prod (hG.inter isOpen_ball).connectedComponentIn)

end MCWDClassification
