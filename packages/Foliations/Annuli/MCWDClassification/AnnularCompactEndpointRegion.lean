module
public import MCWDClassification.AnnularEndpointConvergence

@[expose] public section
open Set Filter Metric AreaDeficit.Surfaces
open scoped Topology
noncomputable section
namespace MCWDClassification

/-- A closed Euclidean disc strictly inside the unit disc is compact in
the disc subtype, as required for the inverse arc construction. -/
theorem isCompact_disc_norm_sublevel (R : ℝ) (hR : R < 1) :
    IsCompact {z : unitDisc | ‖(z : ℂ)‖ ≤ R} := by
  let : CompactSpace (closedBall (0 : ℂ) R) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : ℂ) R)
  let j : closedBall (0 : ℂ) R → unitDisc := fun a =>
    ⟨a, mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp a.property).trans_lt hR)⟩
  have hj : Continuous j := continuous_subtype_val.subtype_mk _
  have he : range j = {z : unitDisc | ‖(z : ℂ)‖ ≤ R} := by
    ext z
    constructor
    · rintro ⟨a, rfl⟩
      exact mem_closedBall_zero_iff.mp a.property
    · intro hz
      exact ⟨⟨z, mem_closedBall_zero_iff.mpr hz⟩, Subtype.ext rfl⟩
  rw [← he]
  exact isCompact_range hj

/-- The original and deck-moved endpoints both lie in the fixed larger
disc, uniformly on a compact initial set. -/
theorem eventually_deck_endpoints_in_norm_sublevel
    (e : ℕ → DiscAut) (he : Tendsto e atTop (𝓝 1))
    (K : Set unitDisc) (hK : IsCompact K)
    {r R : ℝ} (hrR : r < R) (hKr : ∀ z ∈ K, ‖(z : ℂ)‖ ≤ r) :
    ∀ᶠ n in atTop, ∀ z ∈ K,
      ‖(z : ℂ)‖ ≤ R ∧ ‖((e n).val z : ℂ)‖ ≤ R := by
  have hid : TendstoLocallyUniformly (fun _ : ℕ => (id : unitDisc → unitDisc)) id atTop := by
    intro u hu z
    exact ⟨univ, univ_mem, Eventually.of_forall (fun _ _ _ => refl_mem_uniformity hu)⟩
  have ht := coordinate_nearIdentity_deck_tendstoUniformlyOn
    (fun _ => id) hid e he (fun z : unitDisc => (z : ℂ)) continuous_subtype_val K hK
  have hε : 0 < R - r := sub_pos.mpr hrR
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp ht (R - r) hε] with n hn
  intro z hz
  refine ⟨(hKr z hz).trans hrR.le, ?_⟩
  have hd := hn z hz
  have htri := dist_triangle ((e n).val z : ℂ) (z : ℂ) 0
  simp only [dist_zero_right] at htri
  change dist (z : ℂ) ((e n).val z : ℂ) < R - r at hd
  rw [dist_comm] at htri
  linarith [hKr z hz]

end MCWDClassification

