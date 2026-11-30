module
public import MCWDClassification.Prop52MarkedLeafLoopHomotopy
public import MCWDClassification.ThinSystemEnclosingAnnulusCoordinates
public import MCWDClassification.AnnularNontriviality

@[expose] public section
open Set Function Filter Metric AreaDeficit.Surfaces
open scoped Topology Manifold
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace MCWDClassification.PreferredDiscLift.AnnularCoordinateData

variable {F : HyperbolicSystem} {z : F.U 0} {P : PreferredDiscLift F z}
    {G : ℕ → unitDisc → unitDisc} {H : ClosedSubgroup DiscAut}
    {c : C(unitDisc, ℂ)}

/-- The actual retained pullback coordinates converge locally uniformly to
SAME c. This reuses the existing compact endpoint comparison. -/
theorem prop52_retained_pullbacks_tendstoLocallyUniformly (A : AnnularCoordinateData P G H c) :
    TendstoLocallyUniformly (fun n a => c (G (n + A.cutoff) a)) c atTop := by
  have hG : TendstoLocallyUniformly (fun n => G (n + A.cutoff)) id atTop := by
    intro v hv a
    obtain ⟨s, hsa, hs⟩ := A.limit_identity v hv a
    exact ⟨s, hsa, (tendsto_add_atTop_nat A.cutoff).eventually hs⟩
  let : LocallyCompactSpace unitDisc := (isOpen_ball : IsOpen (ball (0 : ℂ) 1)).locallyCompactSpace
  apply tendstoLocallyUniformly_iff_forall_isCompact.mpr
  intro K hK
  exact (annular_endpoint_coordinates_tendstoUniformlyOn (fun n => G (n + A.cutoff))
    hG (fun _ => 1) tendsto_const_nhds c c.continuous K hK).1

/-- Any fixed open retained-coordinate neighbourhood of c(0) contains the
actual pullbacks of one common small disc at all sufficiently late times. -/
theorem prop52_small_disc_maps_into_open (A : AnnularCoordinateData P G H c)
    (S : Set ℂ) (hS : IsOpen S) (h0S : c discZero ∈ S) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n in atTop, ∀ a : unitDisc,
      ‖(a : ℂ)‖ < ε → c (G (n + A.cutoff) a) ∈ S := by
  obtain ⟨δ, hδ, hδS⟩ := Metric.isOpen_iff.mp hS (c discZero) h0S
  obtain ⟨U, hU, hQ⟩ := A.prop52_retained_pullbacks_tendstoLocallyUniformly
    {p : ℂ × ℂ | dist p.1 p.2 < δ / 2} (Metric.dist_mem_uniformity (half_pos hδ)) discZero
  have hnear : {a : unitDisc | dist (c a) (c discZero) < δ / 2} ∈ 𝓝 discZero :=
    (isOpen_lt (c.continuous.dist continuous_const) continuous_const).mem_nhds
      (by change dist (c discZero) (c discZero) < δ / 2; simpa only [dist_self] using half_pos hδ)
  obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhds_iff.mp (inter_mem hU hnear)
  refine ⟨ε, hε, ?_⟩
  filter_upwards [hQ] with n hn
  intro a ha
  have haB : a ∈ ball discZero ε := by
    change dist (a : ℂ) 0 < ε
    simpa only [dist_zero_right] using ha
  have haU := hεU haB
  have hclose := hn a haU.1
  change dist (c a) (c (G (n + A.cutoff) a)) < δ / 2 at hclose
  apply hδS
  apply mem_ball.mpr
  calc
    dist (c (G (n + A.cutoff) a)) (c discZero) ≤
        dist (c (G (n + A.cutoff) a)) (c a) + dist (c a) (c discZero) := dist_triangle _ _ _
    _ < δ := by
      rw [dist_comm _ (c a)]
      have hnearpoint : dist (c a) (c discZero) < δ / 2 := haU.2
      linarith

/-- The bounded seed sets retained by the ACTUAL Section4.7 annulus theorem
contain a common small disc whenever their full coordinate image is a fixed
open set containing c(0). Membership is derived by compact near-identity
injectivity, rather than supplied as a seed assumption. -/
theorem prop52_small_disc_in_bounded_full_coordinate_seeds (A : AnnularCoordinateData P G H c)
    (V : ℕ → Set unitDisc) (R : ℝ) (hR : 0 < R) (hR1 : R < 1)
    (hVR : ∀ n a, a ∈ V n → ‖(a : ℂ)‖ < R)
    (S : Set ℂ) (hS : IsOpen S) (h0S : c discZero ∈ S)
    (himage : ∀ᶠ n in atTop, (fun a => c (G (n + A.cutoff) a)) '' V n = S) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n in atTop, ∀ a : unitDisc,
      ‖(a : ℂ)‖ < ε → a ∈ V n := by
  obtain ⟨ε, hε, hsmall⟩ := A.prop52_small_disc_maps_into_open S hS h0S
  have hci : Injective c := by
    intro a b hab
    apply Subtype.ext
    have h := congrArg A.inverse hab
    rw [← A.coordinate_eq a, ← A.coordinate_eq b,
      A.left_inverse a a.property, A.left_inverse b b.property] at h
    exact h
  have hG : TendstoLocallyUniformly (fun n => G (n + A.cutoff)) id atTop := by
    intro v hv a
    obtain ⟨s, hsa, hs⟩ := A.limit_identity v hv a
    exact ⟨s, hsa, (tendsto_add_atTop_nat A.cutoff).eventually hs⟩
  let K : Set unitDisc := {a | ‖(a : ℂ)‖ ≤ R}
  have hK : IsCompact K := isCompact_disc_norm_sublevel R hR1
  have hinj := eventually_disc_map_injOn_compact (fun n => G (n + A.cutoff))
    (fun n => A.holomorphic (n + A.cutoff)) hG K hK
  refine ⟨min ε (R / 2), lt_min hε (half_pos hR), ?_⟩
  filter_upwards [hsmall, himage, hinj] with n hn hi hni
  intro a ha
  have haε : ‖(a : ℂ)‖ < ε := ha.trans_le (min_le_left _ _)
  have haR : a ∈ K := (ha.trans_le (min_le_right _ _)).le.trans (by linarith)
  obtain ⟨b, hb, hba⟩ := hi.symm.subset (hn a haε)
  have hbeq : b = a := hni (hVR n b hb).le haR (hci hba)
  exact hbeq ▸ hb

end MCWDClassification.PreferredDiscLift.AnnularCoordinateData

