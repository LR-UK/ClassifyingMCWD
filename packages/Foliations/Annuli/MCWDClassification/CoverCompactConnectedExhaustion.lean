module
public import MCWDClassification.CompactCoverDistanceStabilisation
public import MCWDClassification.GrandOrbitCompactCancellation
public import MCWDClassification.AnnularCompactEndpointRegion
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section
open Set Filter Metric AreaDeficit.Surfaces
open scoped Topology Manifold
noncomputable section
namespace MCWDClassification

/-- Closed discs strictly inside the covering disc are connected. -/
theorem isConnected_disc_norm_sublevel (r : ℝ) (hr : 0 ≤ r) (hr1 : r < 1) :
    IsConnected {z : unitDisc | ‖(z : ℂ)‖ ≤ r} := by
  let j : closedBall (0 : ℂ) r → unitDisc := fun a =>
    ⟨a, mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp a.property).trans_lt hr1)⟩
  have hj : Continuous j := continuous_subtype_val.subtype_mk _
  have hc : IsConnected (closedBall (0 : ℂ) r) :=
    (convex_closedBall (0 : ℂ) r).isConnected ⟨0, mem_closedBall_self hr⟩
  let : ConnectedSpace (closedBall (0 : ℂ) r) := Subtype.connectedSpace hc
  have he : range j = {z : unitDisc | ‖(z : ℂ)‖ ≤ r} := by
    ext z
    constructor
    · rintro ⟨a, rfl⟩
      exact mem_closedBall_zero_iff.mp a.property
    · intro hz
      exact ⟨⟨z, mem_closedBall_zero_iff.mpr hz⟩, Subtype.ext rfl⟩
  rw [← he]
  exact isConnected_range hj

/-- Compact connected exhaustion required at revised lines 945-947.
Projection of nested covering discs supplies compact containment, not merely
pointwise union coverage. The extra finite seed permits choosing the first
stage to meet different contracting leaves. -/
theorem exists_compact_connected_cover_exhaustion
    {M : Type*} [TopologicalSpace M] [T1Space M] [ChartedSpace ℂ M]
    [IsManifold 𝓘(ℂ) 1 M] (p : DiscCover M)
    (S : Set M) (hS : IsCompact S) :
    ∃ K : ℕ → Set M, Monotone K ∧
      (∀ n, IsCompact (K n) ∧ IsConnected (K n)) ∧ S ⊆ K 0 ∧
      ∀ Q : Set M, IsCompact Q → ∃ n, Q ⊆ K n := by
  let r (n : ℕ) : ℝ := 1 - 1 / ((n : ℝ) + 1)
  have hr0 (n : ℕ) : 0 ≤ r n := by
    dsimp [r]
    have h : 1 / ((n : ℝ) + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by have := Nat.cast_nonneg (α := ℝ) n; linarith)
    linarith
  have hr1 (n : ℕ) : r n < 1 := by
    dsimp [r]
    have h : 0 < 1 / ((n : ℝ) + 1) := by positivity
    linarith
  have hrm : Monotone r := by
    intro n m hnm
    dsimp [r]
    have hcast : (n : ℝ) ≤ m := by exact_mod_cast hnm
    have h := one_div_le_one_div_of_le (by positivity : 0 < (n : ℝ) + 1)
      (show (n : ℝ) + 1 ≤ (m : ℝ) + 1 by linarith)
    linarith
  have hrt : Tendsto r atTop (𝓝 1) := by
    simpa only [sub_zero] using
      (tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
  let B (n : ℕ) := p.projection '' {a : unitDisc | ‖(a : ℂ)‖ ≤ r n}
  have hBm : Monotone B := fun n m hnm =>
    image_mono (fun a ha => le_trans ha (hrm hnm))
  have hB (n : ℕ) : IsCompact (B n) ∧ IsConnected (B n) :=
    ⟨(isCompact_disc_norm_sublevel (r n) (hr1 n)).image p.continuous,
      (isConnected_disc_norm_sublevel (r n) (hr0 n) (hr1 n)).image _ p.continuous.continuousOn⟩
  have hex (Q : Set M) (hQ : IsCompact Q) : ∃ n, Q ⊆ B n := by
    obtain ⟨L, hL, hQL⟩ := exists_compact_cover_lifts p Q hQ
    obtain ⟨s, hs, hLs⟩ := compact_disc_norm_bound L hL
    obtain ⟨n, hn⟩ := (hrt.eventually (eventually_gt_nhds hs)).exists
    refine ⟨n, ?_⟩
    intro x hx
    obtain ⟨a, ha, rfl⟩ := hQL hx
    exact ⟨a, (hLs a ha).trans hn.le, rfl⟩
  obtain ⟨N, hN⟩ := hex S hS
  refine ⟨fun n => B (N + n), fun n m hnm => hBm (Nat.add_le_add_left hnm N),
    fun n => hB (N + n), by simpa using hN, ?_⟩
  intro Q hQ
  obtain ⟨n, hn⟩ := hex Q hQ
  exact ⟨n, hn.trans (hBm (Nat.le_add_left n N))⟩

end MCWDClassification
