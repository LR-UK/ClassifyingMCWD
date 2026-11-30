module
public import MCWDClassification.AnnularEssentialLoops
public import MCWDClassification.CompactOrbitDiscBounds

@[expose] public section
open Set Function Filter Metric AreaDeficit.Surfaces
open scoped Topology Manifold unitInterval
noncomputable section
namespace MCWDClassification.PreferredDiscLift.AnnularCoordinateData

/-- Uniform version of the covering-loop argument: all preferred leaves
through a fixed compact disc set contain an ambient essential loop at late
times. It is the nontriviality clause added by the author to Theorem 4.7. -/
theorem eventually_compact_leaves_containsEssentialLoop
    {F : HyperbolicSystem} {z : F.U 0} {P : PreferredDiscLift F z}
    {G : ℕ → unitDisc → unitDisc} {H : ClosedSubgroup DiscAut}
    {c : C(unitDisc, ℂ)} (A : AnnularCoordinateData P G H c)
    (D : ∀ n, SingularAnalyticFoliation (F.U n))
    (hD : ∀ n a, (D n).leaf ((P.cover n).projection a) =
      (P.cover n).projection '' levelComponent (fun b => (c (G n b)).im) a)
    (K : Set unitDisc) (hK : IsCompact K) :
    ∀ᶠ n in atTop, ∀ a ∈ K,
      ContainsEssentialLoop ((D n).leaf ((P.cover n).projection a)) := by
  have hlim : TendstoLocallyUniformly (fun n => G (n + A.cutoff)) id atTop := by
    intro v hv a
    obtain ⟨s, hsa, hs⟩ := A.limit_identity v hv a
    exact ⟨s, hsa, (tendsto_add_atTop_nat A.cutoff).eventually hs⟩
  have hconvex : Convex ℝ A.domain := by
    rcases A.domain_model with heq | ⟨h, heq⟩
    · rw [heq]; exact convex_halfSpace_im_gt 0
    · rw [heq]; exact (convex_halfSpace_im_gt 0).inter (convex_halfSpace_im_lt h)
  have hfree : ∀ᶠ n in atTop, ∀ a : unitDisc, (A.deck n).val.val a ≠ a :=
    Eventually.of_forall (fun n a => discDeckGroup_fixed_point_free
      (P.cover (n + A.cutoff)) (A.deck n) (A.deck_nonidentity n) a)
  have hlevel : ∀ᶠ n in atTop, ∀ a : unitDisc,
      (A.forward (G (n + A.cutoff) a : ℂ)).im =
      (A.forward (G (n + A.cutoff) ((A.deck n).val.val a) : ℂ)).im :=
    Eventually.of_forall (fun n a => imaginary_level_eq_of_translation_equivariance
      H A.forward A.translations (G (n + A.cutoff)) (A.deck n).val
      (A.hom (n + A.cutoff) (A.deck n))
      (A.equivariant (n + A.cutoff) (A.deck n)) a)
  obtain ⟨s, hs, hKs⟩ := compact_disc_norm_bound K hK
  let r : ℝ := (max 0 s + 1) / 2
  let R : ℝ := (r + 1) / 2
  have hm : max 0 s < 1 := max_lt zero_lt_one hs
  have hr0 : 0 ≤ r := by dsimp [r]; linarith [le_max_left (0 : ℝ) s]
  have hsr : s < r := by dsimp [r]; linarith [le_max_right (0 : ℝ) s]
  have hr1 : r < 1 := by dsimp [r]; linarith
  have hrR : r < R := by dsimp [R]; linarith
  have hR1 : R < 1 := by dsimp [R]; linarith
  have harcs := eventually_annular_coordinate_arcs_with_coordinate
    (fun n => G (n + A.cutoff)) (fun n => A.holomorphic (n + A.cutoff)) hlim
    (fun n => (A.deck n).val) A.deck_limit hfree A.domain hconvex
    A.forward A.inverse A.forward_continuous A.inverse_continuous
    A.forward_maps A.inverse_maps A.left_inverse A.right_inverse
    Complex.imCLM.toLinearMap hlevel K hK hr0 hrR hR1
    (fun a ha => mem_ball_zero_iff.mpr ((hKs a ha).trans_lt hsr))
  rw [← map_add_atTop_eq_nat A.cutoff, eventually_map]
  filter_upwards [harcs] with n hn
  intro a ha
  obtain ⟨β, hi, h0, h1, hb, hheight, hreturn, hcoord⟩ := hn a ha
  have hleaf : range β ⊆ levelComponent (fun a => (c (G (n + A.cutoff) a)).im) a := by
    apply (isPreconnected_range β.continuous).subset_connectedComponentIn
      (show a ∈ range β from ⟨0, h0⟩)
    rintro a ⟨t, rfl⟩
    change (c (G (n + A.cutoff) (β t))).im = (c (G (n + A.cutoff) a)).im
    have ht := hheight t
    change (A.forward (G (n + A.cutoff) (β t) : ℂ)).im =
      (A.forward (G (n + A.cutoff) a : ℂ)).im at ht
    simpa only [A.coordinate_eq] using ht
  apply containsEssentialLoop_of_projected_arc (P.cover (n + A.cutoff)) _ β h0 h1
    ((A.deck n).property a)
    (discDeckGroup_fixed_point_free (P.cover (n + A.cutoff)) (A.deck n)
      (A.deck_nonidentity n) a)
  rw [hD]
  exact image_mono hleaf


/-- Compact initial surface sets have uniformly bounded orbit lifts, so
the preceding compact-disc argument covers EVERY leaf meeting their orbit
images, rather than only the leaf of the marked base point. -/
theorem eventually_orbit_leaves_containsEssentialLoop
    {F : HyperbolicSystem} {z : F.U 0} {P : PreferredDiscLift F z}
    {G : ℕ → unitDisc → unitDisc} {H : ClosedSubgroup DiscAut}
    {c : C(unitDisc, ℂ)} (A : AnnularCoordinateData P G H c)
    (D : ∀ n, SingularAnalyticFoliation (F.U n))
    (hD : ∀ n a, (D n).leaf ((P.cover n).projection a) =
      (P.cover n).projection '' levelComponent (fun b => (c (G n b)).im) a)
    (K : Set (F.U 0)) (hK : IsCompact K) :
    ∀ᶠ n in atTop, ∀ x ∈ K, ContainsEssentialLoop ((D n).leaf (F.orbit x n)) := by
  obtain ⟨B, _, hcover⟩ := P.exists_uniform_disc_cover_of_compact_orbits K hK
  let L : Set unitDisc := {a | RiemannDynamics.hyperbolicDistDisk 0 (a : ℂ) ≤ B}
  have hL : IsCompact L := disc_sublevel_isCompact discZero B
  filter_upwards [A.eventually_compact_leaves_containsEssentialLoop D hD L hL] with n hn
  intro x hx
  obtain ⟨a, ha, hax⟩ := hcover n ⟨x, hx, rfl⟩
  have haL : a ∈ L := by
    change RiemannDynamics.hyperbolicDistDisk 0 (a : ℂ) ≤ B
    change RiemannDynamics.hyperbolicDistDisk 0 (a : ℂ) < B at ha
    exact ha.le
  change (P.cover n).projection a = F.orbit x n at hax
  rw [← hax]
  exact hn a haL

end MCWDClassification.PreferredDiscLift.AnnularCoordinateData
