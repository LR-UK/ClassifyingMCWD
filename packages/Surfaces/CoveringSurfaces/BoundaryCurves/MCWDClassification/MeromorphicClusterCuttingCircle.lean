module
public import MCWDClassification.MeromorphicFiniteTargetCornerRadii
public import Mathlib.Topology.Algebra.Module.Cardinality

@[expose] public section
noncomputable section
open Set Filter Function Metric
open scoped Topology
namespace WanderingDynamics.PlaneMeromorphicMap

/-- The classical cutting circle can be selected arbitrarily far out in
an ACTUAL Fatou source. A sufficiently small target ball is disjoint from
its entire actual circle image. The exceptional radii are derived from
compact regular preimage truncations, not supplied as data. -/
theorem forwardComponent_exists_target_avoiding_cutting_circle
    (f : PlaneMeromorphicMap) (hn : ¬ ∃ c, ∀ w, f.representative w = c)
    {z : ℂ} (hz : z ∈ f.fatouSet) (n : ℕ) {b : ℂ}
    (hb : b ∈ (f.forwardComponent z (n+1) : Set ℂ)) (M : ℝ) :
    ∃ R : ℝ, M < R ∧ 0 < R ∧ ∃ ε : ℝ, 0 < ε ∧
      ball b ε ⊆ (f.forwardComponent z (n+1) : Set ℂ) ∧
      ∀ x ∈ (f.forwardComponent z n : Set ℂ), ‖x‖ = R →
        f.representative x ∉ ball b ε := by
  obtain ⟨d,hd,hdV⟩ := Metric.isOpen_iff.mp (f.forwardComponent z (n+1)).isOpen b hb
  let q : ℝ := d / 2
  have hq : 0 < q := by dsimp [q]; positivity
  have hclq : closure (ball b q) = closedBall b q := closure_ball b hq.ne'
  have hqV : closure (ball b q) ⊆ (f.forwardComponent z (n+1) : Set ℂ) := by
    rw [hclq]
    apply Subset.trans (closedBall_subset_ball (by dsimp [q]; linarith)) hdV
  let W := (f.forwardComponent z n : Set ℂ) ∩ f.representative ⁻¹' ball b q
  let bad := (fun w : ℂ => dist w 0) '' (closure W ∩ f.representative ⁻¹' ({b} : Set ℂ))
  have hbad : bad.Countable :=
    f.forwardComponent_target_corner_radii_countable hn hz n (ball b q)
      (by rw [hclq]; exact isCompact_closedBall b q) hqV (finite_singleton b)
  obtain ⟨R,hR,hRbad⟩ := (hbad.dense_compl ℝ).inter_open_nonempty
    (Ioo (max M 0) (max M 0 + 1)) isOpen_Ioo (nonempty_Ioo.mpr (by linarith))
  have hRpos : 0 < R := lt_of_le_of_lt (le_max_right M 0) hR.1
  let K := closure W ∩ sphere (0 : ℂ) R
  have hK : IsCompact K := (isCompact_sphere (0 : ℂ) R).inter_left isClosed_closure
  have hKr : K ⊆ f.regularSet := by
    intro x hx
    apply (f.forwardComponent_compact_target_bounded_closure_regular hn hz n (ball b q)
      (by rw [hclq]; exact isCompact_closedBall b q) hqV R).2
    exact ⟨hx.1, sphere_subset_closedBall hx.2⟩
  have himage : IsClosed (f.representative '' K) :=
    (hK.image_of_continuousOn (f.analyticOnNhd_regularSet.mono hKr).continuousOn).isClosed
  have hbnot : b ∉ f.representative '' K := by
    rintro ⟨x,hx,hfx⟩
    apply hRbad
    refine ⟨x,⟨hx.1, ?_⟩, ?_⟩
    · simpa only [mem_preimage, mem_singleton_iff] using hfx
    · simpa only [mem_sphere, dist_zero_right] using hx.2
  obtain ⟨η,hη,hηsub⟩ := Metric.isOpen_iff.mp himage.isOpen_compl b hbnot
  refine ⟨R,lt_of_le_of_lt (le_max_left M 0) hR.1,hRpos,min q η,lt_min hq hη, ?_, ?_⟩
  · exact (ball_subset_ball (min_le_left q η)).trans (subset_closure.trans hqV)
  · intro x hx hnorm hfx
    have hxW : x ∈ W := ⟨hx, ball_subset_ball (min_le_left q η) hfx⟩
    have hxK : x ∈ K := ⟨subset_closure hxW, by simpa only [mem_sphere,dist_zero_right] using hnorm⟩
    exact hηsub (ball_subset_ball (min_le_right q η) hfx) (mem_image_of_mem _ hxK)

end WanderingDynamics.PlaneMeromorphicMap
