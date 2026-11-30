module
public import MCWDClassification.DiscAutomorphismValueDirection
public import MCWDClassification.MinimisingLifts
public import Mathlib.Topology.Sequences

@[expose] public section
open Set Function Filter Topology AreaDeficit.Surfaces
noncomputable section
namespace MCWDClassification

/-- Evaluation is jointly continuous in the automorphism and disc point. -/
theorem continuous_discAut_apply :
    Continuous (fun p : DiscAut × unitDisc => p.1.val p.2) :=
  continuous_eval.comp (continuous_discAut_forward.prodMap continuous_id)

/-- Bounded displacement of zero gives a compact family of automorphisms,
via the checked value-at-zero and circle-direction parametrisation. -/
theorem isCompact_discAut_zero_displacement (R : ℝ) :
    IsCompact {e : DiscAut |
      RiemannDynamics.hyperbolicDistDisk (discZero : ℂ) (e.val discZero : ℂ) ≤ R} := by
  let K : Set unitDisc := {b |
    RiemannDynamics.hyperbolicDistDisk (discZero : ℂ) (b : ℂ) ≤ R}
  have hK : IsCompact K := disc_sublevel_isCompact discZero R
  have heq : discAutValueDirectionHomeomorph ⁻¹' (K ×ˢ (univ : Set Circle)) =
      {e : DiscAut | RiemannDynamics.hyperbolicDistDisk (discZero : ℂ)
        (e.val discZero : ℂ) ≤ R} := by
    ext e
    simp [K, discAutValueDirectionHomeomorph_apply]
  rw [← heq]
  exact discAutValueDirectionHomeomorph.isCompact_preimage.mpr (hK.prod isCompact_univ)

/-- If both moving points and their images converge in the disc, the
corresponding automorphisms have a convergent subsequence. This supplies
the compactness step in geometric convergence of deck orbits. -/
theorem discAut_tendsto_subseq_of_moving_point_images
    (e : ℕ → DiscAut) (x : ℕ → unitDisc) (a b : unitDisc)
    (hx : Tendsto x atTop (𝓝 a))
    (hy : Tendsto (fun n => (e n).val (x n)) atTop (𝓝 b)) :
    ∃ g : DiscAut, ∃ k : ℕ → ℕ, StrictMono k ∧ Tendsto (e ∘ k) atTop (𝓝 g) := by
  let R := RiemannDynamics.hyperbolicDistDisk (discZero : ℂ) (b : ℂ) +
    RiemannDynamics.hyperbolicDistDisk (discZero : ℂ) (a : ℂ) + 1
  have ht := ((disc_distance_continuous discZero).tendsto b |>.comp hy).add
    ((disc_distance_continuous discZero).tendsto a |>.comp hx)
  have hevent : ∀ᶠ n in atTop, e n ∈ {g : DiscAut |
      RiemannDynamics.hyperbolicDistDisk (discZero : ℂ) (g.val discZero : ℂ) ≤ R} := by
    filter_upwards [(tendsto_order.mp ht).2 R (by dsimp [R]; linarith)] with n hn
    have htri := RiemannDynamics.hyperbolicDistDisk_triangle discZero.property
      ((e n).val (x n)).property ((e n).val discZero).property
    have hiso := holomorphic_disc_homeomorph_distance (e n).val (e n).property.1
      (e n).property.2 (x n) discZero
    rw [hiso, RiemannDynamics.hyperbolicDistDisk_comm (x n : ℂ) (discZero : ℂ)] at htri
    exact (htri.trans_lt hn).le
  obtain ⟨g, _, k, hk, hkg⟩ := (isCompact_discAut_zero_displacement R).tendsto_subseq' hevent.frequently
  exact ⟨g, k, hk, hkg⟩

end MCWDClassification
