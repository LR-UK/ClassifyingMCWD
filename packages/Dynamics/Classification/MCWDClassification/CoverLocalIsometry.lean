module
public import MCWDClassification.CoverMetric

@[expose] public section
open Set Function Metric
open scoped Manifold
noncomputable section
namespace MCWDClassification
open AreaDeficit.Surfaces

variable {M : Type*} [TopologicalSpace M] [T1Space M] [ChartedSpace ℂ M]
  [IsManifold 𝓘(ℂ) 1 M]

omit [T1Space M] in
/-- Local injectivity separates the centre from all other points of its
covering fibre by a positive hyperbolic distance. -/
theorem exists_positive_fibre_gap (p : DiscCover M) (a : unitDisc) :
    ∃ δ > 0, ∀ b : unitDisc, p.projection b = p.projection a → b ≠ a →
      δ ≤ RiemannDynamics.hyperbolicDistDisk (a : ℂ) (b : ℂ) := by
  obtain ⟨e, ha, he⟩ := p.covering.isLocalHomeomorph a
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp e.open_source a ha
  refine ⟨2 * Real.arsinh ε, mul_pos (by norm_num) (Real.arsinh_pos_iff.mpr hε), ?_⟩
  intro b hb hba
  apply le_of_not_gt
  intro hd
  have hbound := two_arsinh_norm_sub_le_disc_distance a.property b.property
  have hn : ‖(a : ℂ) - (b : ℂ)‖ < ε := by
    apply Real.arsinh_lt_arsinh.mp
    linarith
  have hbs : b ∈ e.source := hball (by
    simpa only [Metric.mem_ball, Subtype.dist_eq, dist_eq_norm, norm_sub_rev] using hn)
  apply hba
  apply e.injOn hbs ha
  simpa only [← he] using hb

/-- A disc covering preserves distances on a sufficiently small ball.
A shorter competing lift would yield a nontrivial deck displacement smaller
than the positive fibre gap. -/
theorem exists_covering_isometry_radius (p : DiscCover M) (a : unitDisc) :
    ∃ r > 0, ∀ u v : unitDisc,
      RiemannDynamics.hyperbolicDistDisk (a : ℂ) (u : ℂ) < r →
      RiemannDynamics.hyperbolicDistDisk (a : ℂ) (v : ℂ) < r →
      coverDistance p (p.projection u) (p.projection v) =
        RiemannDynamics.hyperbolicDistDisk (u : ℂ) (v : ℂ) := by
  obtain ⟨δ, hδ, hgap⟩ := exists_positive_fibre_gap p a
  refine ⟨δ / 4, div_pos hδ (by norm_num), ?_⟩
  intro u v hu hv
  obtain ⟨w, hw, hd⟩ := exists_minimising_lift p u (p.projection v)
  obtain ⟨e, he, hdeck, hh, hi⟩ := exists_holomorphic_deck p v w hw.symm
  have hdis : RiemannDynamics.hyperbolicDistDisk (w : ℂ) (e a : ℂ) =
      RiemannDynamics.hyperbolicDistDisk (v : ℂ) (a : ℂ) := by
    simpa only [he] using holomorphic_disc_homeomorph_distance e hh hi v a
  have hsmall : RiemannDynamics.hyperbolicDistDisk (u : ℂ) (w : ℂ) ≤
      RiemannDynamics.hyperbolicDistDisk (u : ℂ) (v : ℂ) := by
    rw [← hd]
    exact coverDistance_le p u v
  have htri := RiemannDynamics.hyperbolicDistDisk_triangle u.property a.property v.property
  have ht₁ := RiemannDynamics.hyperbolicDistDisk_triangle a.property u.property (e a).property
  have ht₂ := RiemannDynamics.hyperbolicDistDisk_triangle u.property w.property (e a).property
  have hea : e a = a := by
    by_contra hne
    have hlarge := hgap (e a) (congrFun hdeck a) hne
    rw [hdis] at ht₂
    rw [RiemannDynamics.hyperbolicDistDisk_comm (u : ℂ) (a : ℂ)] at htri
    rw [RiemannDynamics.hyperbolicDistDisk_comm (v : ℂ) (a : ℂ)] at ht₂
    linarith
  have hid := deck_eq_id_of_fixed_point p e hdeck a hea
  have hwv : w = v := he.symm.trans (congrFun hid v)
  simpa only [hwv] using hd

end MCWDClassification
