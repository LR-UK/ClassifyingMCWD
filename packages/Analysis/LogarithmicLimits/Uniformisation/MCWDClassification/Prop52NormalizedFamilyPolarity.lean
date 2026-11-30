module
public import MCWDClassification.Section5RetainedNormalizedFamilyBridge
public import MCWDClassification.Section5AffineHeightNormalization

@[expose] public section
open Set Function Filter Metric AreaDeficit.Surfaces
open scoped Topology Manifold
noncomputable section
namespace MCWDClassification.PreferredDiscLift.AnnularCoordinateData

/-- The SAME public normalized family differs from the retained raw height
by positive scaling, or by reversing the two strip ends followed by positive
scaling. The affine intercept is determined by the full union range. -/
theorem normalized_family_affine_polarity
    {F : HyperbolicSystem} {z : F.U 0} {P : PreferredDiscLift F z}
    {G : ℕ → unitDisc → unitDisc} {H : ClosedSubgroup DiscAut}
    {c : C(unitDisc, ℂ)} (A : AnnularCoordinateData P G H c)
    (u : ∀ n, F.U n → ℝ) (v : ∀ n, C(F.U n, ℝ))
    (hdesc : ∀ n a, v n ((P.cover n).projection a) = (c (G n a)).im)
    (α β : ℝ) (hα : α ≠ 0) (hrel : ∀ n x, v n x = α*u n x+β)
    (hrange : (⋃ n, range (u n)) = Ioo (0 : ℝ) 1 ∨ (⋃ n, range (u n)) = Ioi (0 : ℝ)) :
    (0 < α ∧ β = 0) ∨
      ∃ h : ℝ, 0 < h ∧ A.domain = translationStrip h ∧ α < 0 ∧ β = h := by
  have hdescu (n : ℕ) (a : unitDisc) :
      u n ((P.cover n).projection a) = (1/α)*(c (G n a)).im+(-β/α) := by
    have hh := hrel n ((P.cover n).projection a)
    rw [hdesc] at hh
    field_simp
    nlinarith
  have hU := iUnion_range_affine_cover_height F.U unitDisc
    (fun n => (P.cover n).projection) (fun n => (P.cover n).surjective)
    u (fun n a => (c (G n a)).im) (1/α) (-β/α) hdescu
  have hvr := iUnion_range_eq_of_surjective_descent F.U unitDisc
    (fun n => (P.cover n).projection) (fun n => (P.cover n).surjective)
    (fun n => (v n : F.U n → ℝ)) (fun n a => (c (G n a)).im) hdesc
  rw [← hvr,A.retained_harmonic_union_range (fun n => (v n : F.U n → ℝ)) hdesc] at hU
  rcases A.domain_model with hd | ⟨h,hd⟩
  · rw [hd,imaginary_image_halfPlane] at hU
    rcases hrange with hi | hh
    · exact False.elim (affine_halfline_image_ne_interval (1/α) (-β/α) (hU.symm.trans hi))
    · have hp := affine_halfline_image_normalization (1/α) (-β/α) (hU.symm.trans hh)
      refine Or.inl ⟨one_div_pos.mp hp.1,?_⟩
      exact neg_eq_zero.mp ((div_eq_zero_iff.mp hp.2).resolve_right hα)
  · have hbase : c discZero ∈ A.domain := by
      rw [← A.coordinate_eq]
      exact A.forward_maps discZero.property
    rw [hd] at hbase
    have hh : 0 < h := hbase.1.trans hbase.2
    rw [hd,imaginary_image_strip] at hU
    rcases hrange with hi | hhalf
    · obtain hpos | hneg := affine_interval_image_normalization h (1/α) (-β/α) hh (hU.symm.trans hi)
      · refine Or.inl ⟨?_,neg_eq_zero.mp ((div_eq_zero_iff.mp hpos.1).resolve_right hα)⟩
        have heq : h = α := by
          have hm := congrArg (fun x : ℝ => α*x) hpos.2
          field_simp at hm
          nlinarith
        exact heq ▸ hh
      · have heq : h = -α := by
          have hm := congrArg (fun x : ℝ => α*x) hneg.2
          field_simp at hm
          nlinarith
        have hb : -β = α := by simpa only [one_mul] using (div_eq_iff hα).mp hneg.1
        exact Or.inr ⟨h,hh,hd,by linarith,by linarith⟩
    · exact False.elim (affine_interval_image_ne_halfline h (1/α) (-β/α) hh (hU.symm.trans hhalf))
end MCWDClassification.PreferredDiscLift.AnnularCoordinateData
