module
public import MCWDClassification.Prop52ActualInverseCoverConvergence
public import MCWDClassification.Prop52SymmetricStripRadiiExhaustion

@[expose] public section
open Set Function Filter Metric AreaDeficit.Surfaces
open scoped Manifold Topology
noncomputable section
namespace MCWDClassification.PreferredDiscLift.Prop52FullCoordinateData.ActualPrimitiveCoverFamily
variable {F : HyperbolicSystem} {z : F.U 0} {P : PreferredDiscLift F z}
    {G : ℕ → unitDisc → unitDisc} {H : ClosedSubgroup DiscAut}
    {c : C(unitDisc, ℂ)} {A : AnnularCoordinateData P G H c}
    {u : ∀ n, C(F.U n, ℝ)} {D : ∀ n, SingularAnalyticFoliation (F.U n)}
    {C : Prop52FullCoordinateData A} {N : Prop52NormalizedPlaneData F z u D}

/-- The SAME actual inverse covers have a fixed negative anchor below the
physical half-radius. Both its domain membership and negative inverse
height follow from checked compact kernel/inverse convergence. -/
theorem exists_actual_negative_inverse_anchor
    (B : ActualPrimitiveCoverFamily C N) (hc : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) c)
    (hu : ∀ n a, u n ((P.cover n).projection a) = (c (G n a)).im)
    (hrec : ∀ n x, u n x = u (n+1) (F.map n x))
    (hnon : ¬ ∃ q : ℝ, ∀ x : F.U 0, u 0 x = q)
    (hD : ∀ n a, (D n).leaf ((P.cover n).projection a) =
      (P.cover n).projection '' levelComponent (fun b => (c (G n b)).im) a) :
    ∃ a : ℂ, ∀ᶠ n in atTop, a ∈ (B.cover n).target ∧
      ‖translationExp (C.period n) (-a)‖ < (1 : ℝ)/2 ∧
      ((B.cover n).symm a).im < 0 := by
  have h0 : (0 : ℂ) ∈ (retainedPlaneChart A hc).target := by
    simpa only [retainedPlaneChart_zero] using (retainedPlaneChart A hc).map_source
      (show (0 : ℂ) ∈ (retainedPlaneChart A hc).source by
        rw [retainedPlaneChart_source];exact mem_ball_self zero_lt_one)
  obtain ⟨r,hr,hrsub⟩ := Metric.isOpen_iff.mp (retainedPlaneChart A hc).open_target 0 h0
  let δ := r/2
  have hδ : 0 < δ := half_pos hr
  let a : ℂ := -(δ : ℂ)*Complex.I
  have haim : a.im = -δ := by simp [a]
  have hat : a ∈ (retainedPlaneChart A hc).target := by
    apply hrsub
    rw [mem_ball_zero_iff]
    have hn : ‖a‖ = δ := by
      dsimp only [a]
      rw [norm_mul,norm_neg,Complex.norm_I,mul_one,Complex.norm_of_nonneg hδ.le]
    rw [hn]
    exact half_lt_self hr
  have hpre := B.actual_cover_compact_inverse_stability hc hu hrec hnon hD
    {a} isCompact_singleton (singleton_subset_iff.mpr hat) (δ/2) (half_pos hδ)
  have hrad := prop52_symmetric_strip_radii_exhaust δ hδ C.period C.period_limit
    (C.translation.mono fun _ h => h.1) 3 (by norm_num)
  refine ⟨a,?_⟩
  filter_upwards [hpre,hrad] with n hn hs
  refine ⟨hn.1 (mem_singleton a),?_,?_⟩
  · have hnorm : ‖translationExp (C.period n) (-a)‖ =
        Real.exp (-(2*Real.pi/C.period n)*δ) := by
      rw [norm_translationExp,Complex.neg_im,neg_mul_neg,haim,mul_neg,neg_mul]
    rw [hnorm]
    exact hs.1.trans (by norm_num)
  · have hdist := hn.2 a (mem_singleton a)
    rw [dist_eq_norm] at hdist
    have hh := (Complex.abs_im_le_norm ((B.cover n).symm a-a)).trans_lt hdist
    rw [Complex.sub_im,haim,sub_neg_eq_add,abs_lt] at hh
    linarith [hh.2]
end MCWDClassification.PreferredDiscLift.Prop52FullCoordinateData.ActualPrimitiveCoverFamily
