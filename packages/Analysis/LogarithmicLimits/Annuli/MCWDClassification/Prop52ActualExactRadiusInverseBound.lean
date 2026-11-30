module
public import MCWDClassification.Prop52ExactRadiusInverseBound
public import MCWDClassification.Prop52ActualNegativeInverseAnchor
public import MCWDClassification.Prop52ActualInverseCoverPeriod
public import MCWDClassification.Prop52ActualRealCurveNormControl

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

/-- The ACTUAL author's inner radius is positive and has the required
upper logarithmic bound, with the SAME minimizing period. This uses the
actual inverse cover of the maximal round component and strip comparison. -/
theorem actual_exact_inner_radius_inverse_bound
    (B : ActualPrimitiveCoverFamily C N) (hc : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) c)
    (hu : ∀ n a, u n ((P.cover n).projection a) = (c (G n a)).im)
    (hrec : ∀ n x, u n x = u (n+1) (F.map n x))
    (hnon : ¬ ∃ q : ℝ, ∀ x : F.U 0, u 0 x = q)
    (hD : ∀ n a, (D n).leaf ((P.cover n).projection a) =
      (P.cover n).projection '' levelComponent (fun b => (c (G n b)).im) a) :
    ∀ᶠ n in atTop, Real.exp ((2*Real.pi/C.period n)*
      (C.period n*Real.log ((1 : ℝ)/2)/(2*Real.pi)-1)) ≤
        prop52InnerRadius (N.planeDomain (n+A.cutoff)) := by
  obtain ⟨a,hanchor⟩ := B.exists_actual_negative_inverse_anchor hc hu hrec hnon hD
  have hbase := (tendsto_add_atTop_nat A.cutoff).eventually
    (C.eventually_actual_maximal_round_inner_boundary hc u hu D hD N)
  filter_upwards [B.data,hanchor,hbase,B.actual_real_coordinate_norm_bounds hc hu hrec hnon hD,
    B.eventually_actual_inverse_period hc hu hrec hnon hD] with n hn ha hb hr hp
  obtain ⟨ht,hs,htarget,_,_,hi,_,_,hback,_,_⟩ := hn
  have h1 : (1 : ℂ) ∈ prop52RoundEnvelope (N.planeDomain (n+A.cutoff)) :=
    connectedComponentIn_subset _ _ hb.1
  have hconv : Convex ℝ (B.cover n).target := by
    rw [htarget]
    exact prop52_maximal_round_negative_exponential_preimage_convex _
      (N.planeDomain _).isOpen (N.zero_not_mem_range _) h1 (C.period n) ht
  have hlower (ζ : ℂ) (hζ : ζ ∈ (B.cover n).source) : -1 < ζ.im := by
    rw [hs] at hζ
    have hfull := (connectedComponentIn_subset _ _ hζ).1
    rw [C.planeChart_target] at hfull
    rcases C.image n with hh | ⟨b,_,hh⟩
    · rw [hh] at hfull;exact hfull
    · rw [hh] at hfull;exact hfull.1
  have hinner (ζ : ℂ) (hζ : ζ.im ≤ 0) :
      ζ ∈ (B.cover n).target ↔ prop52InnerRadius (N.planeDomain (n+A.cutoff)) <
        Real.exp ((2*Real.pi/C.period n)*ζ.im) := by
    rw [htarget]
    change translationExp (C.period n) (-ζ) ∈ prop52MaximalRoundRegion _ ↔ _
    have hnorm : ‖translationExp (C.period n) (-ζ)‖ =
        Real.exp ((2*Real.pi/C.period n)*ζ.im) := by
      rw [norm_translationExp,Complex.neg_im,neg_mul_neg]
    have hnormle : ‖translationExp (C.period n) (-ζ)‖ ≤ 1 := by
      rw [hnorm]
      exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos
        (div_pos Real.two_pi_pos ht).le hζ)
    simpa only [hnorm] using hb.2.2 (translationExp (C.period n) (-ζ)) hnormle
  exact prop52_exact_radius_lower_bound_of_cover_inverse _ _
    (prop52_inner_radius_is_minimum (N.planeDomain (n+A.cutoff))).1.1.1 ht
    (B.cover n) (C.projectedCoordinate N n) hconv hi hlower hback
    (fun s => (hr s).1) hinner hp a ha.1 ha.2.1 ha.2.2

/-- Positivity and the exact O(1) upper side of the period/log-radius
comparison are conclusions, never assumptions on the manuscript radius. -/
theorem actual_exact_inner_radius_positive_and_log_upper
    (B : ActualPrimitiveCoverFamily C N) (hc : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) c)
    (hu : ∀ n a, u n ((P.cover n).projection a) = (c (G n a)).im)
    (hrec : ∀ n x, u n x = u (n+1) (F.map n x))
    (hnon : ¬ ∃ q : ℝ, ∀ x : F.U 0, u 0 x = q)
    (hD : ∀ n a, (D n).leaf ((P.cover n).projection a) =
      (P.cover n).projection '' levelComponent (fun b => (c (G n b)).im) a) :
    ∀ᶠ n in atTop, 0 < prop52InnerRadius (N.planeDomain (n+A.cutoff)) ∧
      prop52InnerRadius (N.planeDomain (n+A.cutoff)) < 1 ∧
      |Real.log (prop52InnerRadius (N.planeDomain (n+A.cutoff)))| ≤
        2*Real.pi/C.period n+Real.log 2 := by
  have hbase := (tendsto_add_atTop_nat A.cutoff).eventually
    (C.eventually_actual_maximal_round_inner_boundary hc u hu D hD N)
  filter_upwards [B.actual_exact_inner_radius_inverse_bound hc hu hrec hnon hD,
    hbase,C.translation] with n hn hb ht
  let r := prop52InnerRadius (N.planeDomain (n+A.cutoff))
  have hr : 0 < r := (Real.exp_pos _).trans_le hn
  refine ⟨hr,hb.2.1,?_⟩
  have hh := Real.log_le_log (Real.exp_pos _) hn
  rw [Real.log_exp] at hh
  have hA : (2*Real.pi/C.period n)*(C.period n*Real.log ((1 : ℝ)/2)/(2*Real.pi)-1) =
      Real.log ((1 : ℝ)/2)-2*Real.pi/C.period n := by field_simp [ht.1.ne']
  rw [hA] at hh
  have hhalf : Real.log ((1 : ℝ)/2) = -Real.log 2 := by
    rw [Real.log_div (by norm_num) (by norm_num),Real.log_one]
    ring
  rw [hhalf] at hh
  rw [abs_of_neg (Real.log_neg hr hb.2.1)]
  linarith
end MCWDClassification.PreferredDiscLift.Prop52FullCoordinateData.ActualPrimitiveCoverFamily
