module
public import MCWDClassification.Prop52ActualLowerCollarRetainedFibres
public import MCWDClassification.Prop52InverseQuotientHorizontalCircle
public import MCWDClassification.Prop52ActualHorizontalNegativeWinding
public import MCWDClassification.Prop52UniformFixedCentreSubannulus

@[expose] public section
open Set Function Filter Metric Topology AreaDeficit.Surfaces unitInterval
open scoped Manifold Topology
noncomputable section
namespace MCWDClassification.PreferredDiscLift.Prop52FullCoordinateData.ActualPrimitiveCoverFamily
variable {F : HyperbolicSystem} {z : F.U 0} {P : PreferredDiscLift F z}
    {G : ℕ → unitDisc → unitDisc} {H : ClosedSubgroup DiscAut}
    {c : C(unitDisc, ℂ)} {A : AnnularCoordinateData P G H c}
    {u : ∀ n, C(F.U n, ℝ)} {D : ∀ n, SingularAnalyticFoliation (F.U n)}
    {C : Prop52FullCoordinateData A} {N : Prop52NormalizedPlaneData F z u D}

/-- Apply the proved fixed-centre bounded-loss theorem to the actual
quantitative lower collar. Its round subannulus loses only ONE uniform
constant from1/t; SAME-K fibre data is retained for the final planar placement. -/
theorem exists_actual_lower_collar_round_subannuli
    (B : ActualPrimitiveCoverFamily C N) (hc : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) c)
    (hu : ∀ n a, u n ((P.cover n).projection a) = (c (G n a)).im)
    (hrec : ∀ n x, u n x = u (n+1) (F.map n x))
    (hnon : ¬ ∃ q : ℝ, ∀ x : F.U 0, u 0 x = q)
    (hD : ∀ n a, (D n).leaf ((P.cover n).projection a) =
      (P.cover n).projection '' levelComponent (fun b => (c (G n b)).im) a) :
    ∃ K L : ℝ, 1 < K ∧ 0 < L ∧ ∀ᶠ n in atTop,
      0 < C.period n ∧ K*C.period n < 1 ∧
      (∀ a b : unitDisc,
        ball (C.coordinate n a) (K*C.period n) ⊆ (C.planeChart n).target →
        ball (C.coordinate n b) (K*C.period n) ⊆ (C.planeChart n).target →
        ((P.cover (n+A.cutoff)).projection a = (P.cover (n+A.cutoff)).projection b ↔
          ∃ k : ℤ, C.coordinate n b = C.coordinate n a+((k • C.period n : ℝ) : ℂ))) ∧
      ∃ r s : ℝ, 0 < r ∧ r < s ∧
        {w : ℂ | r < ‖w‖ ∧ ‖w‖ < s} ⊆ C.projectedCoordinate N n ''
          {ζ : ℂ | -1+K*C.period n < ζ.im ∧ ζ.im < 0} ∧
        1/C.period n ≤ roundAnnulusModulus r s+L := by
  obtain ⟨K,hK,hcollar⟩ := C.exists_actual_lower_trimmed_collar_with_fibres hc N
  obtain ⟨D₀,T,hD₀,hT,hinscribe⟩ := exists_uniform_fixed_centre_round_subannulus
  have hden : 0 < T+K+1 := by linarith
  have hsmall := C.period_limit.eventually (gt_mem_nhds (one_div_pos.mpr hden))
  refine ⟨K,K+D₀,hK,by linarith,?_⟩
  filter_upwards [hcollar,hsmall,B.exists_actual_negative_horizontal_loop hc hu hrec hnon hD,
    C.projectedCoordinate_periods N] with n hn hs hloop hp
  obtain ⟨ht,hKt,hfib,V,e,hV,hes,het,hcomm,he,hei,hmod⟩ := hn
  let R : ℝ := Real.exp ((2*Real.pi/C.period n)*(1-K*C.period n))
  have hR : 1 < R := Real.one_lt_exp_iff.mpr (mul_pos (div_pos Real.two_pi_pos ht) (by linarith))
  have hmodlarge : T < roundAnnulusModulus 1 R := by
    rw [hmod]
    have hmul := (lt_div_iff₀ hden).mp hs
    have hdiv : T+K+1 < 1/C.period n := (lt_div_iff₀ ht).mpr (by nlinarith)
    linarith
  let f : ℂ → ℂ := fun w => (e.symm w : ℂ)
  obtain ⟨hf,hi,himage⟩ := prop52_inverse_plane_quotient_embedding V e hes hei
  have hne (w : ℂ) (_hw : 1 < ‖w‖ ∧ ‖w‖ < R) : f w ≠ 0 := by
    have hv : (e.symm w : ℂ) ∈ (V : Set ℂ) := (e.symm w).property
    rw [hV] at hv
    obtain ⟨ζ,_,hζ⟩ := hv
    change (e.symm w : ℂ) ≠ 0
    rw [←hζ]
    exact C.projectedCoordinate_ne_zero N n ζ
  let ζ : ℂ := ((-1+K*C.period n)/2 : ℝ)*Complex.I
  have hζim : ζ.im = (-1+K*C.period n)/2 := by simp [ζ]
  have hζlo : -1+K*C.period n < ζ.im := by rw [hζim]; linarith
  have hζhi : ζ.im < 0 := by rw [hζim]; linarith
  have hζfull : ζ ∈ (C.planeChart n).target := by
    rw [C.planeChart_target]
    rcases C.image n with hh | ⟨b,hb,hh⟩
    · rw [hh]; change -1 < ζ.im; nlinarith [mul_pos (lt_trans zero_lt_one hK) ht]
    · rw [hh]; exact ⟨by nlinarith [mul_pos (lt_trans zero_lt_one hK) ht],hζhi.trans hb⟩
  obtain ⟨γ,hγ,hw⟩ := hloop ζ hζfull
  have hcl : γ 0 = γ 1 := by
    rw [hγ,hγ]
    simp only [Set.Icc.coe_zero,Set.Icc.coe_one,mul_zero,mul_one,Complex.ofReal_zero,add_zero]
    exact (hp.2 ζ hζfull).2.symm
  have hγne : ∀ s, γ s ≠ 0 := by intro s; rw [hγ]; exact C.projectedCoordinate_ne_zero N n _
  have hcirc := prop52_inverse_quotient_horizontal_circle_separation V e hes (C.period n)
    (C.projectedCoordinate N n) ζ (fun s => hcomm (ζ+(s : ℂ))
      (by simpa only [Complex.add_im,Complex.ofReal_im,add_zero] using hζlo)
      (by simpa only [Complex.add_im,Complex.ofReal_im,add_zero] using hζhi))
    γ hγ hcl hγne (by rw [hw]; norm_num)
  let q : ℝ := Real.exp (-(2*Real.pi/C.period n)*ζ.im)
  have hq1 : 1 < q := Real.one_lt_exp_iff.mpr (mul_pos_of_neg_of_neg
    (neg_neg_of_pos (div_pos Real.two_pi_pos ht)) hζhi)
  have hqR : q < R := by
    apply Real.exp_lt_exp.mpr
    have hcpos := div_pos Real.two_pi_pos ht
    nlinarith
  obtain ⟨r,s,hr,hrs,hsub,hbound⟩ := hinscribe f 1 R zero_lt_one hR hmodlarge
    (by simpa only [het] using hf) (by simpa only [het] using hi) hne ⟨q,hq1,hqR,hcirc⟩
  refine ⟨ht,hKt,hfib,r,s,hr,hrs,?_,?_⟩
  · have him : f '' {w : ℂ | 1 < ‖w‖ ∧ ‖w‖ < R} = (V : Set ℂ) := by
      simpa only [het] using himage
    rw [him,hV] at hsub
    exact hsub
  · rw [hmod] at hbound
    linarith
end MCWDClassification.PreferredDiscLift.Prop52FullCoordinateData.ActualPrimitiveCoverFamily
