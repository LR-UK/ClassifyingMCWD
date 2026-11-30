module
public import MCWDClassification.Prop52ActualTrimmedCoordinateQuotients
public import MCWDClassification.Prop52ActualFullStripUpperMargin
public import MCWDClassification.Prop52TrimmedStripGeometry

@[expose] public section
open Set Function Filter Metric Topology AreaDeficit.Surfaces
open scoped Manifold Topology
noncomputable section
namespace MCWDClassification.PreferredDiscLift.Prop52FullCoordinateData

/-- The actual embedded lower collar has modulus 1/t-K for ONE constant K.
Its image and conformal coordinate are constructed from the SAME marked
full projection. This supplies the quantitative collar, not just a kernel
convergence statement. -/
theorem exists_actual_lower_trimmed_collar_with_fibres
    {F : HyperbolicSystem} {z : F.U 0} {P : PreferredDiscLift F z}
    {G : ℕ → unitDisc → unitDisc} {H : ClosedSubgroup DiscAut}
    {c : C(unitDisc, ℂ)} {A : AnnularCoordinateData P G H c}
    {u : ∀ n, C(F.U n, ℝ)} {D : ∀ n, SingularAnalyticFoliation (F.U n)}
    (C : Prop52FullCoordinateData A) (hc : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) c)
    (N : Prop52NormalizedPlaneData F z u D) :
    ∃ K : ℝ, 1 < K ∧ ∀ᶠ n in atTop, 0 < C.period n ∧ K*C.period n < 1 ∧
      (∀ a b : unitDisc,
        ball (C.coordinate n a) (K*C.period n) ⊆ (C.planeChart n).target →
        ball (C.coordinate n b) (K*C.period n) ⊆ (C.planeChart n).target →
        ((P.cover (n+A.cutoff)).projection a = (P.cover (n+A.cutoff)).projection b ↔
          ∃ k : ℤ, C.coordinate n b = C.coordinate n a+((k • C.period n : ℝ) : ℂ))) ∧
      ∃ (B : TopologicalSpace.Opens ℂ) (e : OpenPartialHomeomorph B ℂ),
      (B : Set ℂ) = C.projectedCoordinate N n ''
        {ζ : ℂ | -1+K*C.period n < ζ.im ∧ ζ.im < 0} ∧
      e.source = univ ∧ e.target =
        {w : ℂ | 1 < ‖w‖ ∧ ‖w‖ < Real.exp ((2*Real.pi/C.period n)*(1-K*C.period n))} ∧
      (∀ ζ : ℂ, -1+K*C.period n < ζ.im → ζ.im < 0 →
        ∃ b : B, (b : ℂ) = C.projectedCoordinate N n ζ ∧
          e b = translationExp (C.period n) ζ) ∧
      MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) e e.source ∧
      MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) e.symm e.target ∧
      roundAnnulusModulus 1 (Real.exp ((2*Real.pi/C.period n)*(1-K*C.period n))) =
        1/C.period n-K := by
  obtain ⟨Kq,hKq,hquot⟩ := C.exists_uniform_trimmed_coordinate_quotients N
  obtain ⟨Kf,hKf,hfib⟩ := C.exists_uniform_trimmed_coordinate_fibre_iff
  let K : ℝ := max Kq Kf
  have hK : 1 < K := hKq.trans_le (le_max_left _ _)
  obtain ⟨δ,hδ,hmargin⟩ := C.exists_eventual_full_strip_upper_margin hc
  have hKpos : 0 < K := lt_trans zero_lt_one hK
  have hsmall := C.period_limit.eventually
    (gt_mem_nhds (div_pos (lt_min zero_lt_one hδ) hKpos))
  refine ⟨K,hK,?_⟩
  filter_upwards [hquot,hmargin,hsmall,hfib] with n hn hm hs hf
  have hρ : 0 < K*C.period n := mul_pos hKpos hn.1
  have hρsmall : K*C.period n < min 1 δ := by
    have hh := (lt_div_iff₀ hKpos).mp hs
    nlinarith
  have hρ1 : K*C.period n < 1 := hρsmall.trans_le (min_le_left _ _)
  have hρδ : K*C.period n < δ := hρsmall.trans_le (min_le_right _ _)
  let W : TopologicalSpace.Opens ℂ :=
    ⟨{ζ : ℂ | -1+K*C.period n < ζ.im ∧ ζ.im < 0},
      (isOpen_lt continuous_const Complex.continuous_im).inter
        (isOpen_lt Complex.continuous_im continuous_const)⟩
  have hWne : (W : Set ℂ).Nonempty := by
    refine ⟨((-1+K*C.period n)/2 : ℝ)*Complex.I,?_⟩
    change -1+K*C.period n < (((-1+K*C.period n)/2 : ℝ)*Complex.I).im ∧
      (((-1+K*C.period n)/2 : ℝ)*Complex.I).im < 0
    simp only [Complex.mul_im,Complex.ofReal_re,Complex.I_im,mul_one,
      Complex.ofReal_im,Complex.I_re,mul_zero]
    constructor <;> linarith
  have hballs : ∀ ζ ∈ W, ball ζ (K*C.period n) ⊆ (C.planeChart n).target := by
    intro ζ hζ
    apply Subset.trans _ hm
    apply prop52_ball_subset_horizontal_strip
    · exact le_of_lt hζ.1
    · have hz : ζ.im < 0 := hζ.2
      linarith
  obtain ⟨B,q,e,hB,hq,hes,het,he,heh,heih⟩ := hn.2 W hWne (fun ζ hζ =>
    (ball_subset_ball (mul_le_mul_of_nonneg_right (le_max_left Kq Kf) hn.1.le)).trans (hballs ζ hζ))
  refine ⟨hn.1,hρ1,?_,B,e,hB,hes,?_,?_,heh,heih,
    prop52_lower_trimmed_strip_modulus K (C.period n) hn.1.ne'⟩
  · intro a b ha hb
    exact hf.2 a b
      ((ball_subset_ball (mul_le_mul_of_nonneg_right (le_max_right Kq Kf) hn.1.le)).trans ha)
      ((ball_subset_ball (mul_le_mul_of_nonneg_right (le_max_right Kq Kf) hn.1.le)).trans hb)
  · exact het.trans (prop52_lower_trimmed_strip_exponential_image K (C.period n) hn.1)
  · intro ζ hζl hζh
    exact ⟨q ⟨ζ,hζl,hζh⟩,hq _,he _⟩
end MCWDClassification.PreferredDiscLift.Prop52FullCoordinateData
