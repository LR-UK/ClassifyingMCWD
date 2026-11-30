module
public import MCWDClassification.Prop52ActualTrimmedCoordinateQuotients
public import MCWDClassification.Prop52ActualFullStripUpperMargin
public import MCWDClassification.Prop52SymmetricStripExponential

@[expose] public section
open Set Function Filter Metric Topology AreaDeficit.Surfaces
open scoped Manifold Topology
noncomputable section
namespace MCWDClassification.PreferredDiscLift.Prop52FullCoordinateData

/-- A fixed symmetric strip around the real axis has an actual embedded
quotient. Its round source annuli exhaust the punctured plane as t tends0;
the coordinate still intertwines the SAME actual projection and exponential. -/
theorem exists_actual_symmetric_strip_quotients
    {F : HyperbolicSystem} {z : F.U 0} {P : PreferredDiscLift F z}
    {G : ℕ → unitDisc → unitDisc} {H : ClosedSubgroup DiscAut}
    {c : C(unitDisc, ℂ)} {A : AnnularCoordinateData P G H c}
    {u : ∀ n, C(F.U n, ℝ)} {D : ∀ n, SingularAnalyticFoliation (F.U n)}
    (C : Prop52FullCoordinateData A) (hc : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) c)
    (N : Prop52NormalizedPlaneData F z u D) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop, 0 < C.period n ∧
      ∃ (B : TopologicalSpace.Opens ℂ) (e : OpenPartialHomeomorph B ℂ),
      (B : Set ℂ) = C.projectedCoordinate N n '' {ζ : ℂ | |ζ.im| < δ} ∧
      e.source = univ ∧ e.target =
        {w : ℂ | Real.exp (-(2*Real.pi/C.period n)*δ) < ‖w‖ ∧
          ‖w‖ < Real.exp ((2*Real.pi/C.period n)*δ)} ∧
      (∀ s : ℝ, ∃ b : B, (b : ℂ) = C.projectedCoordinate N n (s : ℂ) ∧
        e b = translationExp (C.period n) (s : ℂ)) ∧
      MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) e e.source ∧
      MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) e.symm e.target := by
  obtain ⟨K,hK,hquot⟩ := C.exists_uniform_trimmed_coordinate_quotients N
  obtain ⟨η,hη,hmargin⟩ := C.exists_eventual_full_strip_upper_margin hc
  let δ : ℝ := min (1/4) (η/4)
  have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ1 : δ ≤ 1/4 := min_le_left _ _
  have hδη : δ ≤ η/4 := min_le_right _ _
  have hKpos : 0 < K := lt_trans zero_lt_one hK
  have hsmall := C.period_limit.eventually (gt_mem_nhds (div_pos hδ hKpos))
  refine ⟨δ,hδ,?_⟩
  filter_upwards [hquot,hmargin,hsmall] with n hn hm hs
  have hρ : K*C.period n < δ := by
    have hh := (lt_div_iff₀ hKpos).mp hs
    nlinarith
  let W : TopologicalSpace.Opens ℂ := ⟨{ζ : ℂ | |ζ.im| < δ},
    isOpen_lt Complex.continuous_im.abs continuous_const⟩
  have hWne : (W : Set ℂ).Nonempty := ⟨0,by change |(0 : ℂ).im| < δ; simpa only [Complex.zero_im,abs_zero] using hδ⟩
  have hballs : ∀ ζ ∈ W, ball ζ (K*C.period n) ⊆ (C.planeChart n).target := by
    intro ζ hζ
    change |ζ.im| < δ at hζ
    have hh := abs_lt.mp hζ
    apply Subset.trans _ hm
    apply prop52_ball_subset_horizontal_strip <;> linarith
  obtain ⟨B,q,e,hB,hq,hes,het,he,heh,heih⟩ := hn.2 W hWne hballs
  refine ⟨hn.1,B,e,hB,hes,?_,?_,heh,heih⟩
  · exact het.trans (prop52_symmetric_strip_exponential_image δ (C.period n) hn.1)
  · intro s
    have hsW : (s : ℂ) ∈ W := by change |(s : ℂ).im| < δ; simpa only [Complex.ofReal_im,abs_zero] using hδ
    exact ⟨q ⟨s,hsW⟩,hq _,he _⟩
end MCWDClassification.PreferredDiscLift.Prop52FullCoordinateData
