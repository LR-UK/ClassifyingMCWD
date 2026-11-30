module
public import MCWDClassification.Prop52PeriodicBandFrontier
public import MCWDClassification.Prop52ClosedBandProjectionFibres
public import MCWDClassification.Prop52ActualFullStripUpperMargin
public import MCWDClassification.Prop52TrimmedStripGeometry

@[expose] public section
open Set Function Filter Metric AreaDeficit.Surfaces
open scoped Topology Manifold
noncomputable section
namespace MCWDClassification.PreferredDiscLift.Prop52FullCoordinateData

/-- Exact boundary geometry for the SAME actual lower trimmed collar,
retaining ANY chosen quantitative K and its established raw fibre criterion.
The endpoints of its closed band are covered, not assumed to extend through
an inverse annulus coordinate. -/
theorem eventually_actual_lower_collar_boundary_geometry
    {F : HyperbolicSystem} {z : F.U 0} {P : PreferredDiscLift F z}
    {G : ℕ → unitDisc → unitDisc} {H : ClosedSubgroup DiscAut}
    {c : C(unitDisc, ℂ)} {A : AnnularCoordinateData P G H c}
    {u : ∀ n, C(F.U n, ℝ)} {D : ∀ n, SingularAnalyticFoliation (F.U n)}
    (C : Prop52FullCoordinateData A) (hc : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) c)
    (N : Prop52NormalizedPlaneData F z u D) (K : ℝ) (hK : 1 < K) :
    ∀ᶠ n in atTop, 0 < C.period n ∧ K*C.period n < 1 ∧
      ∀ B : TopologicalSpace.Opens ℂ,
      (B : Set ℂ) = C.projectedCoordinate N n ''
        {ζ : ℂ | -1+K*C.period n < ζ.im ∧ ζ.im < 0} →
      (∀ a b : unitDisc,
        ball (C.coordinate n a) (K*C.period n) ⊆ (C.planeChart n).target →
        ball (C.coordinate n b) (K*C.period n) ⊆ (C.planeChart n).target →
        ((P.cover (n+A.cutoff)).projection a = (P.cover (n+A.cutoff)).projection b ↔
          ∃ k : ℤ, C.coordinate n b = C.coordinate n a+((k • C.period n : ℝ) : ℂ))) →
      IsConnected (B : Set ℂ) ∧ IsCompact (closure (B : Set ℂ)) ∧
      frontier (B : Set ℂ) =
        range (fun s : ℝ => C.projectedCoordinate N n ((s : ℂ)+((-1+K*C.period n : ℝ) : ℂ)*Complex.I)) ∪
        range (fun s : ℝ => C.projectedCoordinate N n (s : ℂ)) ∧
      TauCeti.IsJordanCurve
        (range (fun s : ℝ => C.projectedCoordinate N n ((s : ℂ)+((-1+K*C.period n : ℝ) : ℂ)*Complex.I))) ∧
      TauCeti.IsJordanCurve (range (fun s : ℝ => C.projectedCoordinate N n (s : ℂ))) ∧
      Disjoint
        (range (fun s : ℝ => C.projectedCoordinate N n ((s : ℂ)+((-1+K*C.period n : ℝ) : ℂ)*Complex.I)))
        (range (fun s : ℝ => C.projectedCoordinate N n (s : ℂ))) ∧
      (0 : ℂ) ∉ closure (B : Set ℂ) := by
  obtain ⟨δ,hδ,hmargin⟩ := C.exists_eventual_full_strip_upper_margin hc
  have hKp : 0 < K := lt_trans zero_lt_one hK
  have hsmall := C.period_limit.eventually (gt_mem_nhds (div_pos (lt_min zero_lt_one hδ) hKp))
  filter_upwards [hmargin,C.projectedCoordinate_periods N,hsmall] with n hm hp hs
  have hρ : 0 < K*C.period n := mul_pos hKp hp.1
  have hρsmall : K*C.period n < min 1 δ := by
    have hh := (lt_div_iff₀ hKp).mp hs
    nlinarith
  have hρ1 := hρsmall.trans_le (min_le_left 1 δ)
  have hρδ := hρsmall.trans_le (min_le_right 1 δ)
  refine ⟨hp.1,hρ1,?_⟩
  intro B hB hfibre
  have hballs : ∀ ζ : ℂ, -1+K*C.period n ≤ ζ.im → ζ.im ≤ 0 →
      ball ζ (K*C.period n) ⊆ (C.planeChart n).target := by
    intro ζ hζl hζh
    apply Subset.trans _ hm
    apply prop52_ball_subset_horizontal_strip ζ (K*C.period n) (-1) δ hζl
    linarith
  have hclosed : {ζ : ℂ | -1+K*C.period n ≤ ζ.im ∧ ζ.im ≤ 0} ⊆ (C.planeChart n).target := by
    intro ζ hζ
    exact hballs ζ hζ.1 hζ.2 (mem_ball_self hρ)
  have hper : ∀ ζ : ℂ, -1+K*C.period n ≤ ζ.im → ζ.im ≤ 0 →
      C.projectedCoordinate N n (ζ+(C.period n : ℂ)) = C.projectedCoordinate N n ζ :=
    fun ζ hl hh => (hp.2 ζ (hclosed ⟨hl,hh⟩)).2
  have hcomplex : ∀ ζ : ℂ, -1+K*C.period n ≤ ζ.im → ζ.im ≤ 0 → ∀ ω : ℂ,
      -1+K*C.period n ≤ ω.im → ω.im ≤ 0 →
      C.projectedCoordinate N n ζ = C.projectedCoordinate N n ω →
      ∃ k : ℤ, ω = ζ+((k • C.period n : ℝ) : ℂ) := by
    intro ζ hζl hζh ω hωl hωh heq
    exact (C.projectedCoordinate_fibre_iff_of_trimmed_disc_fibres N n (K*C.period n) hρ
      hfibre ζ ω (hballs ζ hζl hζh) (hballs ω hωl hωh)).mp heq
  have hgeom := prop52_periodic_band_boundary_geometry (C.projectedCoordinate N n)
    (C.period n) (-1+K*C.period n) 0 hp.1 (by linarith)
    ((C.projectedCoordinate_mdifferentiableOn N n).continuousOn.mono hclosed) hper hcomplex
    (hB ▸ B.isOpen) (fun ζ _ _ => C.projectedCoordinate_ne_zero N n ζ)
  rw [←hB] at hgeom
  simpa only [Complex.ofReal_zero,zero_mul,add_zero] using hgeom
end MCWDClassification.PreferredDiscLift.Prop52FullCoordinateData
