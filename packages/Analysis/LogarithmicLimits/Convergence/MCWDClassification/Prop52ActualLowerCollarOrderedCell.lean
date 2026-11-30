module
public import MCWDClassification.Prop52ActualLowerCollarBoundaryGeometry
public import MCWDClassification.Prop52ActualHorizontalBoundedSide
public import MCWDClassification.Prop52ActualLowerCollarSmallPoint
public import MCWDClassification.Prop52JordanCollarRadialExtension
public import MCWDClassification.Prop52ActualRealCurveNormControl

@[expose] public section
open Set Function Filter Metric AreaDeficit.Surfaces
open scoped Topology Manifold
noncomputable section
namespace MCWDClassification.PreferredDiscLift.Prop52FullCoordinateData.ActualPrimitiveCoverFamily
variable {F : HyperbolicSystem} {z : F.U 0} {P : PreferredDiscLift F z}
    {G : ℕ → unitDisc → unitDisc} {H : ClosedSubgroup DiscAut}
    {c : C(unitDisc, ℂ)} {A : AnnularCoordinateData P G H c}
    {u : ∀ n, C(F.U n, ℝ)} {D : ∀ n, SingularAnalyticFoliation (F.U n)}
    {C : Prop52FullCoordinateData A} {N : Prop52NormalizedPlaneData F z u D}

/-- The SAME actual lower collar is precisely the region INSIDE the real
fundamental curve and OUTSIDE its lower horizontal boundary. Winding gives
bounded sides, and the derived physical small point selects this order. -/
theorem eventually_actual_lower_collar_ordered_cell
    (E : ActualPrimitiveCoverFamily C N) (hc : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) c)
    (hu : ∀ n a, u n ((P.cover n).projection a) = (c (G n a)).im)
    (hrec : ∀ n x, u n x = u (n+1) (F.map n x))
    (hnon : ¬ ∃ q : ℝ, ∀ x : F.U 0, u 0 x = q)
    (hD : ∀ n a, (D n).leaf ((P.cover n).projection a) =
      (P.cover n).projection '' levelComponent (fun b => (c (G n b)).im) a)
    (K : ℝ) (hK : 1 < K) :
    ∀ᶠ n in atTop, ∀ V : TopologicalSpace.Opens ℂ,
      (V : Set ℂ) = C.projectedCoordinate N n ''
        {ζ : ℂ | -1+K*C.period n < ζ.im ∧ ζ.im < 0} →
      (∀ a b : unitDisc,
        ball (C.coordinate n a) (K*C.period n) ⊆ (C.planeChart n).target →
        ball (C.coordinate n b) (K*C.period n) ⊆ (C.planeChart n).target →
        ((P.cover (n+A.cutoff)).projection a = (P.cover (n+A.cutoff)).projection b ↔
          ∃ k : ℤ, C.coordinate n b = C.coordinate n a+((k • C.period n : ℝ) : ℂ))) →
      let I := range (fun s : ℝ => C.projectedCoordinate N n
        ((s : ℂ)+((-1+K*C.period n : ℝ) : ℂ)*Complex.I))
      let O := range (fun s : ℝ => C.projectedCoordinate N n (s : ℂ))
      (0 : ℂ) ∈ prop52BoundedSide I ∧ (0 : ℂ) ∈ prop52BoundedSide O ∧
      TauCeti.IsJordanCurve I ∧ TauCeti.IsJordanCurve O ∧
      (V : Set ℂ) = prop52BoundedSide O \ TauCeti.filledHull I := by
  filter_upwards [C.eventually_actual_lower_collar_boundary_geometry hc N K hK,
    E.eventually_horizontal_image_zero_boundedSide hc hu hrec hnon hD,
    E.actual_real_coordinate_norm_bounds hc hu hrec hnon hD,
    E.eventually_lower_collar_has_small_point hc hu hrec hnon hD K (1/2) (by norm_num)]
    with n hg hz hn hs
  intro V hV hfibre
  obtain ⟨hVc,hVk,hfront,hIJ,hOJ,hdis,h0⟩ := hg.2.2 V hV hfibre
  let I := range (fun s : ℝ => C.projectedCoordinate N n
    ((s : ℂ)+((-1+K*C.period n : ℝ) : ℂ)*Complex.I))
  let O := range (fun s : ℝ => C.projectedCoordinate N n (s : ℂ))
  have hρ : 0 < K*C.period n := mul_pos (lt_trans zero_lt_one hK) hg.1
  have hlow : (((-1+K*C.period n : ℝ) : ℂ)*Complex.I) ∈ (C.planeChart n).target := by
    rw [planeChart_target]
    rcases C.image n with hh | ⟨b,hb,hh⟩
    · rw [hh]
      simpa using (show (-1 : ℝ) < -1+K*C.period n by linarith)
    · rw [hh]
      have ha : (-1 : ℝ) < -1+K*C.period n := by linarith
      have hb' : -1+K*C.period n < b := by linarith [hg.2.1]
      simpa using And.intro ha hb'
  have h0I : (0 : ℂ) ∈ prop52BoundedSide I := by
    simpa only [I,add_comm] using hz _ hlow
  have h0O : (0 : ℂ) ∈ prop52BoundedSide O := by
    simpa only [O,zero_add] using hz 0 (C.real_axis_mem_domain n 0)
  obtain ⟨_,_,hcell⟩ := prop52_two_complex_jordan_boundaries_ordered_cell V.isOpen hVc hVk
    hIJ hOJ hdis hfront h0 h0I.1 h0O.1
  have hObound : ∀ w ∈ O, (1 : ℝ)/2 ≤ ‖w‖ := by
    rintro w ⟨s,rfl⟩
    exact (hn s).1.le
  have hsmall : ∃ w ∈ (V : Set ℂ), ‖w‖ < (1 : ℝ)/2 := by
    simpa only [←hV] using hs
  have horder := prop52_jordan_collar_order_of_small_point (1/2) (by norm_num)
    h0O hObound hcell.symm hsmall
  exact ⟨h0I,h0O,hIJ,hOJ,horder⟩
end MCWDClassification.PreferredDiscLift.Prop52FullCoordinateData.ActualPrimitiveCoverFamily
