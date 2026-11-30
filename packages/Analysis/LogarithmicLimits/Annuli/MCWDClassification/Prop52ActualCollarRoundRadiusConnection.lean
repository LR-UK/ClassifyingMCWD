module
public import MCWDClassification.Prop52ActualLowerCollarOrderedCell
public import MCWDClassification.Prop52ActualPlaneImageKernel
public import MCWDClassification.Prop52ActualCollarImageOpenness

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

/-- ANY extracted centred round subannulus of the SAME lower collar bounds
the EXACT manuscript minimum radius from above, with outer radius at most2.
The actual inner Jordan boundary is forced inside its inner-radius disc;
the annulus then extends to1/2 and joins the proved physical1/2-to1 kernel. -/
theorem eventually_lower_collar_round_annulus_bounds_exact_radius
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
      ∀ r s : ℝ, 0 < r → r < s →
      {w : ℂ | r < ‖w‖ ∧ ‖w‖ < s} ⊆ (V : Set ℂ) →
      prop52InnerRadius (N.planeDomain (n+A.cutoff)) ≤ r ∧ s ≤ 2 := by
  let Q : Set ℂ := {w | (1 : ℝ)/2 ≤ ‖w‖ ∧ ‖w‖ ≤ 1}
  have hQ : IsCompact Q := isCompact_closed_radial_band (1/2) 1
  have hQzero : Q ⊆ ({0}ᶜ : Set ℂ) := by
    intro w hw hzero
    have hw0 : w = 0 := mem_singleton_iff.mp hzero
    subst w
    norm_num [Q] at hw
  have hkernel := (tendsto_add_atTop_nat A.cutoff).eventually
    (C.eventually_compact_subset_actual_plane_domains hc u hu D hD N Q hQ hQzero)
  filter_upwards [E.eventually_actual_lower_collar_ordered_cell hc hu hrec hnon hD K hK,
    E.actual_real_coordinate_norm_bounds hc hu hrec hnon hD,hkernel] with n ho hn hk
  intro V hV hfibre r s hr hrs hround
  obtain ⟨h0I,h0O,hIJ,hOJ,hcell⟩ := ho V hV hfibre
  let I := range (fun a : ℝ => C.projectedCoordinate N n
    ((a : ℂ)+((-1+K*C.period n : ℝ) : ℂ)*Complex.I))
  let O := range (fun a : ℝ => C.projectedCoordinate N n (a : ℂ))
  have hObound : ∀ w ∈ O, (1 : ℝ)/2 ≤ ‖w‖ := by
    rintro w ⟨a,rfl⟩
    exact (hn a).1.le
  have hOupper : ∀ w ∈ O, ‖w‖ ≤ 2 := by
    rintro w ⟨a,rfl⟩
    exact (hn a).2.le
  have hext := prop52_round_subannulus_extends_to_outer_inner_radius hIJ hcell h0I h0O
    r s (1/2) hr hrs (by norm_num) hObound hround
  have hVball : (V : Set ℂ) ⊆ ball (0 : ℂ) 2 := by
    intro w hw
    rw [hcell] at hw
    exact prop52_boundedSide_subset_ball_of_curve_norm_le hOJ 2 (by norm_num) hOupper hw.1
  have hVdomain : (V : Set ℂ) ⊆ (N.planeDomain (n+A.cutoff) : Set ℂ) := by
    intro w hw
    rw [hV] at hw
    obtain ⟨ζ,_,rfl⟩ := hw
    exact ⟨C.fullPoint n ζ,C.embedding_fullPoint N n ζ⟩
  have hfullround : {w : ℂ | r < ‖w‖ ∧ ‖w‖ < 1} ⊆ (N.planeDomain (n+A.cutoff) : Set ℂ) := by
    intro w hw
    by_cases hm : ‖w‖ < (1 : ℝ)/2
    · exact hVdomain (hext.2 ⟨hw.1,hm⟩)
    · exact hk ⟨le_of_not_gt hm,hw.2.le⟩
  refine ⟨?_,?_⟩
  · change prop52InnerRadius (range (N.embedding (n+A.cutoff))) ≤ r
    by_cases hr1 : r < 1
    · exact (N.actual_inner_radius_minimum (n+A.cutoff)).2.2 r ⟨hr.le,hr1.le⟩ hfullround
    · exact (N.actual_inner_radius_minimum (n+A.cutoff)).1.2.trans (le_of_not_gt hr1)
  · by_contra hs
    have hs2 : (2 : ℝ) < s := lt_of_not_ge hs
    obtain ⟨ρ,hρlo,hρhi⟩ := exists_between (max_lt_iff.mpr ⟨hrs,hs2⟩)
    have hρr : r < ρ := (le_max_left r 2).trans_lt hρlo
    have hρ2 : (2 : ℝ) < ρ := (le_max_right r 2).trans_lt hρlo
    have hρnorm : ‖(ρ : ℂ)‖ = ρ := by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (hr.trans hρr)]
    have hρV : (ρ : ℂ) ∈ (V : Set ℂ) := hround (by
      rw [mem_ofPred_eq,hρnorm]
      exact ⟨hρr,hρhi⟩)
    have hsmall := mem_ball_zero_iff.mp (hVball hρV)
    rw [hρnorm] at hsmall
    linarith
/-- Direct-set form for the checked extraction endpoint. The actual open
collar is constructed internally; no extra openness/package assumption is
required to bound the EXACT manuscript radius and extracted outer radius. -/
theorem eventually_lower_collar_round_image_bounds_exact_radius
    (E : ActualPrimitiveCoverFamily C N) (hc : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) c)
    (hu : ∀ n a, u n ((P.cover n).projection a) = (c (G n a)).im)
    (hrec : ∀ n x, u n x = u (n+1) (F.map n x))
    (hnon : ¬ ∃ q : ℝ, ∀ x : F.U 0, u 0 x = q)
    (hD : ∀ n a, (D n).leaf ((P.cover n).projection a) =
      (P.cover n).projection '' levelComponent (fun b => (c (G n b)).im) a)
    (K : ℝ) (hK : 1 < K) :
    ∀ᶠ n in atTop,
      (∀ a b : unitDisc,
        ball (C.coordinate n a) (K*C.period n) ⊆ (C.planeChart n).target →
        ball (C.coordinate n b) (K*C.period n) ⊆ (C.planeChart n).target →
        ((P.cover (n+A.cutoff)).projection a = (P.cover (n+A.cutoff)).projection b ↔
          ∃ k : ℤ, C.coordinate n b = C.coordinate n a+((k • C.period n : ℝ) : ℂ))) →
      ∀ r s : ℝ, 0 < r → r < s →
      {w : ℂ | r < ‖w‖ ∧ ‖w‖ < s} ⊆ C.projectedCoordinate N n ''
        {ζ : ℂ | -1+K*C.period n < ζ.im ∧ ζ.im < 0} →
      prop52InnerRadius (N.planeDomain (n+A.cutoff)) ≤ r ∧ s ≤ 2 := by
  filter_upwards [E.eventually_lower_collar_round_annulus_bounds_exact_radius hc hu hrec hnon hD K hK,
    C.translation] with n hn ht
  intro hfibre r s hr hrs hround
  let V : TopologicalSpace.Opens ℂ := ⟨C.projectedCoordinate N n ''
    {ζ : ℂ | -1+K*C.period n < ζ.im ∧ ζ.im < 0},
    C.actual_lower_collar_image_open N n K (lt_trans zero_lt_one hK) ht.1⟩
  exact hn V rfl hfibre r s hr hrs hround
end MCWDClassification.PreferredDiscLift.Prop52FullCoordinateData.ActualPrimitiveCoverFamily
