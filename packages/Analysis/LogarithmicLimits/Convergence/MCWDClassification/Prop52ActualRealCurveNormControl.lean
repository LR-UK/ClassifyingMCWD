module
public import MCWDClassification.Prop52ActualSymmetricStripQuotients
public import MCWDClassification.Prop52SymmetricStripRadiiExhaustion
public import MCWDClassification.Prop52InverseQuotientUnitCircle
public import MCWDClassification.Prop52ActualHorizontalNegativeWinding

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

/-- The author's ACTUAL real fundamental curve remains uniformly between
physical radii1/2 and2. The estimate is derived from the constructed
symmetric quotient, the checked uniform annular collar and actual winding;
no quantitative plane-boundary normalization is assumed. -/
theorem actual_real_coordinate_norm_bounds
    (B : ActualPrimitiveCoverFamily C N) (hc : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) c)
    (hu : ∀ n a, u n ((P.cover n).projection a) = (c (G n a)).im)
    (hrec : ∀ n x, u n x = u (n+1) (F.map n x))
    (hnon : ¬ ∃ q : ℝ, ∀ x : F.U 0, u 0 x = q)
    (hD : ∀ n a, (D n).leaf ((P.cover n).projection a) =
      (P.cover n).projection '' levelComponent (fun b => (c (G n b)).im) a) :
    ∀ᶠ n in atTop, ∀ s : ℝ,
      (1 : ℝ)/2 < ‖C.projectedCoordinate N n (s : ℂ)‖ ∧
      ‖C.projectedCoordinate N n (s : ℂ)‖ < 2 := by
  obtain ⟨δ,hδ,hquot⟩ := C.exists_actual_symmetric_strip_quotients hc N
  obtain ⟨M,hM,hcollar⟩ := exists_uniform_annular_unit_circle_collar
  have hM1 : 1 < M := lt_trans (by norm_num) hM
  have hrad := prop52_symmetric_strip_radii_exhaust δ hδ C.period C.period_limit
    (hquot.mono (fun _ h => h.1)) M hM1
  filter_upwards [hquot,hrad,B.exists_actual_negative_fundamental_loop hc hu hrec hnon hD,
    C.projectedCoordinate_periods N] with n hn hr hloop hp
  obtain ⟨V,e,hV,hes,het,hcomm,he,hei⟩ := hn.2
  let f : ℂ → ℂ := fun w => (e.symm w : ℂ)
  obtain ⟨hf,hi,himage⟩ := prop52_inverse_plane_quotient_embedding V e hes hei
  have hsub : {w : ℂ | 1/M < ‖w‖ ∧ ‖w‖ < M} ⊆ e.target := by
    intro w hw
    rw [het]
    exact ⟨hr.1.trans hw.1,hw.2.trans hr.2⟩
  have hne : ∀ w : ℂ, 1/M < ‖w‖ → ‖w‖ < M → f w ≠ 0 := by
    intro w _ _
    have hv : (e.symm w : ℂ) ∈ (V : Set ℂ) := (e.symm w).property
    rw [hV] at hv
    obtain ⟨ζ,_,hζ⟩ := hv
    change (e.symm w : ℂ) ≠ 0
    rw [←hζ]
    exact C.projectedCoordinate_ne_zero N n ζ
  obtain ⟨b,hb,heb⟩ := hcomm 0
  have hfb : f 1 = 1 := prop52_inverse_quotient_one V e hes b
    (hb.trans (C.projectedCoordinate_zero N n))
    (by simpa only [Complex.ofReal_zero,translationExp,mul_zero,Complex.exp_zero] using heb)
  obtain ⟨γ,hγ,hw⟩ := hloop
  have hcl : γ 0 = γ 1 := by
    rw [hγ,hγ]
    simp only [Set.Icc.coe_zero,Set.Icc.coe_one,mul_zero,mul_one,Complex.ofReal_zero]
    have hh := (hp.2 0 (C.real_axis_mem_domain n 0)).2
    simpa only [zero_add] using hh.symm
  have hγne : ∀ s, γ s ≠ 0 := by intro s; rw [hγ]; exact C.projectedCoordinate_ne_zero N n _
  have hsep : (0 : ℂ) ∈ TauCeti.filledHull (f '' sphere (0 : ℂ) 1) :=
    prop52_inverse_quotient_unit_circle_separation V e hes (C.period n)
      (C.projectedCoordinate N n) hcomm γ hγ hcl hγne (by rw [hw]; norm_num)
  intro s
  obtain ⟨b,hb,heb⟩ := hcomm s
  have hsphere : translationExp (C.period n) (s : ℂ) ∈ sphere (0 : ℂ) 1 := by
    rw [mem_sphere_zero_iff_norm,norm_translationExp]
    simp
  have hb' : f (translationExp (C.period n) (s : ℂ)) = C.projectedCoordinate N n (s : ℂ) := by
    rw [←heb]
    exact (congrArg Subtype.val (e.left_inv (hes.symm ▸ mem_univ b))).trans hb
  rw [←hb']
  exact hcollar f (hf.mono hsub) (hi.mono hsub) hne hfb hsep _ hsphere
end MCWDClassification.PreferredDiscLift.Prop52FullCoordinateData.ActualPrimitiveCoverFamily
