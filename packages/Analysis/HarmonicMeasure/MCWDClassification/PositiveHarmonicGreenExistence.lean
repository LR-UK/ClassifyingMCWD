module
/- The two-circle Green-family bound is adapted from RiemannDynamics,
Uniformization/Perron/BipolarGreen/Pieces.lean.
Copyright (c) 2026 Will (Ziang) Li. Apache 2.0 license. -/
public import MCWDClassification.ExteriorPerronStrictBound

@[expose] public section
open Metric InnerProductSpace MeasureTheory Topology Filter TopologicalSpace
open scoped Real Manifold ContDiff
namespace MCWDClassification
open RiemannDynamics

/-- A positive nonconstant harmonic function supplies a Green function at
 every pole. The proof reuses the two-circle Perron estimate from Riemann
 Dynamics, with the strict exterior bound supplied by the harmonic function. -/
theorem hasGreenFunction_of_positive_nonconstant_harmonic
    {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    [T2Space M] [ConnectedSpace M] [IsManifold 𝓘(ℂ) ω M]
    (h : M → ℝ) (hh : MHarmonicOn h Set.univ)
    (hpos : ∀ x, 0 < h x) (hn : ∃ x y, h x ≠ h y)
    (p₀ : M) : HasGreenFunction p₀ := by
  classical
  let : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace ℂ M
  have maxPrin := surface_subharmonic_compact_maximum (M := M)
  -- ## Generic helpers
  -- Transfer of plane subharmonicity along a pointwise equality on a subdomain.
  have transfer : ∀ (F G : ℂ → ℝ) (U W : Set ℂ), SubharmonicOn F U → W ⊆ U →
      Set.EqOn F G W → SubharmonicOn G W := by
    intro F G U W hF hWU hFG
    refine ⟨(hF.1.mono hWU).congr hFG.symm, ?_⟩
    intro a ha ρ hρ hb
    have h1 : G a = F a := (hFG ha).symm
    have h2 : Real.circleAverage F a ρ = Real.circleAverage G a ρ := by
      apply Real.circleAverage_congr_sphere
      intro z hz
      rw [abs_of_pos hρ] at hz
      exact hFG (hb (sphere_subset_closedBall hz))
    rw [h1, ← h2]
    exact hF.2 a (hWU ha) ρ hρ (hb.trans hWU)
  -- Restriction of plane subharmonicity.
  have subMono : ∀ (F : ℂ → ℝ) (U W : Set ℂ), SubharmonicOn F U → W ⊆ U →
      SubharmonicOn F W :=
    fun F U W hF hWU ↦
      ⟨hF.1.mono hWU, fun c hc ρ hρ hball ↦ hF.2 c (hWU hc) ρ hρ (hball.trans hWU)⟩
  -- Chart images as intersections with preimages, on the piece and on the base.
  have himgN : ∀ (e : OpenPartialHomeomorph M ℂ) (s : Set ℂ), s ⊆ e.target →
      e.symm '' s = e.source ∩ e ⁻¹' s := by
    intro e s hs
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      refine ⟨e.map_target (hs hz), ?_⟩
      rw [Set.mem_preimage, e.right_inv (hs hz)]
      exact hz
    · rintro ⟨hy, hy2⟩
      exact ⟨e y, hy2, e.left_inv hy⟩
  -- Subharmonicity at a point transfers along local equality.
  have msubCongr : ∀ (f g : M → ℝ) (y : M), MSubharmonicAt f y →
      (∀ᶠ z in 𝓝 y, f z = g z) → MSubharmonicAt g y := by
    intro f g y hf hev
    obtain ⟨r, hr, hrsub, hsh⟩ := hf
    have hyy : (chartAt ℂ y).symm (chartAt ℂ y y) = y :=
      (chartAt ℂ y).left_inv (mem_chart_source ℂ y)
    have hcont : ContinuousAt (chartAt ℂ y).symm (chartAt ℂ y y) :=
      (chartAt ℂ y).continuousAt_symm (mem_chart_target ℂ y)
    have hev2 : ∀ᶠ w in 𝓝 (chartAt ℂ y y),
        f ((chartAt ℂ y).symm w) = g ((chartAt ℂ y).symm w) :=
      hcont.eventually (p := fun z ↦ f z = g z) (by rw [hyy]; exact hev)
    obtain ⟨r2, hr2, hball2⟩ := Metric.eventually_nhds_iff_ball.mp hev2
    refine ⟨min r r2, lt_min hr hr2, (ball_subset_ball (min_le_left _ _)).trans hrsub, ?_⟩
    exact transfer _ _ _ _ hsh (ball_subset_ball (min_le_left _ _))
      (fun w hw ↦ hball2 w (ball_subset_ball (min_le_right _ _) hw))
  -- Positive scaling preserves subharmonicity at a point.
  have msubSmul : ∀ (f : M → ℝ) (a : ℝ), 0 ≤ a → ∀ y : M,
      MSubharmonicAt f y → MSubharmonicAt (fun z ↦ a * f z) y := by
    intro f a ha y hf
    obtain ⟨r, hr, hrsub, hsh⟩ := hf
    refine ⟨r, hr, hrsub, ?_⟩
    refine ⟨continuousOn_const.mul hsh.1, ?_⟩
    intro c hc ρ hρ hcb
    have hsph : sphere c ρ ⊆ ball (chartAt ℂ y y) r :=
      sphere_subset_closedBall.trans hcb
    have hci : CircleIntegrable (f ∘ (chartAt ℂ y).symm) c ρ :=
      (hsh.1.mono hsph).circleIntegrable hρ.le
    have h1 := hsh.2 c hc ρ hρ hcb
    have h2 : Real.circleAverage (fun w ↦ a * (f ∘ (chartAt ℂ y).symm) w) c ρ
        = a * Real.circleAverage (f ∘ (chartAt ℂ y).symm) c ρ := by
      have := Real.circleAverage_fun_smul (a := a) (f := f ∘ (chartAt ℂ y).symm)
        (c := c) (R := ρ)
      simpa [smul_eq_mul] using this
    calc a * f ((chartAt ℂ y).symm c)
        ≤ a * Real.circleAverage (f ∘ (chartAt ℂ y).symm) c ρ :=
          mul_le_mul_of_nonneg_left h1 ha
      _ = Real.circleAverage ((fun z ↦ a * f z) ∘ (chartAt ℂ y).symm) c ρ := by
          rw [← h2]; rfl
  -- Affine images of harmonic functions are harmonic.
  have mharmAffine : ∀ (g : M → ℝ) (x : M) (a c : ℝ), MHarmonicAt g x →
      MHarmonicAt (fun y ↦ a * g y + c) x := by
    intro g x a c hg
    have h1 : HarmonicAt (g ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) := hg
    have h2 := (h1.const_smul (c := a)).add (harmonicAt_const c)
    have heq2 : (a • (g ∘ (chartAt ℂ x).symm) + fun _ ↦ c) =
        (fun y ↦ a * g y + c) ∘ (chartAt ℂ x).symm := by
      funext w
      simp [smul_eq_mul]
    rw [heq2] at h2
    exact h2
  -- ## The pole chart and its two circles
  set eN : OpenPartialHomeomorph M ℂ := chartAt ℂ p₀ with heN
  set z₀ : ℂ := eN p₀ with hz₀
  have hp₀src : p₀ ∈ eN.source := by rw [heN]; exact mem_chart_source ℂ p₀
  have heNatlas : eN ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω M := by
    rw [heN]; exact IsManifold.chart_mem_maximalAtlas p₀
  have hz₀tgt : z₀ ∈ eN.target := by rw [hz₀]; exact eN.map_source hp₀src
  have hsymz₀ : eN.symm z₀ = p₀ := by rw [hz₀]; exact eN.left_inv hp₀src
  obtain ⟨R, hR, hRtgt⟩ := nhds_basis_closedBall.mem_iff.1
    (eN.open_target.mem_nhds hz₀tgt)
  have hR2tgt : closedBall (chartAt ℂ p₀ p₀) (R / 2) ⊆ (chartAt ℂ p₀).target := by
    rw [← heN, ← hz₀]
    exact (closedBall_subset_closedBall (by linarith)).trans hRtgt
  -- ## The inner coordinate disk and its complementary region
  set Dp : CoordDisk M := ⟨p₀, R / 2, by positivity, hR2tgt⟩ with hDp
  have hDpcar : Dp.closedCarrier = eN.symm '' closedBall z₀ (R / 2) := by
    rw [hDp]
    simp only [CoordDisk.closedCarrier]
    rw [← heN, ← hz₀]
  set Wset : Set M := (Dp.compl : Set M) with hWset
  have hWdef : Wset = Dp.closedCarrierᶜ := rfl
  have hWopen : IsOpen Wset := Dp.isCompact_closedCarrier.isClosed.isOpen_compl
  have hWconn : IsConnected Wset := isConnected_coordDisk_compl Dp
  have hp₀car : p₀ ∈ Dp.closedCarrier := by
    rw [hDpcar]
    exact ⟨z₀, mem_closedBall_self (by positivity), hsymz₀⟩
  have hp₀W : p₀ ∉ Wset := by
    rw [hWdef]
    exact fun hc ↦ hc hp₀car
  have hWne : Wset ≠ Set.univ := by
    intro hcon
    apply hp₀W
    rw [hcon]
    trivial
  -- Points of the closed carrier read into the chart.
  have hcarmem : ∀ y ∈ Dp.closedCarrier, y ∈ eN.source ∧ dist (eN y) z₀ ≤ R / 2 := by
    intro y hy
    rw [hDpcar] at hy
    obtain ⟨w, hw, rfl⟩ := hy
    have hwt : w ∈ eN.target := hRtgt (closedBall_subset_closedBall (by linarith) hw)
    refine ⟨eN.map_target hwt, ?_⟩
    rw [eN.right_inv hwt]
    exact mem_closedBall.1 hw
  have hWmem : ∀ y : M, y ∈ eN.source → R / 2 < dist (eN y) z₀ → y ∈ Wset := by
    intro y hys hyd
    rw [hWdef]
    intro hy
    exact absurd (hcarmem y hy).2 (not_le.2 hyd)
  -- Detecting the pole through the chart.
  have hnep : ∀ y : M, y ∈ eN.source → eN y ≠ z₀ → y ≠ p₀ := by
    intro y hys hyne hcon
    rw [hcon] at hyne
    exact hyne hz₀.symm
  -- The piece is punctured at the pole away from the pole.
  have hWsub : Wset ⊆ ({p₀}ᶜ : Set M) := by
    intro y hy
    rw [Set.mem_compl_singleton_iff]
    intro hcon
    rw [hcon] at hy
    exact hp₀W hy
  -- The circles of radii `R/2` and `R`.
  set Γin : Set M := eN.symm '' sphere z₀ (R / 2) with hΓin
  set Γout : Set M := eN.symm '' sphere z₀ R with hΓout
  have hsphtgt : ∀ r' : ℝ, r' ≤ R → sphere z₀ r' ⊆ eN.target := fun r' hr' ↦
    sphere_subset_closedBall.trans ((closedBall_subset_closedBall hr').trans hRtgt)
  have hΓincomp : IsCompact Γin :=
    (isCompact_sphere z₀ (R / 2)).image_of_continuousOn
      (eN.continuousOn_symm.mono (hsphtgt _ (by linarith)))
  have hΓoutcomp : IsCompact Γout :=
    (isCompact_sphere z₀ R).image_of_continuousOn
      (eN.continuousOn_symm.mono (hsphtgt _ le_rfl))
  have hΓinne : Γin.Nonempty :=
    (NormedSpace.sphere_nonempty.2 (by positivity)).image _
  have hΓoutne : Γout.Nonempty :=
    (NormedSpace.sphere_nonempty.2 hR.le).image _
  have hΓmem : ∀ r' : ℝ, r' ≤ R → ∀ y : M, y ∈ eN.source →
      dist (eN y) z₀ = r' → y ∈ eN.symm '' sphere z₀ r' := by
    intro r' hr' y hys hyd
    exact ⟨eN y, by rwa [mem_sphere], eN.left_inv hys⟩
  have hΓprop : ∀ r' : ℝ, 0 < r' → r' ≤ R → ∀ y ∈ eN.symm '' sphere z₀ r',
      y ∈ eN.source ∧ dist (eN y) z₀ = r' ∧ y ≠ p₀ := by
    intro r' hr'pos hr' y hy
    obtain ⟨w, hw, rfl⟩ := hy
    have hwt : w ∈ eN.target := hsphtgt r' hr' hw
    have h1 : eN (eN.symm w) = w := eN.right_inv hwt
    have h2 : dist (eN (eN.symm w)) z₀ = r' := by rw [h1]; exact mem_sphere.1 hw
    have h3 : eN (eN.symm w) ≠ z₀ := by
      intro hcon
      rw [hcon, dist_self] at h2
      exact hr'pos.ne h2
    exact ⟨eN.map_target hwt, h2, hnep _ (eN.map_target hwt) h3⟩
  have hΓinW : Γin ⊆ ({p₀}ᶜ : Set M) := by
    intro y hy
    exact Set.mem_compl_singleton_iff.2 (hΓprop (R / 2) (by positivity) (by linarith) y hy).2.2
  have hΓoutW : Γout ⊆ Wset := by
    intro y hy
    obtain ⟨hys, hyd, -⟩ := hΓprop R hR le_rfl y hy
    exact hWmem y hys (by rw [hyd]; linarith)
  -- The witness point on the inner circle.
  set x₀ : M := eN.symm (z₀ + ((R / 2 : ℝ) : ℂ)) with hx₀def
  have hwsph : z₀ + ((R / 2 : ℝ) : ℂ) ∈ sphere z₀ (R / 2) := by
    rw [mem_sphere, dist_eq_norm, add_sub_cancel_left, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
  have hx₀Γin : x₀ ∈ Γin := ⟨z₀ + ((R / 2 : ℝ) : ℂ), hwsph, rfl⟩
  have hx₀ne : x₀ ≠ p₀ := (hΓprop (R / 2) (by positivity) (by linarith) x₀ hx₀Γin).2.2
  -- ## The harmonic-measure family and its envelope
  set Fam : Set (M → ℝ) := {u | MSubharmonicOn u Wset ∧ (∀ y ∈ Wset, u y ≤ 1)
      ∧
    ∃ K : Set M, IsCompact K ∧ ∀ y ∈ Wset, y ∉ K → u y = 0} with hFam
  have h0Fam : (fun _ : M ↦ (0 : ℝ)) ∈ Fam := by
    refine ⟨fun y _ ↦ ?_, fun y _ ↦ by norm_num, ∅, isCompact_empty, fun y _ _ ↦ rfl⟩
    exact (mharmonicAt_const (a := (0 : ℝ))).msubharmonicAt
  set omeg : M → ℝ := fun y ↦ sSup ((fun u ↦ u y) '' Fam) with homeg
  have hFamne : ∀ y : M, ((fun u ↦ u y) '' Fam).Nonempty :=
    fun y ↦ ⟨0, (fun _ : M ↦ (0 : ℝ)), h0Fam, rfl⟩
  have hFamBdd : ∀ y ∈ Wset, BddAbove ((fun u ↦ u y) '' Fam) := by
    intro y hy
    refine ⟨1, ?_⟩
    rintro b ⟨u, hu, rfl⟩
    exact hu.2.1 y hy
  have homegle1 : ∀ y ∈ Wset, omeg y ≤ 1 := by
    intro y hy
    refine csSup_le (hFamne y) ?_
    rintro b ⟨u, hu, rfl⟩
    exact hu.2.1 y hy
  have homegge : ∀ y ∈ Wset, ∀ u ∈ Fam, u y ≤ omeg y :=
    fun y hy u hu ↦ le_csSup (hFamBdd y hy) ⟨u, hu, rfl⟩
  have homegge0 : ∀ y ∈ Wset, 0 ≤ omeg y :=
    fun y hy ↦ homegge y hy _ h0Fam
  have homegHarm : MHarmonicOn omeg Wset :=
    (compactSupportPerronEnvelope_harmonic Wset hWopen).1
  have homeglt1 : ∀ y ∈ Wset, omeg y < 1 :=
    coordDisk_perronEnvelope_lt_one h hh hpos hn Dp
  -- The maximum of the envelope over the outer circle.
  have homegcont : ContinuousOn omeg Γout :=
    fun y hy ↦ ((homegHarm y (hΓoutW hy)).continuousAt).continuousWithinAt
  obtain ⟨ystar, hystar, hystarmax⟩ := hΓoutcomp.exists_isMaxOn hΓoutne homegcont
  set tstar : ℝ := omeg ystar with htstar
  have htstarlt : tstar < 1 := homeglt1 ystar (hΓoutW hystar)
  set dlt : ℝ := 1 - tstar with hdlt
  have hdltpos : 0 < dlt := by rw [hdlt]; linarith
  -- ## The uniform bound on the Green family
  refine ⟨x₀, hx₀ne, ⟨max (Real.log 2 / dlt) 0, ?_⟩⟩
  rintro b ⟨v, hv, rfl⟩
  obtain ⟨hvsub, hvcont, ⟨Kv, hKvcomp, -, hKvzero⟩, Cv, hCv⟩ := hv
  -- The maxima of the candidate over the two circles.
  obtain ⟨xin, hxin, hxinmax⟩ := hΓincomp.exists_isMaxOn hΓinne
    (hvcont.mono hΓinW)
  obtain ⟨xout, hxout, hxoutmax⟩ := hΓoutcomp.exists_isMaxOn hΓoutne
    (hvcont.mono (hΓoutW.trans hWsub))
  set m : ℝ := v xin with hm
  set Mo : ℝ := v xout with hMo
  -- Continuity of the candidate at points away from the pole.
  have hvCA : ∀ y : M, y ≠ p₀ → ContinuousAt v y := by
    intro y hy
    exact hvcont.continuousAt
      (isOpen_compl_singleton.mem_nhds (Set.mem_compl_singleton_iff.2 hy))
  -- ### Interior bound: `v ≤ max m 0` on the region
  have hIntB : ∀ y ∈ Wset, v y ≤ max m 0 := by
    apply maxPrin Wset v (max m 0) Kv hWopen hWne (fun y hy ↦ hvsub y (hWsub hy))
      hKvcomp
    · intro y hy hyK
      rw [hKvzero y hyK]
      exact le_max_right _ _
    · rintro y ⟨hycl, hyW⟩
      have hyD : y ∈ Dp.closedCarrier := not_not.1 (fun h ↦ hyW h)
      obtain ⟨hysrc, hyd⟩ := hcarmem y hyD
      have hydeq : dist (eN y) z₀ = R / 2 := by
        rcases lt_or_eq_of_le hyd with h | h
        · exfalso
          have hBopen : IsOpen (eN.source ∩ eN ⁻¹' ball z₀ (R / 2)) :=
            eN.continuousOn.isOpen_inter_preimage eN.open_source isOpen_ball
          have hBsubD : eN.source ∩ eN ⁻¹' ball z₀ (R / 2) ⊆ Dp.closedCarrier := by
            rw [hDpcar, himgN eN _ ((closedBall_subset_closedBall (by linarith)).trans
              hRtgt)]
            exact Set.inter_subset_inter (subset_refl _)
              (Set.preimage_mono ball_subset_closedBall)
          have hyint : y ∈ interior Dp.closedCarrier :=
            interior_maximal hBsubD hBopen ⟨hysrc, h⟩
          rw [hWdef, closure_compl] at hycl
          exact hycl hyint
        · exact h
      have hyΓ : y ∈ Γin := hΓmem (R / 2) (by linarith) y hysrc hydeq
      have hyne : y ≠ p₀ := (hΓprop (R / 2) (by positivity) (by linarith) y hyΓ).2.2
      exact ⟨hvCA y hyne, le_trans (hxinmax hyΓ) (le_max_left _ _)⟩
  -- ### Growth estimate: `v ≤ Mo + log 2` on the inner circle
  -- The pole bound holds on a small chart ball.
  obtain ⟨Nv, hNvnhds, hNv⟩ := (eventually_nhdsWithin_iff.mp hCv).exists_mem
  have hprev : eN.target ∩ eN.symm ⁻¹' Nv ∈ 𝓝 z₀ := by
    have h1 : ContinuousAt eN.symm z₀ := eN.continuousAt_symm hz₀tgt
    have h3 : eN.symm ⁻¹' Nv ∈ 𝓝 z₀ := h1.preimage_mem_nhds (hsymz₀ ▸ hNvnhds)
    exact Filter.inter_mem (eN.open_target.mem_nhds hz₀tgt) h3
  obtain ⟨σ₀, hσ₀pos, hσ₀sub⟩ := nhds_basis_closedBall.mem_iff.1 hprev
  have hCbound : ∀ y : M, y ∈ eN.source → eN y ∈ closedBall z₀ σ₀ → y ≠
      p₀ →
      v y + Real.log (dist (eN y) z₀) ≤ Cv := by
    intro y hys hyball hyne
    have h3 : eN y ∈ eN.symm ⁻¹' Nv := (hσ₀sub hyball).2
    have h4 : y ∈ Nv := by rwa [Set.mem_preimage, eN.left_inv hys] at h3
    have h5 := hNv y h4 (Set.mem_compl_singleton_iff.mpr hyne)
    have h6 : ‖poleCoord p₀ y‖ = dist (eN y) z₀ := by
      simp only [poleCoord, ← heN, ← hz₀, dist_eq_norm]
    rwa [h6] at h5
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos one_lt_two
  have hGrow : ∀ y ∈ Γin, v y ≤ Mo + Real.log 2 := by
    intro y hyΓ
    obtain ⟨hysrc, hydist, hyne⟩ := hΓprop (R / 2) (by positivity) (by linarith) y hyΓ
    refine le_of_forall_pos_le_add ?_
    intro ε' hε'
    set ε : ℝ := ε' / Real.log 2 with hε
    have hεpos : 0 < ε := div_pos hε' hlog2
    have hεlog : ε * Real.log 2 = ε' := by
      rw [hε]
      exact div_mul_cancel₀ ε' hlog2.ne'
    -- choice of the excision radius
    set Q : ℝ := (Mo - Cv + (1 + ε) * Real.log R) / ε with hQ
    set σ : ℝ := min (min σ₀ (R / 4)) (Real.exp Q) with hσ
    have hσpos : 0 < σ := lt_min (lt_min hσ₀pos (by positivity)) (Real.exp_pos Q)
    have hσσ₀ : σ ≤ σ₀ := le_trans (min_le_left _ _) (min_le_left _ _)
    have hσR4 : σ ≤ R / 4 := le_trans (min_le_left _ _) (min_le_right _ _)
    have hσQ : Real.log σ ≤ Q := by
      calc Real.log σ ≤ Real.log (Real.exp Q) :=
            Real.log_le_log hσpos (min_le_right _ _)
        _ = Q := Real.log_exp Q
    have hεQ : ε * Q = Mo - Cv + (1 + ε) * Real.log R := by
      rw [hQ, mul_comm]
      exact div_mul_cancel₀ _ hεpos.ne'
    -- the annulus region and the competitor
    set Ωσ : Set M := eN.symm '' (ball z₀ R \ closedBall z₀ σ) with hΩσ
    have hΩσsub : ball z₀ R \ closedBall z₀ σ ⊆ eN.target :=
      (Set.sdiff_subset.trans ball_subset_closedBall).trans hRtgt
    have hΩσopen : IsOpen Ωσ := by
      rw [hΩσ, himgN eN _ hΩσsub]
      exact eN.continuousOn.isOpen_inter_preimage eN.open_source
        (isOpen_ball.sdiff isClosed_closedBall)
    have hΩσmem : ∀ z ∈ Ωσ, z ∈ eN.source ∧ σ < dist (eN z) z₀ ∧ dist (eN z) z₀ <
        R := by
      intro z hz
      rw [hΩσ, himgN eN _ hΩσsub] at hz
      obtain ⟨hz1, hz2⟩ := hz
      rw [Set.mem_preimage, Set.mem_sdiff, mem_ball, mem_closedBall] at hz2
      exact ⟨hz1, not_le.1 hz2.2, hz2.1⟩
    have hΩσmem' : ∀ z : M, z ∈ eN.source → σ < dist (eN z) z₀ →
        dist (eN z) z₀ < R → z ∈ Ωσ := by
      intro z hz1 hz2 hz3
      rw [hΩσ, himgN eN _ hΩσsub]
      refine ⟨hz1, ?_⟩
      rw [Set.mem_preimage, Set.mem_sdiff, mem_ball, mem_closedBall]
      exact ⟨hz3, not_le.2 hz2⟩
    have hp₀Ωσ : p₀ ∉ Ωσ := by
      intro hcon
      obtain ⟨-, h2, -⟩ := hΩσmem p₀ hcon
      rw [← hz₀, dist_self] at h2
      exact absurd h2 (not_lt.2 hσpos.le)
    have hΩσne : Ωσ ≠ Set.univ := by
      intro hcon
      apply hp₀Ωσ
      rw [hcon]
      trivial
    set Kσ : Set M := eN.symm '' (closedBall z₀ R \ ball z₀ σ) with hKσ
    have hKσcomp : IsCompact Kσ :=
      ((isCompact_closedBall z₀ R).diff isOpen_ball).image_of_continuousOn
        (eN.continuousOn_symm.mono (Set.sdiff_subset.trans hRtgt))
    have hΩσKσ : Ωσ ⊆ Kσ :=
      Set.image_mono (fun w hw ↦ ⟨ball_subset_closedBall hw.1,
        fun h ↦ hw.2 (ball_subset_closedBall h)⟩)
    -- harmonicity of the logarithmic barrier at annulus points
    have hbharmN : ∀ z : M, z ∈ eN.source → eN z ≠ z₀ →
        MHarmonicAt (fun q ↦ Real.log (dist (eN q) z₀)) z := by
      intro z hzs hzne
      have h1 : MHarmonicAt (fun q ↦ Real.log (dist (eN q) z₀)) z ↔
          HarmonicAt ((fun q ↦ Real.log (dist (eN q) z₀)) ∘ eN.symm) (eN z) :=
        mharmonicAt_iff_of_mem_maximalAtlas heNatlas hzs
      rw [h1]
      have hharm : HarmonicAt (fun w : ℂ ↦ Real.log ‖w - z₀‖) (eN z) := by
        apply AnalyticAt.harmonicAt_log_norm (f := fun w : ℂ ↦ w - z₀)
        · exact analyticAt_id.sub analyticAt_const
        · exact sub_ne_zero.2 hzne
      have heqv : (fun w : ℂ ↦ Real.log ‖w - z₀‖) =ᶠ[𝓝 (eN z)]
          ((fun q ↦ Real.log (dist (eN q) z₀)) ∘ eN.symm) := by
        filter_upwards [eN.open_target.mem_nhds (eN.map_source hzs)] with w hw
        simp only [Function.comp_apply, eN.right_inv hw, dist_eq_norm]
      exact (harmonicAt_congr_nhds heqv).1 hharm
    -- continuity of the logarithmic barrier
    have hbcont : ∀ z : M, z ∈ eN.source → eN z ≠ z₀ →
        ContinuousAt (fun q ↦ Real.log (dist (eN q) z₀)) z := by
      intro z hzs hzne
      have h2 : ContinuousAt eN z := eN.continuousAt hzs
      have h3 : dist (eN z) z₀ ≠ 0 := (dist_pos.2 hzne).ne'
      exact ((h2.dist continuousAt_const).log h3)
    -- the competitor and its subharmonicity
    set Wf : M → ℝ :=
      fun q ↦ v q + (1 + ε) * (Real.log (dist (eN q) z₀) - Real.log R) with hWf
    have hWfsub : MSubharmonicOn Wf Ωσ := by
      intro z hz
      obtain ⟨hz1, hz2, hz3⟩ := hΩσmem z hz
      have hzne : eN z ≠ z₀ := by
        intro hcon
        rw [hcon, dist_self] at hz2
        exact absurd hz2 (not_lt.2 hσpos.le)
      have hznep : z ≠ p₀ := hnep z hz1 hzne
      have hu : MHarmonicAt
          (fun q ↦ (-(1 + ε)) * Real.log (dist (eN q) z₀) + (1 + ε) * Real.log R) z :=
        mharmAffine _ z _ _ (hbharmN z hz1 hzne)
      have h7 := (hvsub z (Set.mem_compl_singleton_iff.mpr hznep)).sub_mharmonicAt hu
      convert h7 using 2
      rw [hWf]
      simp only
      ring
    -- boundary control
    have hWfbd : ∀ z ∈ closure Ωσ \ Ωσ, ContinuousAt Wf z ∧ Wf z ≤ Mo := by
      rintro z ⟨hzcl, hzΩ⟩
      have hzK : z ∈ Kσ := (hKσcomp.isClosed.closure_subset_iff.2 hΩσKσ) hzcl
      obtain ⟨w, ⟨hw1, hw2⟩, hwz⟩ := hzK
      have hwt : w ∈ eN.target := hRtgt hw1
      have hzsrc : z ∈ eN.source := hwz ▸ eN.map_target hwt
      have hzval : eN z = w := by rw [← hwz, eN.right_inv hwt]
      have hzd1 : σ ≤ dist (eN z) z₀ := by
        rw [hzval]
        exact not_lt.1 (fun h ↦ hw2 (mem_ball.2 h))
      have hzd2 : dist (eN z) z₀ ≤ R := by rw [hzval]; exact mem_closedBall.1 hw1
      have hzne : eN z ≠ z₀ := by
        intro hcon
        rw [hcon, dist_self] at hzd1
        exact absurd hzd1 (not_le.2 hσpos)
      have hznep : z ≠ p₀ := hnep z hzsrc hzne
      have hcont : ContinuousAt Wf z := by
        rw [hWf]
        exact (hvCA z hznep).add
          (continuousAt_const.mul ((hbcont z hzsrc hzne).sub continuousAt_const))
      refine ⟨hcont, ?_⟩
      have hdisj : dist (eN z) z₀ = σ ∨ dist (eN z) z₀ = R := by
        rcases lt_or_eq_of_le hzd1 with h1 | h1
        · rcases lt_or_eq_of_le hzd2 with h2 | h2
          · exact absurd (hΩσmem' z hzsrc h1 h2) hzΩ
          · exact Or.inr h2
        · exact Or.inl h1.symm
      rcases hdisj with hzd | hzd
      · -- inner circle: the pole bound beats the barrier
        have hσball : eN z ∈ closedBall z₀ σ₀ := by
          rw [mem_closedBall, hzd]
          exact hσσ₀
        have hvz : v z + Real.log σ ≤ Cv := by
          have := hCbound z hzsrc hσball hznep
          rwa [hzd] at this
        rw [hWf]
        simp only
        rw [hzd]
        have h8 : ε * Real.log σ ≤ ε * Q := mul_le_mul_of_nonneg_left hσQ hεpos.le
        rw [hεQ] at h8
        nlinarith only [hvz, h8]
      · -- outer circle: bounded by the outer maximum
        have hzΓ : z ∈ Γout := hΓmem R le_rfl z hzsrc hzd
        rw [hWf]
        simp only
        rw [hzd, sub_self, mul_zero, add_zero]
        exact hxoutmax hzΓ
    have hWfle : ∀ z ∈ Ωσ, Wf z ≤ Mo := by
      apply maxPrin Ωσ Wf Mo Kσ hΩσopen hΩσne hWfsub hKσcomp ?_ hWfbd
      intro z hz hzK
      exact absurd (hΩσKσ hz) hzK
    -- evaluate at the inner circle
    have hyΩσ : y ∈ Ωσ := by
      apply hΩσmem' y hysrc
      · rw [hydist]; linarith
      · rw [hydist]; linarith
    have h9 := hWfle y hyΩσ
    rw [hWf] at h9
    simp only at h9
    rw [hydist] at h9
    have h10 : Real.log (R / 2) = Real.log R - Real.log 2 :=
      Real.log_div hR.ne' two_ne_zero
    rw [h10] at h9
    have h11 : (1 + ε) * (Real.log R - Real.log 2 - Real.log R) = -(1 + ε) * Real.log 2 := by
      ring
    rw [h11] at h9
    have h12 : (1 + ε) * Real.log 2 = Real.log 2 + ε' := by
      rw [add_mul, one_mul, hεlog]
    linarith only [h9, h12]
  -- ### Assembly of the uniform bound
  have hvx₀ : v x₀ ≤ m := hxinmax hx₀Γin
  rcases le_or_gt m 0 with hm0 | hm0
  · exact le_trans hvx₀ (le_trans hm0 (le_max_right _ _))
  · -- the normalized candidate joins the harmonic-measure family
    have hmax0 : max m 0 = m := max_eq_left hm0.le
    set u : M → ℝ := fun y ↦ m⁻¹ * v y with hu
    have humem : u ∈ Fam := by
      refine ⟨?_, ?_, Kv, hKvcomp, ?_⟩
      · intro y hy
        exact msubSmul v m⁻¹ (by positivity) y (hvsub y (hWsub hy))
      · intro y hy
        rw [hu]
        simp only
        calc m⁻¹ * v y ≤ m⁻¹ * m := by
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              have := hIntB y hy
              rwa [hmax0] at this
          _ = 1 := inv_mul_cancel₀ hm0.ne'
      · intro y hy hyK
        rw [hu]
        simp only
        rw [hKvzero y hyK, mul_zero]
    have hvle : ∀ y ∈ Wset, v y ≤ m * omeg y := by
      intro y hy
      have h1 : u y ≤ omeg y := homegge y hy u humem
      have h2 : v y = m * u y := by
        rw [hu]
        simp only
        rw [← mul_assoc, mul_inv_cancel₀ hm0.ne', one_mul]
      rw [h2]
      exact mul_le_mul_of_nonneg_left h1 hm0.le
    -- close the bootstrap
    have hMole : Mo ≤ m * tstar := by
      have h1 := hvle xout (hΓoutW hxout)
      have h2 : omeg xout ≤ tstar := hystarmax hxout
      calc Mo = v xout := rfl
        _ ≤ m * omeg xout := h1
        _ ≤ m * tstar := mul_le_mul_of_nonneg_left h2 hm0.le
    have hmle : m ≤ Mo + Real.log 2 := hGrow xin hxin
    have hkey : m * dlt ≤ Real.log 2 := by
      rw [hdlt]
      nlinarith only [hMole, hmle]
    have hmfin : m ≤ Real.log 2 / dlt := by
      rw [le_div_iff₀ hdltpos]
      exact hkey
    exact le_trans hvx₀ (le_trans hmfin (le_max_left _ _))

end MCWDClassification
