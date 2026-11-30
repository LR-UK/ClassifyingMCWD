module
public import MCWDClassification.Prop52SubsequenceHeightOrderSign
public import MCWDClassification.Prop52VaryingDomainComposition
public import MCWDClassification.Prop52ActualFullProjectionLog

@[expose] public section
open Set Function Filter Metric AreaDeficit.Surfaces
open scoped Topology Manifold
noncomputable section
namespace MCWDClassification.PreferredDiscLift.Prop52FullCoordinateData

/-- For the SAME actual negative-exponential lifts, source(d) excludes the
negative-identity cover-kernel branch. The sign is obtained from the paper's
ordering, not selected by replacing the harmonic family or embedding. -/
theorem not_negative_identity_subsequence_of_actual_negative_lifts
    {F : HyperbolicSystem} {z : F.U 0} {P : PreferredDiscLift F z}
    {G : ℕ → unitDisc → unitDisc} {H : ClosedSubgroup DiscAut}
    {c : C(unitDisc, ℂ)} {A : AnnularCoordinateData P G H c}
    (C : Prop52FullCoordinateData A) (hc : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) c)
    (u : ∀ n, C(F.U n, ℝ))
    (hu : ∀ n a, u n ((P.cover n).projection a) = (c (G n a)).im)
    (hrec : ∀ n x, u n x = u (n+1) (F.map n x))
    (D : ∀ n, SingularAnalyticFoliation (F.U n))
    (hD : ∀ n a, (D n).leaf ((P.cover n).projection a) =
      (P.cover n).projection '' levelComponent (fun b => (c (G n b)).im) a)
    (N : Prop52NormalizedPlaneData F z u D)
    (x y : F.U 0) (hxy : u 0 y < u 0 x) (Φ : ℕ → ℂ → ℂ)
    (hE : ∀ᶠ n in atTop, ∀ ζ ∈ (C.planeChart n).target,
      translationExp (C.period n) (-Φ n ζ) = C.projectedCoordinate N n ζ)
    (φ : ℕ → ℕ) (hφ : Tendsto φ atTop atTop) :
    ¬ TendstoLocallyUniformlyOn (fun n => Φ (φ n)) (fun ζ : ℂ => -ζ) atTop (retainedPlaneChart A hc).target := by
  intro hneg
  let q : unitDisc → ℂ := fun a => (c a-c discZero)/((c discZero).im : ℂ)
  have hq : Continuous q := (c.continuous.sub continuous_const).div_const _
  have hqt : MapsTo q (univ : Set unitDisc) (retainedPlaneChart A hc).target := by
    intro a _
    have ha : (a : ℂ) ∈ (retainedPlaneChart A hc).source := by
      rw [retainedPlaneChart_source]; exact a.property
    simpa only [retainedPlaneChart_at_disc] using (retainedPlaneChart A hc).map_source ha
  have hClim : TendstoLocallyUniformly (fun n (a : unitDisc) => C.coordinate (φ n) a) q atTop := by
    intro V hV a
    obtain ⟨T,hT,hTU⟩ := C.limit V hV a
    exact ⟨T,hT,hφ.eventually hTU⟩
  have hcomp := prop52_locallyUniform_varying_composition_on_open
    (retainedPlaneChart A hc).open_target hneg continuous_neg.continuousOn
    hClim.tendstoLocallyUniformlyOn hq.continuousOn hqt
  have him := Complex.imCLM.uniformContinuous.comp_tendstoLocallyUniformly
    (tendstoLocallyUniformlyOn_univ.mp hcomp)
  have hb := A.prop52_coordinate_im_pos discZero
  have hheight : TendstoLocallyUniformly (fun n (a : unitDisc) => (Φ (φ n) (C.coordinate (φ n) a)).im)
      (fun a : unitDisc => 1-(c a).im/(c discZero).im) atTop := by
    apply him.congr_right
    intro a
    change (-((c a-c discZero)/((c discZero).im : ℂ))).im = _
    rw [Complex.neg_im, Complex.div_ofReal_im, Complex.sub_im, sub_div, div_self hb.ne']
    ring
  have heq : ∀ᶠ n in atTop, ∀ a : unitDisc,
      C.period n * Real.log ‖N.embedding (n+A.cutoff) ((P.cover (n+A.cutoff)).projection a)‖/(2*Real.pi) =
        (Φ n (C.coordinate n a)).im := by
    filter_upwards [hE, C.translation] with n hn ht
    intro a
    have ha : C.coordinate n a ∈ (C.planeChart n).target := by
      rw [C.planeChart_target]; exact ⟨a,a.property,rfl⟩
    have h := prop52_scaled_log_norm_negative_exponential (C.period n) ht.1.ne'
      (Φ n (C.coordinate n a))
    rw [hn _ ha, C.projectedCoordinate_at_disc] at h
    exact h
  have hactual : TendstoLocallyUniformly
      (fun n (a : unitDisc) => C.period (φ n) * Real.log ‖N.embedding (φ n+A.cutoff)
        ((P.cover (φ n+A.cutoff)).projection a)‖/(2*Real.pi))
      (fun a : unitDisc => 1-(c a).im/(c discZero).im) atTop := by
    intro V hV a
    obtain ⟨T,hT,hTU⟩ := hheight V hV a
    refine ⟨T,hT,?_⟩
    filter_upwards [hTU, hφ.eventually heq] with n hn heqn
    intro b hb
    rw [heqn b]
    exact hn b hb
  exact A.prop52_height_order_forbids_negative_scaled_log_subsequence u hu hrec D hD N x y hxy
    C.period (C.translation.mono fun _ hn => hn.1) φ hφ hactual

/-- The actual nonconstant harmonic family supplies the ordered points;
no author-order/sign witness is added to the source hypotheses. -/
theorem not_negative_identity_subsequence_of_nonconstant_actual_negative_lifts
    {F : HyperbolicSystem} {z : F.U 0} {P : PreferredDiscLift F z}
    {G : ℕ → unitDisc → unitDisc} {H : ClosedSubgroup DiscAut}
    {c : C(unitDisc, ℂ)} {A : AnnularCoordinateData P G H c}
    (C : Prop52FullCoordinateData A) (hc : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) c)
    (u : ∀ n, C(F.U n, ℝ))
    (hu : ∀ n a, u n ((P.cover n).projection a) = (c (G n a)).im)
    (hrec : ∀ n x, u n x = u (n+1) (F.map n x))
    (hnon : ¬ ∃ q : ℝ, ∀ x : F.U 0, u 0 x = q)
    (D : ∀ n, SingularAnalyticFoliation (F.U n))
    (hD : ∀ n a, (D n).leaf ((P.cover n).projection a) =
      (P.cover n).projection '' levelComponent (fun b => (c (G n b)).im) a)
    (N : Prop52NormalizedPlaneData F z u D) (Φ : ℕ → ℂ → ℂ)
    (hE : ∀ᶠ n in atTop, ∀ ζ ∈ (C.planeChart n).target,
      translationExp (C.period n) (-Φ n ζ) = C.projectedCoordinate N n ζ)
    (φ : ℕ → ℕ) (hφ : Tendsto φ atTop atTop) :
    ¬ TendstoLocallyUniformlyOn (fun n => Φ (φ n)) (fun ζ : ℂ => -ζ) atTop (retainedPlaneChart A hc).target := by
  have hpair : ∃ x y : F.U 0, u 0 y < u 0 x := by
    by_contra hh
    have hle : ∀ x y : F.U 0, u 0 x ≤ u 0 y := by
      intro x y
      exact le_of_not_gt (fun h => hh ⟨x,y,h⟩)
    exact hnon ⟨u 0 z, fun x => le_antisymm (hle x z) (hle z x)⟩
  obtain ⟨x,y,hxy⟩ := hpair
  exact C.not_negative_identity_subsequence_of_actual_negative_lifts hc u hu hrec D hD N x y hxy Φ hE φ hφ
end MCWDClassification.PreferredDiscLift.Prop52FullCoordinateData

