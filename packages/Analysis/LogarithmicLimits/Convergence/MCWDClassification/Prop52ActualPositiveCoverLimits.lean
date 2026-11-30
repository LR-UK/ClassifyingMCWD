module
public import MCWDClassification.Prop52ActualCoverSubsequenceLimitTransport
public import MCWDClassification.Prop52ActualNegativeSubsequenceExclusion

@[expose] public section
open Set Function Filter Metric AreaDeficit.Surfaces
open scoped Topology Manifold
noncomputable section
namespace MCWDClassification.PreferredDiscLift.Prop52FullCoordinateData

/-- Every finite holomorphic extracted disc limit is the POSITIVE retained
coordinate. Primitive periods give the two possible signs, and source(d)
excludes the negative sign for the SAME original u-family and embeddings. -/
theorem actual_disc_subsequence_limit_positive_retained_coordinate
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
    (N : Prop52NormalizedPlaneData F z u D)
    (Φ : ℕ → ℂ → ℂ) (j : ℕ → ℤ)
    (hzero : ∀ᶠ n in atTop, Φ n 0 = 0)
    (hj : ∀ᶠ n in atTop, j n = 1 ∨ j n = -1)
    (hper : ∀ᶠ n in atTop, ∀ r : ℝ,
      Φ n ((r+C.period n : ℝ) : ℂ) = Φ n (r : ℂ)+(j n : ℂ)*(C.period n : ℂ))
    (hE : ∀ᶠ n in atTop, ∀ ζ ∈ (C.planeChart n).target,
      translationExp (C.period n) (-Φ n ζ) = C.projectedCoordinate N n ζ)
    (φ : ℕ → ℕ) (hφ : Tendsto φ atTop atTop)
    (f : ℂ → ℂ) (hf : AnalyticOnNhd ℂ f (ball (0 : ℂ) 1))
    (hraw : TendstoLocallyUniformlyOn (fun n a => Φ (φ n) (C.coordinate (φ n) a)) f atTop (ball (0 : ℂ) 1)) :
    EqOn f (retainedPlaneChart A hc) (ball (0 : ℂ) 1) ∧
      TendstoLocallyUniformlyOn (fun n => Φ (φ n)) id atTop (retainedPlaneChart A hc).target := by
  let q := retainedPlaneChart A hc
  have hfull := C.full_cover_subsequence_limit_of_disc_pullback_limit hc Φ f φ hφ hf hraw
  obtain hpos | hneg := C.disc_pullback_subsequence_limit_signed_retained_coordinate
    hc Φ f j φ hφ hf hraw hzero hj hper
  · refine ⟨hpos,hfull.congr_right ?_⟩
    intro ζ hζ
    have hinv : q.symm ζ ∈ ball (0 : ℂ) 1 := by
      simpa only [q,retainedPlaneChart_source] using q.map_target hζ
    exact (hpos hinv).trans (q.right_inv hζ)
  · have hfullneg : TendstoLocallyUniformlyOn (fun n => Φ (φ n)) (fun ζ : ℂ => -ζ) atTop q.target := by
      apply hfull.congr_right
      intro ζ hζ
      have hinv : q.symm ζ ∈ ball (0 : ℂ) 1 := by
        simpa only [q,retainedPlaneChart_source] using q.map_target hζ
      exact (hneg hinv).trans (congrArg Neg.neg (q.right_inv hζ))
    exact False.elim (C.not_negative_identity_subsequence_of_nonconstant_actual_negative_lifts
      hc u hu hrec hnon D hD N Φ hE φ hφ hfullneg)
end MCWDClassification.PreferredDiscLift.Prop52FullCoordinateData
