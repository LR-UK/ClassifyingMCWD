module
public import MCWDClassification.Prop52ActualFullProjectionLog
public import Mathlib.Analysis.Complex.CoveringMap
public import MCWDClassification.Prop52RoundExponentialPreimages

@[expose] public section
open Set Function Filter Metric AreaDeficit.Surfaces
open scoped Topology Manifold
noncomputable section
namespace MCWDClassification.PreferredDiscLift.Prop52FullCoordinateData

/-- A single based lift value determines the full additive deck shift of
the SAME globally normalized negative-exponential lift. -/
theorem actual_negative_lift_deck_shift
    {F : HyperbolicSystem} {z : F.U 0} {P : PreferredDiscLift F z}
    {G : ℕ → unitDisc → unitDisc} {H : ClosedSubgroup DiscAut}
    {c : C(unitDisc, ℂ)} {A : AnnularCoordinateData P G H c}
    (C : Prop52FullCoordinateData A)
    {u : ∀ n, C(F.U n, ℝ)} {D : ∀ n, SingularAnalyticFoliation (F.U n)}
    (N : Prop52NormalizedPlaneData F z u D) (n : ℕ) (t : ℝ) (ht : 0 < t)
    (Φ : ℂ → ℂ) (hΦ : ContinuousOn Φ (C.planeChart n).target)
    (hfac : ∀ ζ ∈ (C.planeChart n).target,
      translationExp t (-Φ ζ) = C.projectedCoordinate N n ζ)
    (δ : discDeckGroup (P.cover (n+A.cutoff)))
    (hbase : Φ (C.coordinate n (δ.val.val discZero)) = Φ (C.coordinate n discZero)+(t : ℂ)) :
    ∀ a : unitDisc, Φ (C.coordinate n (δ.val.val a)) = Φ (C.coordinate n a)+(t : ℂ) := by
  let : SimplyConnectedSpace unitDisc := unitDisc_simplyConnected
  let k : ℂ := -((2*Real.pi/t : ℝ) : ℂ)*Complex.I
  have hk : k ≠ 0 := mul_ne_zero (neg_ne_zero.mpr
    (Complex.ofReal_ne_zero.mpr (div_ne_zero Real.two_pi_pos.ne' ht.ne'))) Complex.I_ne_zero
  have hexp (w : ℂ) : Complex.exp (k*w) = translationExp t (-w) := by
    rw [prop52_negative_exponential_eq]
    congr 1
    dsimp only [k]
    ring
  have hm (a : unitDisc) : C.coordinate n a ∈ (C.planeChart n).target := by
    have h := (C.fullCoordinateHomeomorph n a).2
    change (C.fullCoordinateHomeomorph n a : ℂ) ∈ (C.planeChart n).target at h
    rwa [fullCoordinateHomeomorph_coe] at h
  have hco : Continuous (fun a : unitDisc => C.coordinate n a) := by
    simpa only [Function.comp_def,fullCoordinateHomeomorph_coe] using
      (continuous_subtype_val.comp (C.fullCoordinateHomeomorph n).continuous)
  have hΦc : Continuous (fun a : unitDisc => Φ (C.coordinate n a)) :=
    hΦ.comp_continuous hco hm
  let f : unitDisc → ℂ := fun a => k*Φ (C.coordinate n (δ.val.val a))
  let g : unitDisc → ℂ := fun a => k*(Φ (C.coordinate n a)+(t : ℂ))
  have hf : Continuous f := continuous_const.mul (hΦc.comp δ.val.val.continuous)
  have hg : Continuous g := continuous_const.mul (hΦc.add_const _)
  have heq : f = g := by
    apply Complex.isCoveringMap_exp.eq_of_comp_eq hf hg ?_ discZero ?_
    · funext a
      apply Subtype.ext
      change Complex.exp (k*Φ (C.coordinate n (δ.val.val a))) =
        Complex.exp (k*(Φ (C.coordinate n a)+(t : ℂ)))
      rw [hexp,hexp]
      have hper := prop52_negative_exponential_periodic t ht.ne' (Φ (C.coordinate n a)) (1 : ℤ)
      simp only [one_zsmul] at hper
      rw [hper,hfac _ (hm _),hfac _ (hm _),C.projectedCoordinate_at_disc,
        C.projectedCoordinate_at_disc,δ.property]
    · change k*Φ (C.coordinate n (δ.val.val discZero)) = k*(Φ (C.coordinate n discZero)+(t : ℂ))
      rw [hbase]
  intro a
  exact mul_left_cancel₀ hk (congrFun heq a)
end MCWDClassification.PreferredDiscLift.Prop52FullCoordinateData


