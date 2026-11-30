module
public import MCWDClassification.SelectedTailMapConvergence
public import MCWDClassification.PreferredLimitFactorisation
public import MCWDClassification.CompactFactorUniqueness

@[expose] public section
open Set Function Filter Metric AreaDeficit.Surfaces
open scoped Topology Manifold
noncomputable section
namespace MCWDClassification

/-- Uniqueness of preferred iterate limits in the summable-defect case of
Lemma 4.1. This assembles the corrected factorisation, tail limits tending
to the identity, and Schwarz's bound on the common intermediate orbit. -/
theorem PreferredDiscLift.iterate_limit_unique_of_summable
    {F : HyperbolicSystem} {z : F.U 0} (L : PreferredDiscLift F z)
    (hs : Summable (fun i => 1 - F.distortion i z))
    (k : ℕ) (s t : ℕ → ℕ) (hsmono : StrictMono s) (htmono : StrictMono t)
    (G H : ℂ → ℂ)
    (hG : TendstoLocallyUniformlyOn
      (fun n => planeExtension (fun u => (liftedDiscIterate L.map k (s n) u : ℂ)))
      G atTop (ball (0 : ℂ) 1))
    (hH : TendstoLocallyUniformlyOn
      (fun n => planeExtension (fun u => (liftedDiscIterate L.map k (t n) u : ℂ)))
      H atTop (ball (0 : ℂ) 1)) : EqOn G H (ball (0 : ℂ) 1) := by
  choose a A ha hAlim hAhol hAmap hA0 hAfac using
    fun d => L.factor_lifted_iterate_limit k d s hsmono G hG
  choose b B hb hBlim hBhol hBmap hB0 hBfac using
    fun d => L.factor_lifted_iterate_limit k d t htmono H hH
  have hstart : Tendsto (fun d : ℕ => k + d) atTop atTop :=
    (show StrictMono (fun d : ℕ => k + d) from fun i j hij => Nat.add_lt_add_left hij k).tendsto_atTop
  have hAt := L.selected_limit_maps_tendsto_id hs (fun d => k + d) hstart
    a A hAlim hAhol hAmap hA0
  have hBt := L.selected_limit_maps_tendsto_id hs (fun d => k + d) hstart
    b B hBlim hBhol hBmap hB0
  let K : unitDisc → Set ℂ := fun x => closedBall 0 ‖(x : ℂ)‖
  have hKsub (x : unitDisc) : K x ⊆ ball (0 : ℂ) 1 := by
    intro y hy
    exact (mem_closedBall.mp hy).trans_lt (mem_ball_zero_iff.mp x.property)
  have he := eq_of_compact_factorisations_tendsto_id
    (fun x : unitDisc => G x) (fun x : unitDisc => H x) A B
    (fun d x => (liftedDiscIterate L.map k d x : ℂ)) K
    (fun x => isCompact_closedBall 0 ‖(x : ℂ)‖) (fun d x => ?_)
    (fun x => hAt.mono (hKsub x)) (fun x => hBt.mono (hKsub x)) hAfac hBfac
  · intro x hx
    exact congrFun he (⟨x, hx⟩ : unitDisc)
  · exact mem_closedBall_zero_iff.mpr
      (pointed_discMap_norm_le _ (L.pointed_lifted_iterate k d).1
        (L.pointed_lifted_iterate k d).2 x)

end MCWDClassification
