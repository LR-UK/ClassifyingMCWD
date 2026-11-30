module
public import MCWDClassification.Section5PathCoverGreenSeries
public import MCWDClassification.Section5DiscCoverPathCover

@[expose] public section
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter Function Complex RiemannDynamics AreaDeficit.Surfaces
open scoped Topology Manifold ContDiff ComplexConjugate
noncomputable section
namespace MCWDClassification
variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
  [T2Space M] [ConnectedSpace M] [IsManifold 𝓘(ℂ) ω M] [NoncompactSpace M]

/-- Myrberg's actual Green series, reindexed by the fibre of the specified
universal disc covering. No preferred uniformization is assumed as input. -/
theorem DiscCover.greenEnvelope_hasSum (p : DiscCover M) {q : M}
    (hG : HasGreenFunction q) {z : unitDisc} (hne : p.projection z ≠ q) :
    HasSum (fun a : {a : unitDisc // p.projection a = q} =>
      -Real.log ‖FunctionTheory.blaschkeFactor (a.val : ℂ) (z : ℂ)‖)
      (greenEnvelope q (p.projection z)) := by
  classical
  obtain ⟨E, hE⟩ := MCWDClassification.DiscCover.exists_pathCover_diffeomorph p hG
  let x₀ := p.projection discZero
  let e : {qc : PathCover x₀ // pathCoverProj x₀ qc = q} ≃
      {a : unitDisc // p.projection a = q} :=
    { toFun := fun qc => ⟨E qc.val, (hE qc.val).trans qc.property⟩
      invFun := fun a => ⟨E.symm a.val, by
        rw [← hE, E.apply_symm_apply]
        exact a.property⟩
      left_inv := fun qc => Subtype.ext (E.symm_apply_apply qc.val)
      right_inv := fun a => Subtype.ext (E.apply_symm_apply a.val) }
  have hpc : pathCoverProj x₀ (E.symm z) ≠ q := by
    rw [← hE, E.apply_symm_apply]
    exact hne
  have hs := pathCover_discGreen_hasSum x₀ hG E hpc
  have heval : pathCoverProj x₀ (E.symm z) = p.projection z := by
    rw [← hE, E.apply_symm_apply]
  rw [heval] at hs
  apply e.hasSum_iff.mp
  apply hs.congr_fun
  intro qc
  simp only [Function.comp_apply]
  change -Real.log ‖FunctionTheory.blaschkeFactor (E qc.val : ℂ) (z : ℂ)‖ =
    -Real.log ‖FunctionTheory.blaschkeFactor (E qc.val : ℂ) (E (E.symm z) : ℂ)‖
  rw [E.apply_symm_apply]

/-- A pole distinct from the projected centre supplies both the Blaschke
condition and the origin exclusion for the actual covering fibre. -/
theorem DiscCover.green_fibre_blaschke_condition (p : DiscCover M) {q : M}
    (hG : HasGreenFunction q) (hc : p.projection discZero ≠ q) :
    (∀ a : {a : unitDisc // p.projection a = q}, (a.val : ℂ) ≠ 0) ∧
      Summable (fun a : {a : unitDisc // p.projection a = q} => 1 - ‖(a.val : ℂ)‖) := by
  have hn : ∀ a : {a : unitDisc // p.projection a = q}, (a.val : ℂ) ≠ 0 := by
    intro a hzero
    have ha : a.val = discZero := Subtype.ext hzero
    exact hc (ha ▸ a.property)
  refine ⟨hn, ?_⟩
  have hs := (MCWDClassification.DiscCover.greenEnvelope_hasSum p hG hc).summable
  have hlogs : Summable (fun a : {a : unitDisc // p.projection a = q} =>
      -Real.log ‖(a.val : ℂ)‖) := by
    apply hs.congr
    intro a
    simp [FunctionTheory.blaschkeFactor, discZero]
  apply hlogs.of_nonneg_of_le
  · intro a
    exact sub_nonneg.mpr (mem_ball_zero_iff.mp a.val.property).le
  · intro a
    have h := Real.log_le_sub_one_of_pos (norm_pos_iff.mpr (hn a))
    linarith

/-- Away from the pole, the actual lifted base Green function is minus the
logarithm of the norm of the canonical product over that covering fibre. -/
theorem DiscCover.greenEnvelope_eq_negLog_product (p : DiscCover M) {q : M}
    (hG : HasGreenFunction q) (hc : p.projection discZero ≠ q)
    {z : unitDisc} (hz : p.projection z ≠ q) :
    greenEnvelope q (p.projection z) =
      -Real.log ‖normalizedBlaschkeProduct
        (fun a : {a : unitDisc // p.projection a = q} => (a.val : ℂ)) (z : ℂ)‖ := by
  have hbl := MCWDClassification.DiscCover.green_fibre_blaschke_condition p hG hc
  have ha : ∀ a : {a : unitDisc // p.projection a = q}, ‖(a.val : ℂ)‖ < 1 :=
    fun a => mem_ball_zero_iff.mp a.val.property
  have hne : ∀ a : {a : unitDisc // p.projection a = q}, (z : ℂ) ≠ (a.val : ℂ) := by
    intro a heq
    exact hz ((congrArg p.projection (Subtype.ext heq)).trans a.property)
  exact (MCWDClassification.DiscCover.greenEnvelope_hasSum p hG hz).tsum_eq.symm.trans
    (neg_log_norm_normalizedBlaschkeProduct ha hbl.2 (mem_ball_zero_iff.mp z.property) hne).symm

end MCWDClassification
