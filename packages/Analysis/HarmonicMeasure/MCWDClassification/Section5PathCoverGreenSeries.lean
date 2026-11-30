module
public import MCWDClassification.Section5BlaschkeGreenSeries
public import RiemannDynamics.Uniformization.Perron.Myrberg.DeckSum
public import RiemannDynamics.Uniformization.Perron.GreenSymmetry.Transport

@[expose] public section
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter Function Complex RiemannDynamics
open scoped Topology Manifold ContDiff ComplexConjugate
noncomputable section
namespace MCWDClassification
variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
  [T2Space M] [ConnectedSpace M] [IsManifold 𝓘(ℂ) ω M] [NoncompactSpace M]

/-- Myrberg's existing finite-supremum formula is an actually convergent
nonnegative fibre series. No boundedness or summability is assumed. -/
theorem pathCover_greenEnvelope_hasSum (x₀ : M) {q : M}
    (hG : HasGreenFunction q) {pc : PathCover x₀}
    (hne : pathCoverProj x₀ pc ≠ q) :
    HasSum (fun qc : {qc : PathCover x₀ // pathCoverProj x₀ qc = q} =>
      greenEnvelope qc.val pc) (greenEnvelope q (pathCoverProj x₀ pc)) := by
  let : LocallyPathConnectedSpace M := ChartedSpace.locallyPathConnectedSpace ℂ M
  let : PathConnectedSpace M := PathConnectedSpace.of_locallyPathConnectedSpace
  let : T2Space (PathCover x₀) := t2space_pathCover x₀
  let : PathConnectedSpace (PathCover x₀) := pathConnectedSpace_pathCover x₀
  let : ConnectedSpace (PathCover x₀) := PathConnectedSpace.connectedSpace
  let : NoncompactSpace (PathCover x₀) := noncompactSpace_pathCover x₀
  let qc₀ : PathCover x₀ := ⟨q, Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath x₀ q)⟩
  have hqc₀ : pathCoverProj x₀ qc₀ = q := rfl
  have hd := (greenEnvelope_deckSum x₀ hG hne
    ⟨qc₀, hqc₀, hasGreenFunction_pathCover x₀ hG hqc₀⟩).2
  let v := fun qc : {qc : PathCover x₀ // pathCoverProj x₀ qc = q} => greenEnvelope qc.val pc
  have hv : ∀ qc, 0 ≤ v qc := by
    intro qc
    have hneq : pc ≠ qc.val := by
      intro heq
      exact hne (heq ▸ qc.property)
    exact (greenEnvelope_pos (hasGreenFunction_pathCover x₀ hG qc.property) pc hneq).le
  have hbd : BddAbove (range (fun F : Finset {qc : PathCover x₀ // pathCoverProj x₀ qc = q} =>
      ∑ qc ∈ F, v qc)) := by
    by_contra hbad
    have hz : (⨆ F : Finset {qc : PathCover x₀ // pathCoverProj x₀ qc = q}, ∑ qc ∈ F, v qc) = 0 := by
      simpa only [iSup, Real.sSup_empty] using csSup_of_not_bddAbove hbad
    have hpos := greenEnvelope_pos hG (pathCoverProj x₀ pc) hne
    have hh : greenEnvelope q (pathCoverProj x₀ pc) = 0 := hd.trans hz
    linarith
  have hsum : HasSum v (⨆ F : Finset {qc : PathCover x₀ // pathCoverProj x₀ qc = q}, ∑ qc ∈ F, v qc) :=
    tendsto_atTop_ciSup (Finset.sum_mono_set_of_nonneg hv) hbd
  exact hd.symm ▸ hsum

/-- Transport the convergent Myrberg series into the explicit disc Green
kernels through an actual analytic uniformization of the path cover. -/
theorem pathCover_discGreen_hasSum (x₀ : M) {q : M}
    (hG : HasGreenFunction q)
    (E : PathCover x₀ ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ ↥RiemannDynamics.discOpens)
    {pc : PathCover x₀} (hne : pathCoverProj x₀ pc ≠ q) :
    HasSum (fun qc : {qc : PathCover x₀ // pathCoverProj x₀ qc = q} =>
      -Real.log ‖FunctionTheory.blaschkeFactor (E qc.val : ℂ) (E pc : ℂ)‖)
      (greenEnvelope q (pathCoverProj x₀ pc)) := by
  apply (pathCover_greenEnvelope_hasSum x₀ hG hne).congr_fun
  intro qc
  have hneq : pc ≠ qc.val := by
    intro heq
    exact hne (heq ▸ qc.property)
  have hdisc := greenEnvelope_unitDisc_eq
    (mem_ball_zero_iff.mp (E qc.val).property) (mem_ball_zero_iff.mp (E pc).property)
    (fun h => hneq (E.injective (Subtype.ext h)))
  rw [greenEnvelope_comp_diffeomorph E qc.val pc] at hdisc
  exact hdisc.symm

/-- If the chosen Green pole differs from the projected centre, no fibre zero
is at the disc origin and the fibre satisfies the Blaschke condition. Both
facts are proved from Myrberg's actual convergent series at that centre. -/
theorem pathCover_discGreen_blaschke_condition (x₀ : M) {q : M}
    (hG : HasGreenFunction q)
    (E : PathCover x₀ ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ ↥RiemannDynamics.discOpens)
    (hc : pathCoverProj x₀ (E.symm ⟨0, by simp [discOpens]⟩) ≠ q) :
    (∀ qc : {qc : PathCover x₀ // pathCoverProj x₀ qc = q}, (E qc.val : ℂ) ≠ 0) ∧
      Summable (fun qc : {qc : PathCover x₀ // pathCoverProj x₀ qc = q} =>
        1 - ‖(E qc.val : ℂ)‖) := by
  let o : ↥RiemannDynamics.discOpens := ⟨0, by simp [discOpens]⟩
  have hn : ∀ qc : {qc : PathCover x₀ // pathCoverProj x₀ qc = q}, (E qc.val : ℂ) ≠ 0 := by
    intro qc heq
    have he : E qc.val = o := Subtype.ext heq
    have hp : qc.val = E.symm o := by rw [← he, E.symm_apply_apply]
    exact hc ((congrArg (pathCoverProj x₀) hp.symm).trans qc.property)
  refine ⟨hn, ?_⟩
  have hs := (pathCover_discGreen_hasSum x₀ hG E hc).summable
  have hlogs : Summable (fun qc : {qc : PathCover x₀ // pathCoverProj x₀ qc = q} =>
      -Real.log ‖(E qc.val : ℂ)‖) := by
    apply hs.congr
    intro qc
    simp only [E.apply_symm_apply]
    simp [FunctionTheory.blaschkeFactor]
  apply hlogs.of_nonneg_of_le
  · intro qc
    exact sub_nonneg.mpr (mem_ball_zero_iff.mp (E qc.val).property).le
  · intro qc
    have h := Real.log_le_sub_one_of_pos (norm_pos_iff.mpr (hn qc))
    linarith

end MCWDClassification
