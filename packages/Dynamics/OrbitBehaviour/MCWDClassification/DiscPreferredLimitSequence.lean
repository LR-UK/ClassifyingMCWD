module
public import MCWDClassification.DiscLocallyUniformConvergence
public import MCWDClassification.PreferredLimitSequence
public import MCWDClassification.ShiftedPreferredLift

@[expose] public section
open Set Function Filter Metric AreaDeficit.Surfaces
open scoped Topology Manifold
noncomputable section
namespace MCWDClassification

/-- Restrict the analytic limits to the disc without changing the notion
of locally uniform convergence used in the challenge. -/
theorem PreferredDiscLift.exists_disc_limit_sequence_of_summable
    {F : HyperbolicSystem} {z : F.U 0} (L : PreferredDiscLift F z)
    (hs : Summable (fun i => 1 - F.distortion i z)) :
    ∃ g : ℕ → unitDisc → unitDisc,
      (∀ k, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (g k) ∧ g k discZero = discZero ∧
        TendstoLocallyUniformly (fun n => liftedDiscIterate L.map k n) (g k) atTop ∧
        g k = g (k + 1) ∘ L.map k) ∧
      TendstoLocallyUniformly g id atTop := by
  obtain ⟨G, hlim, hhol, hmap, hzero, hcompat, htail⟩ :=
    L.exists_limit_sequence_of_summable hs
  let g : ℕ → unitDisc → unitDisc := fun k x => ⟨G k x, hmap k x.property⟩
  have he (k : ℕ) : EqOn (G k) (planeExtension (fun x => (g k x : ℂ)))
      (ball (0 : ℂ) 1) := by
    intro x hx
    exact (planeExtension_coe (fun u => (g k u : ℂ)) (⟨x, hx⟩ : unitDisc)).symm
  refine ⟨g, ?_, ?_⟩
  · intro k
    refine ⟨?_, ?_, ?_, ?_⟩
    · apply (mdifferentiable_subtypeVal_comp_iff unitDisc _).mp
      intro x
      exact ((hhol k).differentiableAt (isOpen_ball.mem_nhds x.property)).mdifferentiableAt.comp x
        (mdifferentiable_subtype_val unitDisc x)
    · apply Subtype.ext
      exact hzero k
    · apply (locallyUniform_disc_iff_planeExtension _ _).mpr
      exact (hlim k).congr_right (he k)
    · funext x
      apply Subtype.ext
      exact hcompat k x
  · apply (locallyUniform_disc_iff_planeExtension _ _).mpr
    apply (htail.congr he).congr_right
    intro x hx
    exact (planeExtension_coe (fun u : unitDisc => (u : ℂ)) (⟨x, hx⟩ : unitDisc)).symm

/-- The analytic and compatibility clauses of Lemma 4.1 in both cases. -/
theorem PreferredDiscLift.exists_disc_limit_sequence
    {F : HyperbolicSystem} {z : F.U 0} (L : PreferredDiscLift F z) :
    ∃ g : ℕ → unitDisc → unitDisc,
      ∀ k, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (g k) ∧ g k discZero = discZero ∧
        TendstoLocallyUniformly (fun n => liftedDiscIterate L.map k n) (g k) atTop ∧
        g k = g (k + 1) ∘ L.map k := by
  by_cases hs : Summable (fun i => 1 - F.distortion i z)
  · obtain ⟨g, hg, _⟩ := L.exists_disc_limit_sequence_of_summable hs
    exact ⟨g, hg⟩
  · have hF : F.InfinitesimallyContracting :=
      (F.infinitesimallyContracting_iff_at z).mpr
        ((not_summable_iff_tendsto_nat_atTop_of_nonneg
          (fun n => F.distortion_defect_nonneg n z)).mp hs)
    refine ⟨fun _ _ => discZero, fun k => ⟨mdifferentiable_const, rfl, ?_, rfl⟩⟩
    apply (locallyUniform_disc_iff_planeExtension _ _).mpr
    apply (L.iterates_tendsto_zero_at_every_time_of_contracting hF k).congr_right
    intro x hx
    exact (planeExtension_coe (fun _ : unitDisc => (discZero : ℂ)) (⟨x, hx⟩ : unitDisc)).symm

end MCWDClassification

