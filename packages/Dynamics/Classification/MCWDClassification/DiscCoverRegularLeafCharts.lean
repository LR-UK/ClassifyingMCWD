module
public import MCWDClassification.DescendedRegularLeafCharts
public import MCWDClassification.AnnularRegularity
public import MCWDClassification.DiscLocallyUniformConvergence

@[expose] public section
open Set Function AreaDeficit.Surfaces
open scoped Manifold
noncomputable section
namespace MCWDClassification

/-- Universal disc coverings provide real charts on descended level leaves
at every lift where the holomorphic potential is regular. -/
theorem disc_cover_regular_leaf_real_chart
    {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ) 1 M]
    (p : DiscCover M) (q : ℂ → ℂ) (u : M → ℝ) (a : unitDisc)
    (hq : AnalyticAt ℂ q (a : ℂ)) (hd : deriv q (a : ℂ) ≠ 0)
    (hu : ∀ b : unitDisc, u (p.projection b) = (q (b : ℂ)).im) :
    ∃ V : Set M, IsOpen V ∧ p.projection a ∈ V ∧
      ∃ W : Set ℝ, IsOpen W ∧
        Nonempty (↥(levelComponent u (p.projection a) ∩ V) ≃ₜ W) := by
  obtain ⟨e, ha, hep⟩ := p.covering.isLocalHomeomorph a
  let j := unitDisc.openPartialHomeomorphSubtypeCoe ⟨a⟩
  have hj (b : unitDisc) : j.symm (b : ℂ) = b :=
    j.left_inv (by simp [j])
  let E := j.symm.trans e
  have haE : (a : ℂ) ∈ E.source := by
    change (a : ℂ) ∈ j.target ∧ j.symm (a : ℂ) ∈ e.source
    refine ⟨?_, ?_⟩
    · simp [j]
    · rw [hj]
      exact ha
  have hEa : E (a : ℂ) = p.projection a := by
    change e (j.symm (a : ℂ)) = p.projection a
    rw [hj, ← hep]
  have hrel : ∀ w ∈ E.source, u (E w) = (q w).im := by
    intro w hw
    have hwj : w ∈ j.target := hw.1
    have hval : (j.symm w : ℂ) = w := j.right_inv hwj
    change u (e (j.symm w)) = (q w).im
    rw [← hep, hu, hval]
  obtain ⟨V, hV, hzV, W, hW, ⟨H⟩⟩ :=
    exists_descended_regular_leaf_real_chart E q u (a : ℂ) haE hq hd hrel
  have heq : levelComponent u (E (a : ℂ)) ∩ V =
      levelComponent u (p.projection a) ∩ V := by rw [hEa]
  exact ⟨V, hV, hEa ▸ hzV, W, hW, ⟨(Homeomorph.setCongr heq.symm).trans H⟩⟩
end MCWDClassification
