module
public import MCWDClassification.DescendedBandCharts
public import MCWDClassification.DiscCoverRegularLeafCharts

@[expose] public section
open Set Function AreaDeficit.Surfaces
open scoped Manifold
noncomputable section
namespace MCWDClassification

/-- The universal disc cover supplies the lower boundary chart for a
regular descended coordinate band, within any chosen surface neighbourhood. -/
theorem disc_cover_regular_lower_band_chart
    {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ) 1 M]
    (p : DiscCover M) (q : ℂ → ℂ) (u : M → ℝ) (a : unitDisc)
    (hq : AnalyticAt ℂ q (a : ℂ)) (hd : deriv q (a : ℂ) ≠ 0)
    (hu : ∀ b : unitDisc, u (p.projection b) = (q (b : ℂ)).im)
    {l r : ℝ} (hlr : l < r) (haLevel : u (p.projection a) = l)
    (U : Set M) (hU : IsOpen U) (haU : p.projection a ∈ U) :
    ∃ V : Set M, IsOpen V ∧ p.projection a ∈ V ∧ V ⊆ U ∧
      ∃ W : Set ℂ, IsOpen W ∧
        ∃ H : ↥({y | l ≤ u y ∧ u y ≤ r} ∩ V) ≃ₜ ↥(W ∩ {w | l ≤ w.im}),
          ∀ y, (H y : ℂ).im = u y := by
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
  obtain ⟨V, hV, hzV, hVU, W, hW, H, hH⟩ :=
    exists_descended_regular_lower_band_chart E q u (a : ℂ) haE hq hd hrel hlr
      (by rw [hEa]; exact haLevel) U hU (by rw [hEa]; exact haU)
  exact ⟨V, hV, hEa ▸ hzV, hVU, W, hW, H, hH⟩

/-- The universal disc cover supplies the upper boundary chart for a
regular descended coordinate band, within any chosen surface neighbourhood. -/
theorem disc_cover_regular_upper_band_chart
    {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ) 1 M]
    (p : DiscCover M) (q : ℂ → ℂ) (u : M → ℝ) (a : unitDisc)
    (hq : AnalyticAt ℂ q (a : ℂ)) (hd : deriv q (a : ℂ) ≠ 0)
    (hu : ∀ b : unitDisc, u (p.projection b) = (q (b : ℂ)).im)
    {l r : ℝ} (hlr : l < r) (haLevel : u (p.projection a) = r)
    (U : Set M) (hU : IsOpen U) (haU : p.projection a ∈ U) :
    ∃ V : Set M, IsOpen V ∧ p.projection a ∈ V ∧ V ⊆ U ∧
      ∃ W : Set ℂ, IsOpen W ∧
        ∃ H : ↥({y | l ≤ u y ∧ u y ≤ r} ∩ V) ≃ₜ ↥(W ∩ {w | w.im ≤ r}),
          ∀ y, (H y : ℂ).im = u y := by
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
  obtain ⟨V, hV, hzV, hVU, W, hW, H, hH⟩ :=
    exists_descended_regular_upper_band_chart E q u (a : ℂ) haE hq hd hrel hlr
      (by rw [hEa]; exact haLevel) U hU (by rw [hEa]; exact haU)
  exact ⟨V, hV, hEa ▸ hzV, hVU, W, hW, H, hH⟩

end MCWDClassification
