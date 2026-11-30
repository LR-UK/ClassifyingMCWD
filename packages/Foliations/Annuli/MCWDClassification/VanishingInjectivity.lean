module
public import MCWDClassification.EssentialThickness

@[expose] public section
open Set Filter
open scoped Topology ENNReal
noncomputable section
namespace MCWDClassification.HyperbolicSystem

/-- Vanishing radii are eventually finite. This is applied to the full-sequence
radius conclusion of Lemma 4.3, not to the held choices in Proposition 3.4. -/
theorem eventually_finite_radius_of_tendsto_zero (F : HyperbolicSystem) (z : F.U 0)
    (h : Tendsto (fun n => F.orbitInjectivityRadius n z) atTop (𝓝 0)) :
    ∀ᶠ n : ℕ in atTop, F.orbitInjectivityRadius n z < ⊤ := by
  have he : ∀ᶠ n : ℕ in atTop, F.orbitInjectivityRadius n z < 1 :=
    h.eventually (gt_mem_nhds (by norm_num : (0 : ℝ≥0∞) < 1))
  exact he.mono (fun n hn => hn.trans_le le_top)

/-- Eventual multiple connectivity from vanishing injectivity radius, used
for the nontrivial deck group in Corollary 4.4 at source line 796. -/
theorem eventually_not_simplyConnected_of_radius_tendsto_zero
    (F : HyperbolicSystem) (z : F.U 0)
    (h : Tendsto (fun n => F.orbitInjectivityRadius n z) atTop (𝓝 0)) :
    ∀ᶠ n : ℕ in atTop, ¬ SimplyConnectedSpace (F.U n) := by
  apply (F.eventually_finite_radius_of_tendsto_zero z h).mono
  intro n hn hsc
  let := hsc
  rw [F.orbitInjectivityRadius_eq_top_of_simplyConnected n z] at hn
  exact (lt_irrefl _) hn

end MCWDClassification.HyperbolicSystem
