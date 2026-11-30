module
public import MCWDClassification.DiscRadialPath
public import MCWDClassification.ProjectedLoops

@[expose] public section
open Set Function
open scoped Manifold ENNReal
noncomputable section
namespace MCWDClassification
open AreaDeficit.Surfaces

/--Source: source/MCWD.pdf.                   
                                                                           
                                                                    -/
theorem lemma_2_11 {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ) 1 M] [ConnectedSpace M]
    (p : DiscCover M) (_hnot : ¬ SimplyConnectedSpace M) (x : M)
    (hp : p.projection discZero = x) (b : unitDisc)
    (hb : p.projection b = x) (hb0 : b ≠ discZero)
    (hmin : ∀ c : unitDisc, p.projection c = x → c ≠ discZero →
      RiemannDynamics.hyperbolicDistDisk 0 (b : ℂ) ≤
        RiemannDynamics.hyperbolicDistDisk 0 (c : ℂ)) :
    injectivityRadius p x = ENNReal.ofReal (RiemannDynamics.hyperbolicDistDisk 0 (b : ℂ) / 2) := by
  subst x
  have hupper := injectivityRadius_le_half_liftLength p (discRadialPath b) hb hb0
  rw [discRadialPath_length] at hupper
  have hlower := half_fibre_minimum_le_injectivityRadius p discZero
    (RiemannDynamics.hyperbolicDistDisk 0 (b : ℂ)) hmin
  have heq := le_antisymm hupper hlower
  rw [heq, ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2)]
  norm_num

end MCWDClassification
