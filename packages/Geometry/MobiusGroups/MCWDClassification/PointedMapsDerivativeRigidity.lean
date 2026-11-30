module
public import MCWDClassification.PointedLimitRigidity
public import Mathlib.Topology.MetricSpace.UniformConvergence

@[expose] public section
open Set Function Filter Metric AreaDeficit.Surfaces
open scoped Topology Manifold
noncomputable section
namespace MCWDClassification

/-- The Montel/Schwarz-rigidity passage in Lemma 4.1: pointed disc maps
whose derivatives tend to one converge locally uniformly to the identity. -/
theorem pointed_discMaps_tendsto_id_of_derivative_tendsto_one
    (g : ℕ → unitDisc → unitDisc)
    (hg : ∀ n, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (g n))
    (hzero : ∀ n, g n discZero = discZero)
    (hder : Tendsto (fun n => deriv (planeExtension (fun u => (g n u : ℂ))) 0)
      atTop (𝓝 1)) :
    TendstoLocallyUniformlyOn (fun n => planeExtension (fun u => (g n u : ℂ)))
      id atTop (ball (0 : ℂ) 1) := by
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball]
  intro K hKsub hK
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  by_contra hn
  obtain ⟨s, hs, hbad⟩ := extraction_of_frequently_atTop (not_eventually.mp hn)
  obtain ⟨t, H, ht, hH, hHhol, hHmap, hH0⟩ :=
    pointed_discMaps_subsequence (g ∘ s) (fun n => hg (s n)) (fun n => hzero (s n))
  have hdiff (n : ℕ) : DifferentiableOn ℂ
      (planeExtension (fun u => (g (s (t n)) u : ℂ))) (ball (0 : ℂ) 1) :=
    planeExtension_differentiableOn ((mdifferentiable_subtype_val unitDisc).comp (hg _))
  have hHd := (hH.deriv (Eventually.of_forall hdiff) isOpen_ball).tendsto_at
    (mem_ball_self (by norm_num : (0 : ℝ) < 1))
  have hdone : deriv H 0 = 1 :=
    tendsto_nhds_unique hHd (hder.comp (hs.comp ht).tendsto_atTop)
  have hident := pointed_planeMap_eq_id_of_normalized_derivative H hHhol hHmap hH0
    (by rw [hdone]; simp) (by rw [hdone]; simp) (by rw [hdone]; simp)
  have hu := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK).mp
    (hH.mono hKsub)
  obtain ⟨n, hn⟩ := (Metric.tendstoUniformlyOn_iff.mp hu ε hε).exists
  apply hbad (t n)
  intro x hx
  simpa only [Function.comp_apply, hident (hKsub hx)] using hn x hx

end MCWDClassification
