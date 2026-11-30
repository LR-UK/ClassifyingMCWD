module
public import MCWDClassification.ContractingDerivativeDecay
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Topology.MetricSpace.UniformConvergence

@[expose] public section
open Set Function Filter Metric AreaDeficit.Surfaces
open scoped Topology Manifold
noncomputable section
namespace MCWDClassification

/-- Every holomorphic pointed subsequential limit in the contracting case
has zero derivative everywhere, hence is the constant zero map. -/
theorem PreferredDiscLift.limit_eq_zero_of_contracting
    {F : HyperbolicSystem} {z : F.U 0} (L : PreferredDiscLift F z)
    (hF : F.InfinitesimallyContracting) (s : ℕ → ℕ) (hs : StrictMono s)
    (G : ℂ → ℂ)
    (hlim : TendstoLocallyUniformlyOn
      (fun n => planeExtension (fun u => (liftedDiscIterate L.map 0 (s n) u : ℂ)))
      G atTop (ball (0 : ℂ) 1))
    (hhol : DifferentiableOn ℂ G (ball (0 : ℂ) 1)) (hzero : G 0 = 0) :
    EqOn G 0 (ball (0 : ℂ) 1) := by
  have hd (n : ℕ) : DifferentiableOn ℂ
      (planeExtension (fun u => (liftedDiscIterate L.map 0 (s n) u : ℂ)))
      (ball (0 : ℂ) 1) :=
    planeExtension_differentiableOn ((mdifferentiable_subtype_val unitDisc).comp
      (L.pointed_lifted_iterate 0 (s n)).1)
  have hder : EqOn (deriv G) 0 (ball (0 : ℂ) 1) := by
    intro x hx
    have ht := (hlim.deriv (Eventually.of_forall hd) isOpen_ball).tendsto_at hx
    have hz := (L.iterate_derivative_tendsto_zero_of_contracting hF
      (⟨x, hx⟩ : unitDisc)).comp hs.tendsto_atTop
    exact tendsto_nhds_unique ht hz
  intro x hx
  exact (isOpen_ball.is_const_of_deriv_eq_zero (convex_ball (0 : ℂ) 1).isPreconnected
    hhol hder hx (mem_ball_self (by norm_num : (0 : ℝ) < 1))).trans hzero

/-- Montel and the zero-limit conclusion give full locally uniform convergence
of the lifted iterates from the initial domain in the contracting case. -/
theorem PreferredDiscLift.iterates_tendsto_zero_of_contracting
    {F : HyperbolicSystem} {z : F.U 0} (L : PreferredDiscLift F z)
    (hF : F.InfinitesimallyContracting) :
    TendstoLocallyUniformlyOn
      (fun n => planeExtension (fun u => (liftedDiscIterate L.map 0 n u : ℂ)))
      0 atTop (ball (0 : ℂ) 1) := by
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball]
  intro K hKsub hK
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  by_contra hn
  obtain ⟨s, hs, hbad⟩ := extraction_of_frequently_atTop (not_eventually.mp hn)
  obtain ⟨t, G, ht, hG, hhol, _, hzero⟩ := pointed_discMaps_subsequence
    (fun n => liftedDiscIterate L.map 0 (s n))
    (fun n => (L.pointed_lifted_iterate 0 (s n)).1)
    (fun n => (L.pointed_lifted_iterate 0 (s n)).2)
  have he := L.limit_eq_zero_of_contracting hF (s ∘ t) (hs.comp ht) G hG hhol hzero
  have hu := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK).mp
    (hG.mono hKsub)
  obtain ⟨n, hn⟩ := (Metric.tendstoUniformlyOn_iff.mp hu ε hε).exists
  apply hbad (t n)
  intro x hx
  simpa only [he (hKsub hx)] using hn x hx

end MCWDClassification
