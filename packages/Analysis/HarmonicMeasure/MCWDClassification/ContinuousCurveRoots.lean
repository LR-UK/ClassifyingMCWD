module
public import Mathlib.Analysis.Complex.BranchLogRoot
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Topology.Algebra.Module.LocallyConvex
public import Mathlib.Topology.Connected.LocallyConnected

@[expose] public section
open Set Function Filter
open scoped Topology
noncomputable section
namespace MCWDClassification

/-- Any pointwise choice of roots is continuous at a zero of the original
continuous function: its modulus is forced to tend to zero. -/
theorem continuousAt_root_of_zero
    {X : Type*} [TopologicalSpace X] (g h : X → ℂ) (n : ℕ)
    (hp : ∀ x, h x ^ n = g x) (x : X) (hg : ContinuousAt g x) (hz : g x = 0) :
    ContinuousAt h x := by
  have hh : h x = 0 := eq_zero_of_pow_eq_zero ((hp x).trans hz)
  change Tendsto h (𝓝 x) (𝓝 (h x))
  rw [hh]
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have ht := (Metric.tendsto_nhds.mp hg) (ε ^ n) (pow_pos hε n)
  filter_upwards [ht] with y hy
  rw [hz, dist_zero_right] at hy
  rw [dist_zero_right]
  by_contra hn
  have he : ε ^ n ≤ ‖h y‖ ^ n := pow_le_pow_left₀ hε.le (le_of_not_gt hn) n
  rw [← norm_pow, hp y] at he
  exact (not_lt_of_ge he) hy

/-- Continuous roots on a nonempty open connected subset of the real line,
using Mathlib's root theorem and convexity of real connected sets. -/
theorem exists_continuous_root_on_real_component
    (g : ℝ → ℂ) (hg : Continuous g) (n : ℕ) (hn : n ≠ 0)
    (U : Set ℝ) (hU : IsConnected U) (hUo : IsOpen U)
    (hz : ∀ x ∈ U, g x ≠ 0) :
    ∃ h : ℝ → ℂ, ContinuousOn h U ∧ ∀ x, h x ^ n = g x := by
  let : ContractibleSpace U := hU.isPreconnected.convex.contractibleSpace hU.nonempty
  have hsc : IsSimplyConnected U := (inferInstance : SimplyConnectedSpace U)
  apply Complex.exists_continuousOn_pow_eq hsc hUo hg.continuousOn
  · rintro ⟨x, hx, he⟩
    exact hz x hx he
  · exact hn

end MCWDClassification
