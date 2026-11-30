module
public import MCWDClassification.Prop52ActualPositiveCoverLimits
public import Mathlib.Topology.UniformSpace.UniformConvergenceTopology
public import Mathlib.Order.Filter.AtTopBot.CountablyGenerated

@[expose] public section
open Set Function Filter Metric
open scoped Topology
noncomputable section
namespace MCWDClassification

/-- Reuse Mathlib's subsequence convergence criterion in the topology of
uniform convergence on compact subsets. This is the final compactness-to-
whole-sequence step for actual cover convergence, without a new normality
or convergence assumption on the original family. -/
theorem prop52_locallyUniformOn_of_every_cofinal_subsequence
    (S : Set ℂ) (hS : IsOpen S) (f : ℕ → ℂ → ℂ) (g : ℂ → ℂ)
    (hsub : ∀ φ : ℕ → ℕ, Tendsto φ atTop atTop →
      ∃ ψ : ℕ → ℕ, TendstoLocallyUniformlyOn (fun n => f (φ (ψ n))) g atTop S) :
    TendstoLocallyUniformlyOn f g atTop S := by
  let 𝔖 : Set (Set ℂ) := {K | K ⊆ S ∧ IsCompact K}
  have ht : Tendsto (fun n => UniformOnFun.ofFun 𝔖 (f n)) atTop
      (𝓝 (UniformOnFun.ofFun 𝔖 g)) := by
    apply Filter.tendsto_of_subseq_tendsto
    intro φ hφ
    obtain ⟨ψ,hψ⟩ := hsub φ hφ
    refine ⟨ψ,UniformOnFun.tendsto_iff_tendstoUniformlyOn.mpr ?_⟩
    intro K hK
    simpa only [Function.comp_def,UniformOnFun.toFun_ofFun] using
      (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK.2).mp (hψ.mono hK.1)
  apply (tendstoLocallyUniformlyOn_iff_forall_isCompact hS).mpr
  intro K hKS hK
  simpa only [Function.comp_def,UniformOnFun.toFun_ofFun] using
    (UniformOnFun.tendsto_iff_tendstoUniformlyOn.mp ht) K ⟨hKS,hK⟩
end MCWDClassification
