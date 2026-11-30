module
public import MCWDClassification.DiscAutomorphismUniform
public import Mathlib.Topology.UniformSpace.HeineCantor

@[expose] public section
open Set Function Metric Topology Filter
open scoped Manifold
noncomputable section
namespace MCWDClassification
open AreaDeficit.Surfaces

/-- Uniform convergence of bijections also gives uniform convergence of their
inverses when the inverse of the limit is uniformly continuous. -/
theorem tendstoUniformly_equiv_symm {X ι : Type*} [PseudoMetricSpace X]
    {l : Filter ι} {e : ι → X ≃ X} {e₀ : X ≃ X}
    (h : TendstoUniformly (fun i x => e i x) e₀ l)
    (hi : UniformContinuous e₀.symm) :
    TendstoUniformly (fun i x => (e i).symm x) e₀.symm l := by
  rw [Metric.tendstoUniformly_iff] at h ⊢
  intro ε hε
  obtain ⟨δ, hδ, hd⟩ := Metric.uniformContinuous_iff.mp hi ε hε
  filter_upwards [h δ hδ] with i hi
  intro x
  have ht := hd (hi ((e i).symm x))
  simpa only [Equiv.symm_apply_apply, Equiv.apply_symm_apply, dist_comm] using ht

/-- Every disc automorphism is uniformly continuous for the Euclidean metric,
by restriction of its continuous extension to the compact closed disc. -/
theorem uniformContinuous_discAut (e : DiscAut) :
    UniformContinuous (e.val : unitDisc → unitDisc) := by
  let j : unitDisc → ClosedDisc := fun z => ⟨z, ball_subset_closedBall z.property⟩
  have hj : UniformContinuous j := uniformContinuous_subtype_val.subtype_mk _
  have hc := (CompactSpace.uniformContinuous_of_continuous
    (discAutClosedMap e).continuous).comp hj
  have hv : UniformContinuous (fun z : unitDisc => (e.val z : ℂ)) := by
    simpa only [Function.comp_def, j, discAutClosedMap_agrees] using hc
  exact hv.subtype_mk _

/-- The Euclidean ambient and subtype formulations of uniform convergence agree. -/
theorem discAut_uniform_subtype {ι : Type*} {l : Filter ι}
    {e : ι → DiscAut} {e₀ : DiscAut}
    (h : TendstoUniformly (fun i (z : unitDisc) => ((e i).val z : ℂ))
      (fun z : unitDisc => (e₀.val z : ℂ)) l) :
    TendstoUniformly (fun i z => (e i).val z) e₀.val l := by
  rw [Metric.tendstoUniformly_iff] at h ⊢
  exact h

/-- Euclidean uniform convergence recovers convergence of both maps and inverses
in the compact-open topology used to construct DiscAut. -/
theorem discAut_tendsto_of_tendstoUniformly {ι : Type*} {l : Filter ι}
    {e : ι → DiscAut} {e₀ : DiscAut}
    (h : TendstoUniformly (fun i (z : unitDisc) => ((e i).val z : ℂ))
      (fun z : unitDisc => (e₀.val z : ℂ)) l) : Tendsto e l (𝓝 e₀) := by
  have hf := discAut_uniform_subtype h
  have hi : TendstoUniformly (fun i z => (e i).val.symm z) e₀.val.symm l :=
    tendstoUniformly_equiv_symm (e := fun i => (e i).val.toEquiv)
      (e₀ := e₀.val.toEquiv) hf (uniformContinuous_discAut e₀⁻¹)
  have hfc : Tendsto (fun i => discAutForward (e i)) l (𝓝 (discAutForward e₀)) :=
    ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mpr
      (fun _ _ => hf.tendstoUniformlyOn)
  have hic : Tendsto (fun i => discAutInverse (e i)) l (𝓝 (discAutInverse e₀)) :=
    ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mpr
      (fun _ _ => hi.tendstoUniformlyOn)
  exact discAutMaps_isInducing.tendsto_nhds_iff.mpr (hfc.prodMk_nhds hic)

/-- The auxiliary topology has precisely the Euclidean uniform convergence
specified for disc automorphisms in the manuscript, for arbitrary filters. -/
theorem discAut_tendsto_iff_uniform {ι : Type*} {l : Filter ι}
    {e : ι → DiscAut} {e₀ : DiscAut} :
    Tendsto e l (𝓝 e₀) ↔
      TendstoUniformly (fun i (z : unitDisc) => ((e i).val z : ℂ))
        (fun z : unitDisc => (e₀.val z : ℂ)) l :=
  ⟨discAut_tendstoUniformly, discAut_tendsto_of_tendstoUniformly⟩

end MCWDClassification
