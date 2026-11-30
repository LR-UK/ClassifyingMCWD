module
public import MCWDClassification.Prop52ActualFullCoordinateKernel
public import Mathlib.Topology.UniformSpace.UniformApproximation

@[expose] public section
open Set Function Filter
open scoped Topology Uniformity
noncomputable section
namespace MCWDClassification

/-- Local uniform postcomposition only needs continuity AT the limiting
image points. This permits total extensions outside varying chart domains. -/
theorem prop52_locallyUniform_postcomposition_at_limit
    {α β γ ι : Type*} [TopologicalSpace α] [UniformSpace β] [UniformSpace γ]
    {l : Filter ι} {S : Set α} {F : ι → α → β} {f : α → β} {g : β → γ}
    (hF : TendstoLocallyUniformlyOn F f l S) (hf : ContinuousOn f S)
    (hg : ∀ x ∈ S, ContinuousAt g (f x)) :
    TendstoLocallyUniformlyOn (fun n x => g (F n x)) (fun x => g (f x)) l S := by
  apply tendstoLocallyUniformlyOn_iff_forall_tendsto.mpr
  intro x hx
  have hprod : TendstoLocallyUniformlyOn (fun p : ι × α => F p.1) f (l ×ˢ 𝓝[S] x) S := by
    intro v hv y hy
    obtain ⟨T, hT, he⟩ := hF v hv y hy
    exact ⟨T, hT, tendsto_fst.eventually he⟩
  have hactual := hprod.tendsto_comp (hf x hx) hx tendsto_snd
  have hlimit : Tendsto (fun p : ι × α => f p.2) (l ×ˢ 𝓝[S] x) (𝓝 (f x)) :=
    (hf x hx).tendsto.comp tendsto_snd
  have hgt := (hg x hx).tendsto
  exact ((hgt.comp hlimit).prodMk_nhds (hgt.comp hactual)).mono_right (nhds_le_uniformity _)

/-- Composition of TWO varying locally uniformly convergent families. The
outer family is defined on the whole intermediate space, as for actual
retained pullbacks on the universal disc. -/
theorem prop52_locallyUniform_varying_composition
    {α β γ ι : Type*} [TopologicalSpace α] [UniformSpace β] [UniformSpace γ]
    {l : Filter ι} {S : Set α} {F : ι → β → γ} {f : β → γ}
    {G : ι → α → β} {g : α → β}
    (hF : TendstoLocallyUniformly F f l) (hf : Continuous f)
    (hG : TendstoLocallyUniformlyOn G g l S) (hg : ContinuousOn g S) :
    TendstoLocallyUniformlyOn (fun n x => F n (G n x)) (fun x => f (g x)) l S := by
  apply tendstoLocallyUniformlyOn_iff_forall_tendsto.mpr
  intro x hx
  have hGprod : TendstoLocallyUniformlyOn (fun p : ι × α => G p.1) g (l ×ˢ 𝓝[S] x) S := by
    intro v hv y hy
    obtain ⟨T, hT, he⟩ := hG v hv y hy
    exact ⟨T, hT, tendsto_fst.eventually he⟩
  have hGactual := hGprod.tendsto_comp (hg x hx) hx tendsto_snd
  have hFprod : TendstoLocallyUniformly (fun p : ι × α => F p.1) f (l ×ˢ 𝓝[S] x) := by
    intro v hv y
    obtain ⟨T, hT, he⟩ := hF v hv y
    exact ⟨T, hT, tendsto_fst.eventually he⟩
  have hactual := hFprod.tendsto_comp hf.continuousAt hGactual
  have hlimit : Tendsto (fun p : ι × α => f (g p.2)) (l ×ˢ 𝓝[S] x) (𝓝 (f (g x))) :=
    (hf.comp_continuousOn hg x hx).tendsto.comp tendsto_snd
  exact (hlimit.prodMk_nhds hactual).mono_right (nhds_le_uniformity _)
end MCWDClassification


