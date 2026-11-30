module
public import MCWDClassification.Prop52VaryingCoordinateComposition

@[expose] public section
open Set Function Filter
open scoped Topology Uniformity
noncomputable section
namespace MCWDClassification

/-- Varying composition needs outer convergence only on its OPEN limiting
domain, provided the limiting inner image is there. Actual finite maps may
use total extensions; eventual inclusion is derived by convergence/openness. -/
theorem prop52_locallyUniform_varying_composition_on_open
    {α β γ ι : Type*} [TopologicalSpace α] [UniformSpace β] [UniformSpace γ]
    {l : Filter ι} {S : Set α} {U : Set β} (hU : IsOpen U)
    {F : ι → β → γ} {f : β → γ} {G : ι → α → β} {g : α → β}
    (hF : TendstoLocallyUniformlyOn F f l U) (hf : ContinuousOn f U)
    (hG : TendstoLocallyUniformlyOn G g l S) (hg : ContinuousOn g S)
    (hgU : MapsTo g S U) :
    TendstoLocallyUniformlyOn (fun n x => F n (G n x)) (fun x => f (g x)) l S := by
  apply tendstoLocallyUniformlyOn_iff_forall_tendsto.mpr
  intro x hx
  have hGprod : TendstoLocallyUniformlyOn (fun p : ι × α => G p.1) g (l ×ˢ 𝓝[S] x) S := by
    intro v hv y hy
    obtain ⟨T, hT, he⟩ := hG v hv y hy
    exact ⟨T, hT, tendsto_fst.eventually he⟩
  have hGactual := hGprod.tendsto_comp (hg x hx) hx tendsto_snd
  have hGwithin : Tendsto (fun p : ι × α => G p.1 p.2)
      (l ×ˢ 𝓝[S] x) (𝓝[U] (g x)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hGactual, hGactual.eventually (hU.mem_nhds (hgU hx))⟩
  have hFprod : TendstoLocallyUniformlyOn (fun p : ι × α => F p.1) f (l ×ˢ 𝓝[S] x) U := by
    intro v hv y hy
    obtain ⟨T, hT, he⟩ := hF v hv y hy
    exact ⟨T, hT, tendsto_fst.eventually he⟩
  have hactual := hFprod.tendsto_comp (hf (g x) (hgU hx)) (hgU hx) hGwithin
  have hlimit : Tendsto (fun p : ι × α => f (g p.2)) (l ×ˢ 𝓝[S] x) (𝓝 (f (g x))) :=
    (hf.comp hg hgU x hx).tendsto.comp tendsto_snd
  exact (hlimit.prodMk_nhds hactual).mono_right (nhds_le_uniformity _)
end MCWDClassification
