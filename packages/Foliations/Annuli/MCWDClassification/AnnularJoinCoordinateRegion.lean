module
public import MCWDClassification.AnnularCompactEndpointRegion
public import MCWDClassification.AnnularNontriviality

@[expose] public section
open Set Function Filter Metric AreaDeficit.Surfaces
open scoped Topology Manifold
namespace MCWDClassification

/-- A fixed larger open disc is eventually an injective coordinate region
containing the whole compact arc region and its deck translate. This supplies
the simultaneous region required at the endpoint join in lines 915--918. -/
theorem eventually_annular_join_coordinate_region
    (G : ℕ → unitDisc → unitDisc)
    (hG : ∀ n, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (G n))
    (hlim : TendstoLocallyUniformly G id atTop)
    (e : ℕ → DiscAut) (he : Tendsto e atTop (𝓝 1))
    (φ : ℂ → ℂ) (hφ : InjOn φ (ball (0 : ℂ) 1))
    {r R : ℝ} (hrR : r < R) (hR : R < 1) :
    IsOpen {z : unitDisc | ‖(z : ℂ)‖ < R} ∧
    ∀ᶠ n in atTop,
      InjOn (fun z : unitDisc => φ (G n z : ℂ)) {z | ‖(z : ℂ)‖ < R} ∧
      ∀ z : unitDisc, ‖(z : ℂ)‖ ≤ r →
        ‖(z : ℂ)‖ < R ∧ ‖((e n).val z : ℂ)‖ < R := by
  refine ⟨isOpen_lt (continuous_norm.comp continuous_subtype_val) continuous_const, ?_⟩
  let S := (r + R) / 2
  have hrS : r < S := by dsimp [S]; linarith
  have hSR : S < R := by dsimp [S]; linarith
  have hevent := eventually_deck_endpoints_in_norm_sublevel e he
    {z : unitDisc | ‖(z : ℂ)‖ ≤ r}
    (isCompact_disc_norm_sublevel r (hrR.trans hR)) hrS (fun z hz => hz)
  have hinj := eventually_disc_map_injOn_compact G hG hlim
    {z : unitDisc | ‖(z : ℂ)‖ ≤ R} (isCompact_disc_norm_sublevel R hR)
  filter_upwards [hevent, hinj] with n hn hi
  refine ⟨?_, ?_⟩
  · intro z hz w hw heq
    change ‖(z : ℂ)‖ < R at hz
    change ‖(w : ℂ)‖ < R at hw
    exact hi (show z ∈ {z : unitDisc | ‖(z : ℂ)‖ ≤ R} from hz.le)
      (show w ∈ {z : unitDisc | ‖(z : ℂ)‖ ≤ R} from hw.le)
      (Subtype.ext (hφ (G n z).property (G n w).property heq))
  · intro z hz
    exact ⟨hz.trans_lt hrR, (hn z hz).2.trans_lt hSR⟩

end MCWDClassification

