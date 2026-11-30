module
public import MCWDClassification.DeckLimitIntertwining

@[expose] public section
open Set Function Filter AreaDeficit.Surfaces
open scoped Topology
noncomputable section
namespace MCWDClassification

/-- Locally uniform convergence permits evaluation along a convergent
sequence of points, provided the limit map is continuous at the limit point. -/
theorem locallyUniform_tendsto_moving_point {X Y : Type*}
    [TopologicalSpace X] [UniformSpace Y]
    (g : ℕ → X → Y) (G : X → Y) (hg : TendstoLocallyUniformly g G atTop)
    (x : ℕ → X) (a : X) (hx : Tendsto x atTop (𝓝 a)) (hG : ContinuousAt G a) :
    Tendsto (fun n => g n (x n)) atTop (𝓝 (G a)) := by
  have hu := (tendstoLocallyUniformly_iff_forall_tendsto.mp hg a).comp
    (tendsto_id.prodMk hx)
  exact (hG.tendsto.comp hx).congr_uniformity hu

/-- A limiting intertwining relation for maps approaching identity forces
the propagated and original automorphism limits to coincide. -/
theorem discAut_limits_eq_of_nearIdentity_intertwining
    (g : ℕ → unitDisc → unitDisc) (hg : TendstoLocallyUniformly g id atTop)
    (γ e : ℕ → DiscAut) (A E : DiscAut)
    (hγ : Tendsto γ atTop (𝓝 A)) (he : Tendsto e atTop (𝓝 E))
    (hi : ∀ n x, (e n).val (g n x) = g n ((γ n).val x)) : E = A := by
  apply Subtype.ext
  apply Homeomorph.ext
  intro x
  have hx : Tendsto (fun n => g n x) atTop (𝓝 x) := by
    simpa only [id_eq] using
      (tendstoLocallyUniformlyOn_univ.mpr hg).tendsto_at (mem_univ x)
  have hleft := continuous_discAut_apply.continuousAt.tendsto.comp
    (he.prodMk_nhds hx)
  have hγx := (continuous_discAut_eval x).continuousAt.tendsto.comp hγ
  have hright := locallyUniform_tendsto_moving_point g id hg
    (fun n => (γ n).val x) (A.val x) hγx continuousAt_id
  apply tendsto_nhds_unique hleft
  exact hright.congr' (Eventually.of_forall fun n => (hi n x).symm)

end MCWDClassification
