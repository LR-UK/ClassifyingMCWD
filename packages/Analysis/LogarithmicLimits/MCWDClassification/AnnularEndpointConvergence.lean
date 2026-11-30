module
public import MCWDClassification.DiscAutomorphismActionCompactness
public import MCWDClassification.DiscLocallyUniformConvergence
public import Mathlib.Topology.UniformSpace.UniformApproximation

@[expose] public section
open Set Filter Metric AreaDeficit.Surfaces
open scoped Topology
namespace MCWDClassification

/-- The actual moving endpoint in Theorem 4.7 converges uniformly in any
continuous translation coordinate on each compact disc set. Compactness
and local uniform convergence control G_n(gamma_n(z)) simultaneously. -/
theorem coordinate_nearIdentity_deck_tendstoUniformlyOn
    (G : ℕ → unitDisc → unitDisc) (hG : TendstoLocallyUniformly G id atTop)
    (e : ℕ → DiscAut) (he : Tendsto e atTop (𝓝 1))
    (φ : unitDisc → ℂ) (hφ : Continuous φ)
    (K : Set unitDisc) (hK : IsCompact K) :
    TendstoUniformlyOn (fun n z => φ (G n ((e n).val z))) φ atTop K := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  by_contra hnot
  obtain ⟨k, hk, hbad⟩ := extraction_of_frequently_atTop (not_eventually.mp hnot)
  have hex : ∀ n, ∃ z ∈ K, ¬ dist (φ z) (φ (G (k n) ((e (k n)).val z))) < ε := by
    intro n
    simpa only [not_forall, exists_prop] using hbad n
  choose z hz hfail using hex
  obtain ⟨a, ha, j, hj, hza⟩ := hK.tendsto_subseq hz
  have hkj : Tendsto (fun n => k (j n)) atTop atTop := hk.tendsto_atTop.comp hj.tendsto_atTop
  have ht : Tendsto (fun n => (e (k (j n))).val (z (j n))) atTop (𝓝 a) :=
    (continuous_discAut_apply.tendsto (1, a)).comp ((he.comp hkj).prodMk_nhds hza)
  have hGs : TendstoLocallyUniformly (fun n => G (k (j n))) id atTop := by
    intro u hu x
    obtain ⟨t, htx, htu⟩ := hG u hu x
    exact ⟨t, htx, hkj.eventually htu⟩
  have hv := hφ.continuousAt.tendsto.comp (hGs.tendsto_comp continuous_id.continuousAt ht)
  have hw := hφ.continuousAt.tendsto.comp hza
  have hd : Tendsto (fun n => dist (φ (z (j n)))
      (φ (G (k (j n)) ((e (k (j n))).val (z (j n)))))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, id_eq, dist_self] using hw.dist hv
  obtain ⟨n, hn⟩ := (hd.eventually (gt_mem_nhds hε)).exists
  exact hfail (j n) hn

/-- Both endpoint families in Theorem 4.7 have the same uniform coordinate
limit on compact sets. -/
theorem annular_endpoint_coordinates_tendstoUniformlyOn
    (G : ℕ → unitDisc → unitDisc) (hG : TendstoLocallyUniformly G id atTop)
    (e : ℕ → DiscAut) (he : Tendsto e atTop (𝓝 1))
    (φ : unitDisc → ℂ) (hφ : Continuous φ)
    (K : Set unitDisc) (hK : IsCompact K) :
    TendstoUniformlyOn (fun n z => φ (G n z)) φ atTop K ∧
    TendstoUniformlyOn (fun n z => φ (G n ((e n).val z))) φ atTop K := by
  refine ⟨?_, coordinate_nearIdentity_deck_tendstoUniformlyOn G hG e he φ hφ K hK⟩
  exact coordinate_nearIdentity_deck_tendstoUniformlyOn G hG (fun _ => 1)
    tendsto_const_nhds φ hφ K hK

end MCWDClassification
