module
public import MCWDClassification.PowerLevelConnectedness

@[expose] public section
open Set Function Filter
open scoped Topology
noncomputable section
namespace MCWDClassification

/-- Nonconstant germs remain nonconstant when read in an inverse chart. -/
theorem nonconstant_germ_comp_inverse_chart
    {M : Type*} [TopologicalSpace M] (q : M → ℂ)
    (e : OpenPartialHomeomorph M ℂ) (a : M) (ha : a ∈ e.source)
    (hnc : ¬ ∃ c : ℂ, q =ᶠ[𝓝 a] (fun _ => c)) :
    ¬ ∃ c : ℂ, (q ∘ e.symm) =ᶠ[𝓝 (e a)] (fun _ => c) := by
  rintro ⟨c, hc⟩
  apply hnc
  refine ⟨c, ?_⟩
  have hp := hc.comp_tendsto (e.continuousAt ha)
  filter_upwards [hp, e.open_source.mem_nhds ha] with x hx hxs
  simpa only [comp_apply, e.left_inv hxs] using hx

/-- Transfer the connected level-neighbourhood construction through an
actual surface chart. The scalar coordinate is read on the entire chart
source, so the resulting set is the surface level itself. -/
theorem exists_connected_level_neighbourhood_in_chart
    {M : Type*} [TopologicalSpace M] (u : M → ℝ)
    (e : OpenPartialHomeomorph M ℂ) (a : M) (ha : a ∈ e.source)
    (q : ℂ → ℂ) (hq : AnalyticAt ℂ q (e a))
    (hnc : ¬ ∃ c : ℂ, q =ᶠ[𝓝 (e a)] (fun _ => c))
    (hread : ∀ x ∈ e.source, u x = (q (e x)).im)
    (U : Set M) (hU : IsOpen U) (haU : a ∈ U) :
    ∃ V : Set M, IsOpen V ∧ a ∈ V ∧ V ⊆ U ∧
      IsConnected ({x | u x = u a} ∩ V) := by
  have hea : e a ∈ e.target := e.map_source ha
  have haO : e a ∈ e.target ∩ e.symm ⁻¹' U :=
    ⟨hea, by simpa only [Set.mem_preimage, e.left_inv ha] using haU⟩
  obtain ⟨W, hW, heaW, hWsub, hconn⟩ :=
    exists_connected_holomorphic_level_neighbourhood q (e a) hq hnc
      (e.target ∩ e.symm ⁻¹' U) (e.isOpen_inter_preimage_symm hU) haO
  let V := e.source ∩ e ⁻¹' W
  have hV : IsOpen V := e.isOpen_inter_preimage hW
  have haV : a ∈ V := ⟨ha, heaW⟩
  have hVU : V ⊆ U := by
    intro x hx
    have hu := (hWsub hx.2).2
    simpa only [Set.mem_preimage, e.left_inv hx.1] using hu
  refine ⟨V, hV, haV, hVU, ?_⟩
  have heq : {x | u x = u a} ∩ V =
      e.symm '' ({z : ℂ | (q z).im = (q (e a)).im} ∩ W) := by
    ext x
    constructor
    · rintro ⟨hx, hxs, hxW⟩
      refine ⟨e x, ⟨?_, hxW⟩, e.left_inv hxs⟩
      simpa only [Set.mem_ofPred_eq, hread x hxs, hread a ha] using hx
    · rintro ⟨z, ⟨hz, hzW⟩, rfl⟩
      have hzt := (hWsub hzW).1
      have hzs := e.map_target hzt
      refine ⟨?_, hzs, ?_⟩
      · change u (e.symm z) = u a
        rw [hread _ hzs, hread a ha, e.right_inv hzt]
        exact hz
      · change e (e.symm z) ∈ W
        simpa only [e.right_inv hzt] using hzW
  rw [heq]
  exact hconn.image e.symm (e.symm.continuousOn.mono (fun z hz => (hWsub hz.2).1))

end MCWDClassification
