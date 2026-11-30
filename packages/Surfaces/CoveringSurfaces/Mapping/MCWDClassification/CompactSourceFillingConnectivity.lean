module
public import MCWDClassification.RegularSourceFillingHoleWitnesses
public import MCWDClassification.RegularJordanExhaustion
public import MCWDClassification.PlaneOpenExhaustionConnectivityBound
public import MCWDClassification.JordanFrontierHomeomorph
@[expose] public section
noncomputable section
open Set Function Schoenflies
namespace MCWDClassification
/-- Compact source filling gives the ACTUAL spherical connectivity bound.
Use the existing regular Jordan exhaustion of G, transfer its genuine hole
witnesses to U, then pass to the existing compact-complement cofinal bound.
No source-connectivity or properness premise is hidden in the filling data. -/
theorem sphereConnectivity_le_of_compact_source_filling
    {G U : Set ℂ} (hG : IsOpen G) (hGc : IsConnected G) (hGU : G ⊆ U)
    (hfill : ∀ A : Set ℂ,IsOpen A → IsConnected A → IsCompact (closure A) →
      closure A ⊆ U → frontier A ⊆ G → closure A ⊆ G) :
    sphereConnectivity G ≤ sphereConnectivity U := by
  classical
  obtain ⟨Ω,b,hmono,hunion,hdata,_hnest,_hcofinal⟩ :=
    exists_regular_jordan_exhaustion_containing_compacts hG hGc
      (N := ∅) countable_empty (fun _ => ∅) (fun _ => isCompact_empty) (fun _ => empty_subset _)
  have hbound (n : ℕ) : sphereConnectivity (Ω n) ≤ sphereConnectivity U := by
    obtain ⟨hΩo,hΩc,hΩk,hΩG,_hseed,hJ,hdis,hfront,_havoid,hregG⟩ := hdata n
    let e := EremenkosConjecture.complexPlaneHomeomorph
    have hback (S : Set ℂ) : e.symm '' (e '' S) = S := by
      rw [←image_comp,e.symm_comp_self,image_id]
    obtain ⟨s,_hcard,hJs,hds,hFs⟩ := exists_finite_jordan_frontier_homeomorph e (Ω n) (b n) hJ hdis hfront
    have hPo : IsOpen (e '' Ω n) := e.isOpenMap _ hΩo
    have hPc : IsConnected (e '' Ω n) := hΩc.image e e.continuous.continuousOn
    have hPk : IsCompact (closure (e '' Ω n)) := by
      rw [←e.image_closure]
      exact hΩk.image e.continuous
    obtain ⟨D,hDs,t,hts,_hDt,_hst,hCS,hfilled,hcell,_hcl,hF,_hcard2⟩ :=
      exists_bounded_jordan_domain_decomposition hPo hPc hPk s hJs hds hFs
    have hclG : closure (e.symm '' (e '' Ω n)) ⊆ G := by
      simpa only [hback] using hΩG
    have hregG' : ∀ x ∈ sphereComplement (e.symm '' (e '' Ω n)),∃ y ∈ sphereComplement G,
        y ∈ connectedComponentIn (sphereComplement (e.symm '' (e '' Ω n))) x := by
      simpa only [hback] using hregG
    have hregU := regular_jordan_stage_witnesses_of_compact_source_filling e.symm
      (hJs D hDs) t (fun C hC => hJs C (hts hC)) hCS hfilled hcell hF hclG hregG' hfill
    rw [hback] at hregU
    exact sphereConnectivity_le_of_regular_complement_witnesses
      ((subset_closure.trans hΩG).trans hGU) (Subset.rfl) hregU
  exact (sphereConnectivity_le_iSup_of_open_exhaustion G Ω
    (fun n => (hdata n).1) hmono hunion).trans (iSup_le hbound)
end MCWDClassification
