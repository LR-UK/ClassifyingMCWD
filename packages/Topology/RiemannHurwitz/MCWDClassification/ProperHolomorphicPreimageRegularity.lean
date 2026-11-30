module
public import MCWDClassification.RegularJordanComplementaryCell
public import MCWDClassification.CompactOpenImageFrontier
public import MCWDClassification.JordanFrontierHomeomorph
public import MCWDClassification.JordanHoleSphereWitnesses
public import MCWDClassification.ProperHolomorphicSelectedBoundaries

@[expose] public section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Topology Schoenflies
namespace MCWDClassification

/-- Bolsch's source-regularity conclusion for the actual connected full
preimage. Target regularity, properness and regular Jordan boundary are
inputs; no source-hole witness or source-regularity assumption is made. -/
theorem proper_holomorphic_connected_full_preimage_regular
    {f : ℂ → ℂ} (U V : TopologicalSpace.Opens ℂ) (hm : MapsTo f U V)
    (hf : DifferentiableOn ℂ f U) (hp : IsProperMap (hm.restrict f U V))
    (ho : IsOpenMap (hm.restrict f U V)) (Ω : Set ℂ)
    (hΩo : IsOpen Ω) (hΩconn : IsConnected Ω)
    (hΩk : IsCompact (closure Ω)) (hΩV : closure Ω ⊆ V)
    (b : Finset (Set ℂ)) (hJb : ∀ C ∈ b, TauCeti.IsJordanCurve C)
    (hdb : ∀ C ∈ b, ∀ D ∈ b, C ≠ D → Disjoint C D)
    (hFb : frontier Ω = ⋃ C ∈ b, C)
    (hcrit : ∀ z ∈ U, f z ∈ frontier Ω → deriv f z ≠ 0)
    (hWconn : IsConnected ((U : Set ℂ) ∩ f ⁻¹' Ω))
    (hΩreg : ∀ x ∈ sphereComplement Ω, ∃ y ∈ sphereComplement (V : Set ℂ),
      y ∈ connectedComponentIn (sphereComplement Ω) x) :
    ∀ x ∈ sphereComplement ((U : Set ℂ) ∩ f ⁻¹' Ω),
      ∃ y ∈ sphereComplement (U : Set ℂ),
        y ∈ connectedComponentIn (sphereComplement ((U : Set ℂ) ∩ f ⁻¹' Ω)) x := by
  classical
  let W := (U : Set ℂ) ∩ f ⁻¹' Ω
  obtain ⟨a, ha⟩ := hWconn.nonempty
  have hAeq : connectedComponentIn W a = W := Subset.antisymm
    (connectedComponentIn_subset W a)
    (hWconn.isPreconnected.subset_connectedComponentIn ha (Subset.rfl))
  obtain ⟨hWo, _, hWk, hWU, _, _, hmapF, _, s, c, _, hcs, hJs, hds, _, hFc, _⟩ :=
    proper_holomorphic_selected_component_jordan_boundary U V hm hf hp ho Ω hΩo hΩk hΩV
      b hJb hdb hFb hcrit ha
  change IsOpen (connectedComponentIn W a) at hWo
  change IsCompact (closure (connectedComponentIn W a)) at hWk
  change closure (connectedComponentIn W a) ⊆ U at hWU
  change MapsTo f (frontier (connectedComponentIn W a)) (frontier Ω) at hmapF
  change frontier (connectedComponentIn W a) = _ at hFc
  rw [hAeq] at hWo hWk hWU hmapF hFc
  let e := EremenkosConjecture.complexPlaneHomeomorph
  have hback (S : Set ℂ) : e.symm '' (e '' S) = S := by
    rw [← image_comp, e.symm_comp_self, image_id]
  obtain ⟨p, _, hJp, hdp, hFp⟩ := exists_finite_jordan_frontier_homeomorph e Ω b hJb hdb hFb
  have hΩpo : IsOpen (e '' Ω) := e.isOpenMap Ω hΩo
  have hΩpc : IsConnected (e '' Ω) := hΩconn.image e e.continuous.continuousOn
  have hΩpk : IsCompact (closure (e '' Ω)) := by
    rw [← e.image_closure]
    exact hΩk.image e.continuous
  obtain ⟨D, hDp, t, htp, _, _, hCS, hfilled, hcell, _, hFΩ, _⟩ :=
    exists_bounded_jordan_domain_decomposition hΩpo hΩpc hΩpk p hJp hdp hFp
  have hregp : ∀ x ∈ sphereComplement (e.symm '' (e '' Ω)),
      ∃ y ∈ sphereComplement (e.symm '' (e '' (V : Set ℂ))),
        y ∈ connectedComponentIn (sphereComplement (e.symm '' (e '' Ω))) x := by
    simpa only [hback] using hΩreg
  obtain ⟨q, _, hJq, hdq, hFq⟩ := exists_finite_jordan_frontier_homeomorph e W c
    (fun C hC => hJs C (hcs hC))
    (fun C hC E hE hne => hds C (hcs hC) E (hcs hE) hne) hFc
  have hWpo : IsOpen (e '' W) := e.isOpenMap W hWo
  have hWpc : IsConnected (e '' W) := hWconn.image e e.continuous.continuousOn
  have hWpk : IsCompact (closure (e '' W)) := by
    rw [← e.image_closure]
    exact hWk.image e.continuous
  obtain ⟨E, hEq, r, hrq, _, _, _, _, hWcell, _, _, _⟩ :=
    exists_bounded_jordan_domain_decomposition hWpo hWpc hWpk q hJq hdq hFq
  have hwitness : ∀ C ∈ r, ∃ z ∈ C ∪ inside C, z ∉ e '' (U : Set ℂ) := by
    intro C hCr
    by_contra hnone
    have hCU : C ∪ inside C ⊆ e '' (U : Set ℂ) := by
      intro z hz
      by_contra hn
      exact hnone ⟨z, hz, hn⟩
    have hJC := hJq C (hrq hCr)
    let A : Set ℂ := e.symm '' inside C
    have hAo : IsOpen A := e.symm.isOpenMap _ (jordan_curve_isSeparating hJC).isOpen_inside
    have hAc : IsConnected A := (jordan_curve_isSeparating hJC).isConnected_inside.image
      e.symm e.symm.continuous.continuousOn
    have hAcl : closure A = e.symm '' (C ∪ inside C) := by
      rw [show A = e.symm '' inside C from rfl, ← e.symm.image_closure, closure_jordan_inside hJC]
    have hAk : IsCompact (closure A) := by
      rw [hAcl, ← closure_jordan_inside hJC]
      exact (jordan_curve_isSeparating hJC).isBounded_inside.isCompact_closure.image e.symm.continuous
    have hAU : closure A ⊆ U := by
      rw [hAcl]
      rintro _ ⟨z, hz, rfl⟩
      obtain ⟨w, hw, rfl⟩ := hCU hz
      simpa only [e.symm_apply_apply] using hw
    have hAoff : Disjoint A W := by
      apply disjoint_left.mpr
      rintro z ⟨w, hw, rfl⟩ hzW
      have hwW : w ∈ e '' W := ⟨e.symm w, hzW, e.apply_symm_apply w⟩
      rw [hWcell] at hwW
      exact hwW.2 (mem_iUnion₂.mpr ⟨C, hCr, Or.inr hw⟩)
    have hAF : frontier A ⊆ frontier W := by
      rw [show A = e.symm '' inside C from rfl, ← e.symm.image_frontier,
        (jordan_curve_isSeparating hJC).frontier_inside]
      rintro _ ⟨z, hz, rfl⟩
      have hzF : z ∈ frontier (e '' W) := hFq.symm ▸ mem_iUnion₂.mpr ⟨C, hrq hCr, hz⟩
      rw [← e.image_frontier] at hzF
      obtain ⟨w, hw, rfl⟩ := hzF
      simpa only [e.symm_apply_apply] using hw
    let O := f '' A
    let g : U → ℂ := fun x => f x
    have hgo : IsOpenMap g := V.isOpen.isOpenMap_subtype_val.comp ho
    have hOeq : O = g '' ((Subtype.val : U → ℂ) ⁻¹' A) := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨⟨x, hAU (subset_closure hx)⟩, hx, rfl⟩
      · rintro ⟨x, hx, rfl⟩
        exact ⟨x, hx, rfl⟩
    have hOo : IsOpen O := by
      rw [hOeq]
      exact hgo _ (hAo.preimage continuous_subtype_val)
    have hOc : IsConnected O := hAc.image f (hf.continuousOn.mono
      (fun x hx => hAU (subset_closure hx)))
    have hOcl : closure O ⊆ f '' closure A :=
      closure_image_subset_image_closure_of_compact hAk (hf.continuousOn.mono hAU)
    have hOk : IsCompact (closure O) :=
      (hAk.image_of_continuousOn (hf.continuousOn.mono hAU)).of_isClosed_subset isClosed_closure hOcl
    have hOV : closure O ⊆ (V : Set ℂ) := by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := hOcl hy
      exact hm (hAU hx)
    have hOd : Disjoint O Ω := by
      apply disjoint_left.mpr
      rintro y ⟨x, hx, rfl⟩ hyΩ
      exact disjoint_left.mp hAoff hx ⟨hAU (subset_closure hx), hyΩ⟩
    have hOF : frontier O ⊆ frontier Ω := by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := frontier_image_subset_image_frontier_of_compact_open
        hAk (hf.continuousOn.mono hAU) hOo hy
      exact hmapF (hAF hx)
    have hOpk : IsCompact (closure (e '' O)) := by
      rw [← e.image_closure]
      exact hOk.image e.continuous
    have hOpd : Disjoint (e '' O) (e '' Ω) := by
      apply disjoint_left.mpr
      rintro z ⟨x, hx, rfl⟩ ⟨y, hy, he⟩
      exact disjoint_left.mp hOd hx (e.injective he ▸ hy)
    have hOpF : frontier (e '' O) ⊆ frontier (e '' Ω) := by
      rw [← e.image_frontier, ← e.image_frontier]
      exact image_mono hOF
    apply regular_jordan_domain_bounded_complementary_cell_not_contained e.symm
      (hJp D hDp) t (fun C hC => hJp C (htp hC)) hCS hfilled hcell hFΩ
      (e.isOpenMap O hOo) (hOc.image e e.continuous.continuousOn) hOpk hOpd hOpF hregp
    rw [← e.image_closure]
    exact image_mono hOV
  have hregW := sphereComplement_regular_of_jordan_hole_witnesses e.symm (hJq E hEq) r
    (fun C hC => hJq C (hrq hC)) hwitness
  rw [← hWcell] at hregW
  change ∀ x ∈ sphereComplement (e.symm '' (e '' W)),
    ∃ y ∈ sphereComplement (e.symm '' (e '' (U : Set ℂ))),
      y ∈ connectedComponentIn (sphereComplement (e.symm '' (e '' W))) x at hregW
  simpa only [hback] using hregW

end MCWDClassification
