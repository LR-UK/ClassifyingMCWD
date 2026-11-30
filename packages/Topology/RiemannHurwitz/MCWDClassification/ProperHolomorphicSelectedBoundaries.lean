module
public import MCWDClassification.FiniteJordanFrontierSelection
public import MCWDClassification.RegularJordanPreimageComponents
public import MCWDClassification.ProperHolomorphicPreimageComponents

@[expose] public section
open Set Function Topology
noncomputable section
namespace MCWDClassification

/-- The boundary of an actual component over a relatively compact regular
Jordan-boundary target is a subfamily of the full pulled-back Jordan family.
The compact closure, neighbourhood holomorphicity, boundary mapping and
absence of boundary critical points required in Bolsch's Theorem E are
proved here for the actual component, rather than assumed. The RH formula
itself is not part of this supporting statement. -/
theorem proper_holomorphic_selected_component_jordan_boundary
    {f : ℂ → ℂ} (U V : TopologicalSpace.Opens ℂ) (hm : MapsTo f U V)
    (hf : DifferentiableOn ℂ f U) (hp : IsProperMap (hm.restrict f U V))
    (ho : IsOpenMap (hm.restrict f U V)) (Ω : Set ℂ) (hΩ : IsOpen Ω)
    (hΩc : IsCompact (closure Ω)) (hΩV : closure Ω ⊆ V)
    (s : Finset (Set ℂ)) (hJ : ∀ C ∈ s, TauCeti.IsJordanCurve C)
    (hdis : ∀ C ∈ s, ∀ D ∈ s, C ≠ D → Disjoint C D)
    (hΩfront : frontier Ω = ⋃ C ∈ s, C)
    (hreg : ∀ z ∈ U, f z ∈ frontier Ω → deriv f z ≠ 0)
    {a : ℂ} (ha : a ∈ (U : Set ℂ) ∩ f ⁻¹' Ω) :
    let A := connectedComponentIn ((U : Set ℂ) ∩ f ⁻¹' Ω) a
    IsOpen A ∧ IsConnected A ∧ IsCompact (closure A) ∧ closure A ⊆ U ∧
      AnalyticOnNhd ℂ f (closure A) ∧ MapsTo f A Ω ∧
      MapsTo f (frontier A) (frontier Ω) ∧
      (∀ z ∈ frontier A, deriv f z ≠ 0) ∧
      ∃ t r : Finset (Set ℂ),
        (U : Set ℂ) ∩ f ⁻¹' frontier Ω = ⋃ C ∈ t, C ∧ r ⊆ t ∧
        (∀ C ∈ t, TauCeti.IsJordanCurve C) ∧
        (∀ C ∈ t, ∀ D ∈ t, C ≠ D → Disjoint C D) ∧
        (∀ C ∈ t, C ⊆ U) ∧ frontier A = ⋃ C ∈ r, C ∧
        ∀ C ∈ t, ∀ z ∈ C,
          connectedComponentIn ((U : Set ℂ) ∩ f ⁻¹' frontier Ω) z = C := by
  let A := connectedComponentIn ((U : Set ℂ) ∩ f ⁻¹' Ω) a
  obtain ⟨hAo, hAc, hAcl, hclU, hmapF⟩ :=
    proper_holomorphic_preimage_component_properties U V hm hf hp Ω hΩ hΩc hΩV ha
  have hCV : ∀ C ∈ s, C ⊆ V := by
    intro C hCs z hzC
    apply hΩV
    apply frontier_subset_closure
    rw [hΩfront]
    exact mem_iUnion₂.mpr ⟨C, hCs, hzC⟩
  obtain ⟨t, hPt, hTJ, hTD, hTU, hTcomp⟩ :=
    finite_jordan_component_preimage_of_proper_open_holomorphic U V hm hf hp ho
      s hJ hCV hdis (fun z hz hzf => hreg z hz (hΩfront.symm ▸ hzf))
  have hP : (U : Set ℂ) ∩ f ⁻¹' frontier Ω = ⋃ C ∈ t, C := by
    rw [hΩfront]
    exact hPt
  have hfront : frontier A ⊆ ⋃ C ∈ t, C := by
    intro z hz
    rw [← hP]
    exact ⟨hclU (frontier_subset_closure hz), hmapF hz⟩
  have havoid : A ⊆ (⋃ C ∈ t, C)ᶜ := by
    intro z hz hzT
    have hzP : z ∈ (U : Set ℂ) ∩ f ⁻¹' frontier Ω := hP.symm ▸ hzT
    have hzΩ : f z ∈ Ω := (connectedComponentIn_subset _ _ hz).2
    exact hzP.2.2 (hΩ.interior_eq.symm ▸ hzΩ)
  obtain ⟨r, hrt, hAr⟩ := exists_frontier_subfamily_of_finite_jordan_family
    t hTJ hTD hAo havoid hfront
  refine ⟨hAo, hAc, hAcl, hclU, (hf.analyticOnNhd U.isOpen).mono hclU,
    (fun z hz => (connectedComponentIn_subset _ _ hz).2), hmapF,
    (fun z hz => hreg z (hclU (frontier_subset_closure hz)) (hmapF hz)),
    t, r, hP, hrt, hTJ, hTD, hTU, hAr, ?_⟩
  intro C hCt z hzC
  rw [hΩfront]
  exact hTcomp C hCt z hzC

end MCWDClassification
