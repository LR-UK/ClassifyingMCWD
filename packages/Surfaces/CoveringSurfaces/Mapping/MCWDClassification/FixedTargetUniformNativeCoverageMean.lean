module
public import MCWDClassification.FixedTargetUniformNativeBoundaryMean
public import MCWDClassification.MeromorphicNativeBoundaryCoverageTrace
public import MCWDClassification.MeromorphicNativePieceRealArea
@[expose] public section
noncomputable section
open Set Function Filter Metric MeasureTheory Schoenflies
open scoped Topology Graph ENNReal NNReal BigOperators
attribute [local instance] Classical.propDecidable
namespace WanderingDynamics.PlaneMeromorphicMap
/-- FIXED-TARGET constants govern the SAME native piece REAL area versus
its ACTUAL ORIGINAL incident-edge coverage sum. Original boundary-fibre
counts, source integrability/area conversion, coverage weights and the mean
estimate are derived. Only ordinary layer curves/core/variation data remain;
no boundary-mean, graph charge or source area identity is a premise. -/
theorem fixed_target_uniform_native_original_coverage_mean_comparison
    (U : TopologicalSpace.Opens ℂ) (hcU : IsConnected (U : Set ℂ)) (hUk : IsCompact (closure (U : Set ℂ)))
    (b₀ : Finset (Set ℂ)) (hJ : ∀ B ∈ b₀,TauCeti.IsJordanCurve B)
    (hdis : ∀ B ∈ b₀,∀ B' ∈ b₀,B ≠ B' → Disjoint B B')
    (hfrontU : frontier (U : Set ℂ) = ⋃ B ∈ b₀,B)
    (T : Finset (frontier (U : Set ℂ))) (K K' : NNReal)
    (e : frontier (U : Set ℂ) → ℂ ≃ₜ ℂ) (V : frontier (U : Set ℂ) → Set ℂ) (δ : ℝ)
    (hK1 : 1 ≤ K) (hKi1 : 1 ≤ K') (hδ : 0 < δ)
    (hcharts : ∀ i ∈ T,LipschitzWith K (e i) ∧ LipschitzWith K' (e i).symm ∧
      IsOpen (V i) ∧ (∀ w ∈ V i,w ∈ frontier (U : Set ℂ) ↔ (e i w).im = 0) ∧
      (∀ w ∈ V i,w ∈ (U : Set ℂ) ↔ 0 < (e i w).im))
    (hcover : ∀ z ∈ frontier (U : Set ℂ),∃ i ∈ T,ball z δ ⊆ V i) :
    ∃ a : ℝ,0 < a ∧ ∃ b : ℝ,0 < b ∧
    ∀ {ι : Type*} [Fintype ι] (f : PlaneMeromorphicMap)
    (_hn : ¬ ∃ c,∀ w,f.representative w = c) {z : ℂ} (_hz : z ∈ f.fatouSet) (n : ℕ)
    (Ω : Set ℂ) (_hΩ : IsOpen Ω) (_hΩk : IsCompact (closure Ω))
    (_hΩV : closure Ω ⊆ f.forwardComponent z (n+1)) (a₀ : ℂ) (R : ℝ)
    (A : ι → Set ℂ) (p q : ι → ℂ)
    (_harc : ∀ i,IsArcBetween (EremenkosConjecture.complexPlaneHomeomorph '' A i)
      (EremenkosConjecture.complexPlaneHomeomorph (p i))
      (EremenkosConjecture.complexPlaneHomeomorph (q i)))
    (_havoid : ∀ i,Disjoint (A i)
      (MCWDClassification.planeCriticalValues f.representative (f.forwardComponent z n)))
    (_hApair : Pairwise (Disjoint on A)),
    let W := (f.forwardComponent z n : Set ℂ) ∩ f.representative ⁻¹' Ω
    let C := connectedComponentIn (W ∩ ball (0 : ℂ) R) a₀
    let K₀ := closure C ∩ f.representative ⁻¹' (⋃ i,A i)
    let H := EremenkosConjecture.complexPlaneHomeomorph
    ∀ (T₀ : ι → Finset (Set Plane)) (F : Finset (Set Plane)),
      (∀ i,(⋃ B ∈ T₀ i,B) = H '' (closure C ∩ f.representative ⁻¹' A i)) →
      (⋃ B ∈ F,B) = H '' K₀ → (∀ B ∈ F,∃ i,B ∈ T₀ i) →
      (∀ B ∈ F,∃ p q,p ≠ q ∧ IsArcBetween B p q ∧
        p ∈ H '' frontier C ∧ q ∈ H '' frontier C ∧ B \ {p,q} ⊆ H '' C) →
      (∀ B ∈ F,∀ B' ∈ F,B ≠ B' → Disjoint B B') →
      (∀ p ∈ K₀,p ∈ C → ∃ e : OpenPartialHomeomorph ℂ ℂ,
        p ∈ e.source ∧ e p = 0 ∧ ∀ w ∈ e.source,w ∈ K₀ ↔ (e w).re = 0) →
      ∀ Q : Graph (Set C) (Set Plane),
        V(Q) = connectedComponentIn ((Subtype.val : C → ℂ) ⁻¹' K₀)ᶜ ''
          ((Subtype.val : C → ℂ) ⁻¹' K₀)ᶜ →
        (∀ B S,Q.Inc B S ↔ B ∈ F ∧ S ∈ V(Q) ∧
          (Subtype.val : C → ℂ) ⁻¹' (H.symm '' B) ⊆ frontier S) →
        ∀ (x : ℂ) (hx : x ∈ C \ K₀),
          let D := connectedComponentIn (C \ K₀) x
          let S := connectedComponentIn ((Subtype.val : C → ℂ) ⁻¹' K₀)ᶜ (⟨x,hx.1⟩ : C)
          connectedComponentIn (Ω \ ⋃ j,A j) (f.representative x) = (U : Set ℂ) →
          ∀ i₀ : ι,
    ∃ N : ℕ,(∀ y,MCWDClassification.fibreMultiplicity f.representative D y ≤ (N : ℕ∞)) ∧
      (∀ j : ℕ,IsOpen {y ∈ (U : Set ℂ) | (j+1 : ℕ∞) ≤
        MCWDClassification.fibreMultiplicity f.representative D y}) ∧
      ∀ B : ℕ → ℕ → Set ℂ,
      (∀ j < N,∀ n,IsOpen (B j n)) → (∀ j < N,∀ n,B j n ⊆ (U : Set ℂ)) →
      (∀ j < N,∀ n,closure (B j n) ∩ (U : Set ℂ) ⊆
        {y ∈ (U : Set ℂ) | (j+1 : ℕ∞) ≤ MCWDClassification.fibreMultiplicity f.representative D y}) →
      (∀ j < N,∀ Q : Set ℂ,IsCompact Q →
        Q ⊆ {y ∈ (U : Set ℂ) | (j+1 : ℕ∞) ≤ MCWDClassification.fibreMultiplicity f.representative D y} →
        ∀ᶠ n in atTop,Q ⊆ B j n) →
      ∀ (I : ℕ → ℕ → Type) [∀ j n,Fintype (I j n)]
        (c : ∀ j n,I j n → MCWDClassification.ActualRelativeCurve (U : Set ℂ)) (L : ∀ j n,I j n → ℝ),
      (∀ j < N,∀ n i k,i ≠ k → Disjoint (c j n i).relativeCarrier (c j n k).relativeCarrier) →
      (∀ j < N,∀ n i,0 ≤ L j n i) →
      (∀ j < N,∀ n i,eVariationOn (fun t => NoWanderingDomains.stereoEmbed
        ((c j n i).trace t : OnePoint ℂ)) univ ≤ ENNReal.ofReal (L j n i)) →
      (∀ j < N,∀ n,(U : Set ℂ) \ (⋃ i,(c j n i).relativeCarrier) ⊆ B j n ∪ ((U : Set ℂ) \ closure (B j n))) →
      ∀ ℓ : ℕ → ℝ,(∀ j < N,Tendsto (fun n => ∑ i,L j n i) atTop (𝓝 (ℓ j))) →
      ∀ ζ d ν : ℂ,d ≠ 0 → ∀ r : ℝ,0 < r →
        (∀ s ∈ Icc (-r) r,ζ+s • d ∈ A i₀ ∩ frontier (U : Set ℂ)) →
        (∀ u ∈ Ioo (0 : ℝ) r,∀ s ∈ Icc (-r) r,ζ+u • ν+s • d ∈ (U : Set ℂ)) →
      ∀ t : ℕ → ℝ,Tendsto t atTop (𝓝 0) → (∀ j,t j ∈ Ioo (0 : ℝ) r) →
      |(∫ z in D,(NoWanderingDomains.sphericalDeriv
          (FunctionTheory.meromorphicSphereValue f.representative) z)^2) /
          (∫⁻ y in (U : Set ℂ),ENNReal.ofReal (4/(1+‖y‖^2)^2)).toReal -
        (∑ B ∈ (T₀ i₀).filter (fun B => Q.Inc B S),
          (MCWDClassification.affineSphericalTrace ζ d (Icc (-r) r)
            (f.representative '' (H.symm '' B))).toReal /
          (MCWDClassification.affineSphericalTrace ζ d (Icc (-r) r) univ).toReal)| ≤
        ((4*(a*Real.pi))/(∫⁻ y in (U : Set ℂ),ENNReal.ofReal (4/(1+‖y‖^2)^2)).toReal +
          b/(MCWDClassification.affineSphericalTrace ζ d (Icc (-r) r) univ).toReal) * ∑ j ∈ Finset.range N,ℓ j := by
  classical
  obtain ⟨a,ha,b,hb,hAll⟩ := fixed_target_uniform_native_original_boundary_mean_comparison
    U hcU hUk b₀ hJ hdis hfrontU T K K' e V δ hK1 hKi1 hδ hcharts hcover
  refine ⟨a,ha,b,hb,?_⟩
  intro ι inst f hn z hz n Ω hΩ hΩk hΩV a₀ R A p q harc havoid hApair
  dsimp only
  intro T₀ F hTi hF hlabels hproper hFpair haxis Q hQV hQInc
  let C := connectedComponentIn (((f.forwardComponent z n : Set ℂ) ∩ f.representative ⁻¹' Ω) ∩ ball 0 R) a₀
  let K₀ := closure C ∩ f.representative ⁻¹' (⋃ j,A j)
  have hAc (i : ι) : IsClosed (A i) := by
    let H := EremenkosConjecture.complexPlaneHomeomorph
    have he : H.symm '' (H '' A i) = A i := by simp only [image_image,H.symm_apply_apply,image_id']
    rw [←he]
    exact ((harc i).isArc.isCompact.image H.symm.continuous).isClosed
  have hA : IsClosed (⋃ i,A i) := isClosed_iUnion_of_finite hAc
  have hC : IsOpen C := ((f.forwardComponent_target_preimage_isOpen hz n hΩ).inter isOpen_ball).connectedComponentIn
  have hreg : closure C ⊆ f.regularSet :=
    (f.forwardComponent_compact_target_radial_cut_area hn hz n Ω hΩk hΩV a₀ R).2.1
  have hK : IsClosed K₀ := (f.analyticOnNhd_regularSet.continuousOn.mono hreg).preimage_isClosed_of_isClosed isClosed_closure hA
  obtain ⟨hE,_hcount⟩ := f.forwardComponent_native_labelled_boundary_fibre_exact hn hz n Ω hΩk hΩV a₀ R
    A p q harc havoid hApair hC hK T₀ F hTi hF hlabels hproper hFpair haxis Q hQV hQInc
  intro x hx
  change x ∈ C ∧ x ∉ K₀ at hx
  intro hCell i₀
  obtain ⟨N,hN,hOpen,hmean⟩ := hAll f hn hz n hΩ hΩk hΩV a₀ R A hA i₀ (havoid i₀) hE x hx hCell
  refine ⟨N,hN,hOpen,?_⟩
  intro B hB hBU hcl hcore I instI c L hpair hL hvar hcut ℓ hlen ζ d ν hd r hr hbase hshift t ht htinside
  have hError := hmean B hB hBU hcl hcore I c L hpair hL hvar hcut ℓ hlen
    ζ d ν hd r hr hbase hshift t ht htinside
  have hcov := f.forwardComponent_native_boundary_coverage_trace hn hz n Ω hΩk hΩV a₀ R
    A p q harc havoid hApair hC hK T₀ F hTi hF hlabels hproper hFpair haxis Q hQV hQInc
    x hx i₀ ζ d hd r hr (fun s hs => (hbase s hs).1)
  have hArea := f.forwardComponent_native_piece_spherical_lintegral_toReal_eq_integral hn hz n hΩk hΩV a₀ R (⋃ j,A j) x
  rw [hArea.2,hcov.2.2.2.1] at hError
  exact hError
end WanderingDynamics.PlaneMeromorphicMap
