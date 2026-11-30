module
public import MCWDClassification.ProperArcLabelledBoundaryFibreExact
public import MCWDClassification.MeromorphicLiftedArcInjectivity
public import MCWDClassification.MeromorphicGeometricNetworkSourceDual
@[expose] public section
noncomputable section
open Set Function Filter Metric MeasureTheory Schoenflies
open scoped Topology Graph
namespace WanderingDynamics.PlaneMeromorphicMap

/-- EXACT actual boundary-fibre cardinal equals the count of ORIGINAL
incident labelled edges whose ACTUAL images contain the target value.
Source arc injectivity, finite original endpoint exceptions and incidence
correspondence are derived. No properness, degree, full-cut coverage or
trace/side conclusion is assumed. ANY original literal T/F/Q is retained. -/
theorem forwardComponent_native_labelled_boundary_fibre_exact
    {ι : Type*} (f : PlaneMeromorphicMap)
    (hn : ¬ ∃ c,∀ w,f.representative w = c) {z : ℂ} (hz : z ∈ f.fatouSet) (n : ℕ)
    (Ω : Set ℂ) (hΩk : IsCompact (closure Ω))
    (hΩV : closure Ω ⊆ f.forwardComponent z (n+1)) (a : ℂ) (R : ℝ)
    (A : ι → Set ℂ) (p q : ι → ℂ)
    (harc : ∀ i,IsArcBetween (EremenkosConjecture.complexPlaneHomeomorph '' A i)
      (EremenkosConjecture.complexPlaneHomeomorph (p i))
      (EremenkosConjecture.complexPlaneHomeomorph (q i)))
    (havoid : ∀ i,Disjoint (A i)
      (MCWDClassification.planeCriticalValues f.representative (f.forwardComponent z n)))
    (hApair : Pairwise (Disjoint on A)) :
    let W := (f.forwardComponent z n : Set ℂ) ∩ f.representative ⁻¹' Ω
    let C := connectedComponentIn (W ∩ ball (0 : ℂ) R) a
    let K := closure C ∩ f.representative ⁻¹' (⋃ i,A i)
    let H := EremenkosConjecture.complexPlaneHomeomorph
    IsOpen C → IsClosed K →
    ∀ (T : ι → Finset (Set Plane)) (F : Finset (Set Plane)),
      (∀ i,(⋃ B ∈ T i,B) = H '' (closure C ∩ f.representative ⁻¹' A i)) →
      (⋃ B ∈ F,B) = H '' K → (∀ B ∈ F,∃ i,B ∈ T i) →
      (∀ B ∈ F,∃ p q,p ≠ q ∧ IsArcBetween B p q ∧
        p ∈ H '' frontier C ∧ q ∈ H '' frontier C ∧ B \ {p,q} ⊆ H '' C) →
      (∀ B ∈ F,∀ B' ∈ F,B ≠ B' → Disjoint B B') →
      (∀ p ∈ K,p ∈ C → ∃ e : OpenPartialHomeomorph ℂ ℂ,
        p ∈ e.source ∧ e p = 0 ∧ ∀ w ∈ e.source,w ∈ K ↔ (e w).re = 0) →
      ∀ Q : Graph (Set C) (Set Plane),
        V(Q) = connectedComponentIn ((Subtype.val : C → ℂ) ⁻¹' K)ᶜ ''
          ((Subtype.val : C → ℂ) ⁻¹' K)ᶜ →
        (∀ B S,Q.Inc B S ↔ B ∈ F ∧ S ∈ V(Q) ∧
          (Subtype.val : C → ℂ) ⁻¹' (H.symm '' B) ⊆ frontier S) →
        (f.representative '' (K ∩ frontier C)).Finite ∧
          ∀ (x : ℂ) (hx : x ∈ C \ K),
            let D := connectedComponentIn (C \ K) x
            let S := connectedComponentIn ((Subtype.val : C → ℂ) ⁻¹' K)ᶜ (⟨x,hx.1⟩ : C)
            ∀ i,∀ y ∈ A i,y ∉ f.representative '' (K ∩ frontier C) →
              (closure D ∩ f.representative ⁻¹' {y}).encard =
                ((Q.incidenceSet S ∩ (T i : Set (Set Plane)) ∩
                  {B | y ∈ f.representative '' (H.symm '' B)}).ncard : ℕ∞) := by
  dsimp only
  intro hC hK T F hTi hF hlabels hproper hFpair haxis Q hQV hQInc
  let W := (f.forwardComponent z n : Set ℂ) ∩ f.representative ⁻¹' Ω
  let C := connectedComponentIn (W ∩ ball (0 : ℂ) R) a
  let K := closure C ∩ f.representative ⁻¹' (⋃ i,A i)
  let H := EremenkosConjecture.complexPlaneHomeomorph
  have hBinj (B : Set Plane) (hBF : B ∈ F) : InjOn f.representative (H.symm '' B) := by
    obtain ⟨i,hBi⟩ := hlabels B hBF
    obtain ⟨v,w,_hvw,hBarc,_hv,_hw,_hint⟩ := hproper B hBF
    have hSarc : IsArcBetween (H '' (H.symm '' B)) (H (H.symm v)) (H (H.symm w)) := by
      simpa only [image_image,H.apply_symm_apply,image_id'] using hBarc
    have hSK : H.symm '' B ⊆ closure C ∩ f.representative ⁻¹' A i := by
      rintro u ⟨b,hbB,rfl⟩
      have hbimg : b ∈ H '' (closure C ∩ f.representative ⁻¹' A i) :=
        hTi i ▸ mem_iUnion₂.mpr ⟨B,hBi,hbB⟩
      obtain ⟨v,hv,hvb⟩ := hbimg
      have he : H.symm b = v := by rw [←hvb,H.symm_apply_apply]
      simpa only [he] using hv
    exact f.forwardComponent_lifted_embedded_arc_injective hn hz n Ω hΩk hΩV a R
      (A i) (H.symm '' B) (H.symm v) (H.symm w) (p i) (q i) (harc i) hSarc (havoid i) hSK
  exact MCWDClassification.proper_arc_network_labelled_boundary_fibre_exact H hC hK f.representative A rfl
    T F hTi hF hlabels hproper hFpair hApair hBinj haxis Q hQV hQInc

end WanderingDynamics.PlaneMeromorphicMap
