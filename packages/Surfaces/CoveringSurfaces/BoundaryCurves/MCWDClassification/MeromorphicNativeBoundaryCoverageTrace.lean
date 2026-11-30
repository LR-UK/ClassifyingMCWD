module
public import MCWDClassification.MeromorphicNetworkLabelledBoundaryFibreExact
public import MCWDClassification.AffineFiniteCoverageTrace
@[expose] public section
noncomputable section
open Set Function Filter Metric MeasureTheory Schoenflies
open scoped Topology Graph ENNReal BigOperators
attribute [local instance] Classical.propDecidable
namespace WanderingDynamics.PlaneMeromorphicMap
/-- The SAME native sourcepiece boundary count is exactly the sum of
ORIGINAL affine traces of the ACTUAL covered edge images. Finite endpoint
exceptions, source regularity, image measurability, the pointwise coverage
bijection and positive finite normalization are all derived. Each normalized
edge weight is at most one. No properness, degree, trace, full-cut coverage
or one-sided inverse conclusion is a premise. -/
theorem forwardComponent_native_boundary_coverage_trace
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
        ∀ (x : ℂ) (hx : x ∈ C \ K) (i : ι) (w v : ℂ),v ≠ 0 →
          ∀ r : ℝ,0 < r → (∀ s ∈ Icc (-r) r,w+s • v ∈ A i) →
          let D := connectedComponentIn (C \ K) x
          let S := connectedComponentIn ((Subtype.val : C → ℂ) ⁻¹' K)ᶜ (⟨x,hx.1⟩ : C)
          let I := (T i).filter (fun B => Q.Inc B S)
          let L := MCWDClassification.affineSphericalTrace w v (Icc (-r) r) univ
          let B := ∫⁻ s in Icc (-r) r,
            ((closure D ∩ f.representative ⁻¹' {w+s • v}).encard : ℝ≥0∞)*
              ‖deriv (fun u : ℝ => NoWanderingDomains.stereoEmbed ((w+u • v : ℂ) : OnePoint ℂ)) s‖ₑ
          B = ∑ e ∈ I,MCWDClassification.affineSphericalTrace w v (Icc (-r) r)
              (f.representative '' (H.symm '' e)) ∧
          B ≠ ∞ ∧
          B/L = ∑ e ∈ I,MCWDClassification.affineSphericalTrace w v (Icc (-r) r)
              (f.representative '' (H.symm '' e))/L ∧
          B.toReal/L.toReal = ∑ e ∈ I,
            (MCWDClassification.affineSphericalTrace w v (Icc (-r) r)
              (f.representative '' (H.symm '' e))).toReal/L.toReal ∧
          ∀ e ∈ I,MCWDClassification.affineSphericalTrace w v (Icc (-r) r)
              (f.representative '' (H.symm '' e)) ≠ ∞ ∧
            MCWDClassification.affineSphericalTrace w v (Icc (-r) r)
              (f.representative '' (H.symm '' e))/L ≤ 1 := by
  dsimp only
  intro hC hK T F hTi hF hlabels hproper hFpair haxis Q hQV hQInc
  obtain ⟨hE,hExact⟩ := f.forwardComponent_native_labelled_boundary_fibre_exact hn hz n Ω hΩk hΩV a R A p q
    harc havoid hApair hC hK T F hTi hF hlabels hproper hFpair haxis Q hQV hQInc
  intro x hx i w v hv r hr hbase
  let W := (f.forwardComponent z n : Set ℂ) ∩ f.representative ⁻¹' Ω
  let C := connectedComponentIn (W ∩ ball (0 : ℂ) R) a
  let K := closure C ∩ f.representative ⁻¹' (⋃ i,A i)
  let H := EremenkosConjecture.complexPlaneHomeomorph
  let D := connectedComponentIn (C \ K) x
  let S := connectedComponentIn ((Subtype.val : C → ℂ) ⁻¹' K)ᶜ (⟨x,hx.1⟩ : C)
  let I := (T i).filter (fun B => Q.Inc B S)
  let V := fun B : Set Plane => f.representative '' (H.symm '' B)
  let m := fun y : ℂ => (closure D ∩ f.representative ⁻¹' {y}).encard
  let E := f.representative '' (K ∩ frontier C)
  have hreg : closure C ⊆ f.regularSet :=
    (f.forwardComponent_compact_target_radial_cut_area hn hz n Ω hΩk hΩV a R).2.1
  have hV (B : Set Plane) (hBI : B ∈ I) : MeasurableSet (V B) := by
    have hinc : Q.Inc B S := (Finset.mem_filter.mp hBI).2
    have hBF : B ∈ F := ((hQInc B S).mp hinc).1
    obtain ⟨u,v,_huv,hBarc,_hu,_hv,_hint⟩ := hproper B hBF
    have hcompact : IsCompact (H.symm '' B) := hBarc.isArc.isCompact.image H.symm.continuous
    have hsub : H.symm '' B ⊆ closure C := by
      rintro t ⟨b,hb,rfl⟩
      have himg : b ∈ H '' K := hF ▸ mem_iUnion₂.mpr ⟨B,hBF,hb⟩
      obtain ⟨u,hu,hub⟩ := himg
      have he : H.symm b = u := by rw [←hub,H.symm_apply_apply]
      simpa only [he] using hu.1
    exact (hcompact.image_of_continuousOn
      (f.analyticOnNhd_regularSet.continuousOn.mono (hsub.trans hreg))).isClosed.measurableSet
  have hcount : ∀ s ∈ Icc (-r) r,w+s • v ∉ E →
      m (w+s • v) = ((I.filter (fun B => w+s • v ∈ V B)).card : ℕ∞) := by
    intro s hs hsE
    have heq := hExact x hx i (w+s • v) (hbase s hs) hsE
    have hset : Q.incidenceSet S ∩ (T i : Set (Set Plane)) ∩
        {B | w+s • v ∈ V B} = ((I.filter (fun B => w+s • v ∈ V B)) : Set (Set Plane)) := by
      ext B
      simp only [I,mem_inter_iff,mem_ofPred_eq,Finset.mem_coe,Finset.mem_filter,Graph.mem_incidenceSet]
      tauto
    change m (w+s • v) = ((Q.incidenceSet S ∩ (T i : Set (Set Plane)) ∩ {B | w+s • v ∈ V B}).ncard : ℕ∞) at heq
    rw [hset,Set.ncard_coe_finset] at heq
    exact heq
  have hsum := MCWDClassification.affine_finite_coverage_trace_eq_sum I V hV m E hE w v hv _ measurableSet_Icc hcount
  obtain ⟨hnorm,hbounds⟩ := MCWDClassification.affine_finite_coverage_normalized_sum_and_bounds I V hV m E hE w v hv hr hcount
  have hfinite : (∫⁻ s in Icc (-r) r,(m (w+s • v) : ℝ≥0∞)*
      ‖deriv (fun u : ℝ => NoWanderingDomains.stereoEmbed ((w+u • v : ℂ) : OnePoint ℂ)) s‖ₑ) ≠ ∞ := by
    rw [hsum]
    exact ENNReal.sum_ne_top.mpr (fun B hBI => (hbounds B hBI).1)
  refine ⟨hsum,hfinite,hnorm,?_,hbounds⟩
  rw [hsum,ENNReal.toReal_sum (fun B hBI => (hbounds B hBI).1),Finset.sum_div]
end WanderingDynamics.PlaneMeromorphicMap
