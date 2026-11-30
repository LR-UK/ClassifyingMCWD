module
public import MCWDClassification.AhlforsOriginalMeanPrincipalBound
public import MCWDClassification.MeromorphicNativeOriginalAreaMass
public import MCWDClassification.MeromorphicNativeUniformDefectBound
public import MCWDClassification.ActualAffineLabelledEdgeWeights
public import MCWDClassification.SourceDualPhysicalMarkCompatibility
@[expose] public section
noncomputable section
open Set Function Filter Metric MeasureTheory Schoenflies
open scoped Topology Graph ENNReal BigOperators
attribute [local instance] Classical.propDecidable
namespace WanderingDynamics.PlaneMeromorphicMap

/-- Assemble the SAME actual radial source area with original labelled
edge fractions and its native dual. Actual area masses, common global
weights, original graph Euler defect and physical/native mark agreement
are all derived. Remaining inputs are ordinary per-physical-piece local
mean comparisons and its ORIGINAL free-length budget, to be supplied by
the canonical-layer geometry; no principal estimate is a premise. -/
theorem forwardComponent_native_original_principal_of_piece_means
    {ι : Type*} [Fintype ι] (f : PlaneMeromorphicMap)
    (hn : ¬ ∃ c,∀ w,f.representative w = c)
    {z : ℂ} (hz : z ∈ f.fatouSet) (n : ℕ)
    {Ω : Set ℂ} (hΩ : IsOpen Ω) (hΩk : IsCompact (closure Ω))
    (hΩV : closure Ω ⊆ f.forwardComponent z (n+1)) {a : ℂ}
    (ha : a ∈ (f.forwardComponent z n : Set ℂ) ∩ f.representative ⁻¹' Ω)
    (hreg : ∀ x ∈ MCWDClassification.sphereComplement Ω,
      ∃ y ∈ MCWDClassification.sphereComplement (f.forwardComponent z (n+1) : Set ℂ),
        y ∈ connectedComponentIn (MCWDClassification.sphereComplement Ω) x)
    (hfinite : MCWDClassification.sphereConnectivity (f.forwardComponent z n : Set ℂ) < ⊤)
    {R : ℝ} (hR : 0 < R) (haR : ‖a‖ < R)
    (A : ι → Set ℂ)
    (hpoly : ∀ i,IsPolygonal (EremenkosConjecture.complexPlaneHomeomorph '' A i))
    (ζ d : ι → ℂ) (r : ι → ℝ) (hd : ∀ i,d i ≠ 0) (hr : ∀ i,0 < r i)
    (hq : 2 < Fintype.card ι) :
    let U := (f.forwardComponent z n : Set ℂ)
    let C := connectedComponentIn ((U ∩ f.representative ⁻¹' Ω) ∩ ball 0 R) a
    let K := closure C ∩ f.representative ⁻¹' (⋃ i,A i)
    let δ := NoWanderingDomains.sphericalDeriv (FunctionTheory.meromorphicSphereValue f.representative)
    let σ := fun y : ℂ => ENNReal.ofReal (4/(1+‖y‖^2)^2)
    ∀ (H : ℂ ≃ₜ Plane) (F : Finset (Set Plane)) (T : ι → Finset (Set Plane)),
      (∀ e ∈ F,∃! i,e ∈ T i) →
      (∀ x : frontier C,∃ e : OpenPartialHomeomorph (frontier C) ℝ,x ∈ e.source) →
      (⋃ B ∈ F,B) = H '' K →
      (∀ B ∈ F,∃ p q,p ≠ q ∧ IsArcBetween B p q ∧
        p ∈ H '' frontier C ∧ q ∈ H '' frontier C ∧ B \ {p,q} ⊆ H '' C) →
      (∀ B ∈ F,∀ D ∈ F,B ≠ D → Disjoint B D) →
      (∀ p ∈ K,p ∈ C → ∃ e : OpenPartialHomeomorph ℂ ℂ,
        p ∈ e.source ∧ e p = 0 ∧ ∀ w ∈ e.source,w ∈ K ↔ (e w).re = 0) →
      ∀ Q : Graph (Set C) (Set Plane),[Q.Finite] → Q.Connected →
        V(Q) = connectedComponentIn ((Subtype.val : C → ℂ) ⁻¹' K)ᶜ ''
          ((Subtype.val : C → ℂ) ⁻¹' K)ᶜ →
        E(Q) = (F : Set (Set Plane)) →
      ∀ (ℓ : Set C → ℝ) (L h : ℝ),0 ≤ h → (∀ S ∈ V(Q),0 ≤ ℓ S) →
        (∑ S ∈ Q.vertexFinset,ℓ S) ≤ L →
        (∀ x (hx : x ∈ C \ K),∀ i,
          |(∫ y in connectedComponentIn (C \ K) x,δ y^2)/
              (∫⁻ y in connectedComponentIn (Ω \ ⋃ j,A j) (f.representative x),σ y).toReal -
            (∑ B ∈ (T i).filter (fun B => Q.Inc B
              (connectedComponentIn ((Subtype.val : C → ℂ) ⁻¹' K)ᶜ (⟨x,hx.1⟩ : C))),
              (MCWDClassification.affineSphericalTrace (ζ i) (d i) (Icc (-r i) (r i))
                (f.representative '' (H.symm '' B))).toReal /
              (MCWDClassification.affineSphericalTrace (ζ i) (d i) (Icc (-r i) (r i)) univ).toReal)| ≤
            h*ℓ (connectedComponentIn ((Subtype.val : C → ℂ) ⁻¹' K)ᶜ (⟨x,hx.1⟩ : C))) →
        (∫ y in C,δ y^2) ≤
          12*(∫⁻ y in Ω,σ y).toReal*
            ((MCWDClassification.sphereConnectivity (f.forwardComponent z n : Set ℂ)).toNat : ℝ) +
          (∫⁻ y in Ω,σ y).toReal*(4*((Fintype.card ι : ℝ)*((Fintype.card ι : ℝ)-1)/((Fintype.card ι : ℝ)-2))+1)*h*L := by
  classical
  dsimp only
  intro H F T hlabels hcharts hcover hcuts hpair haxis Q inst hQ hQV hQE ℓ L h hh hℓ hlength hmean
  let U := (f.forwardComponent z n : Set ℂ)
  let C := connectedComponentIn ((U ∩ f.representative ⁻¹' Ω) ∩ ball 0 R) a
  let K := closure C ∩ f.representative ⁻¹' (⋃ i,A i)
  let δ := NoWanderingDomains.sphericalDeriv (FunctionTheory.meromorphicSphereValue f.representative)
  let σ := fun y : ℂ => ENNReal.ofReal (4/(1+‖y‖^2)^2)
  let : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨hP,x,Δ,e,M,hx,hΔ,_hTarget,he,hM,_hOff,_hMn,_hI,_hSum,harea⟩ :=
    f.forwardComponent_native_original_area_mass_dictionary hn hz n hΩ hΩk hΩV a R A hpoly Q hQV
  obtain ⟨_hD,_hTraceFin,label,w,_hl,_hli,_hzero,_hw,hbounds,hmeans⟩ :=
    MCWDClassification.exists_actual_original_affine_edge_weights (α := Set C)
      f.representative H F T hlabels ζ d r hd hr
  have hcompare (S : Set C) (hS : S ∈ V(Q)) (i : ι) :
      |M S-(∑ B ∈ Q.edgeFinset.filter (fun B => Q.Inc B S ∧ label B = i),w B)| ≤ h*ℓ S := by
    let v : V(Q) := ⟨S,hS⟩
    have hp := hx (e v)
    have hphysical : connectedComponentIn (C \ K) (x (e v)) = (Subtype.val : C → ℂ) '' S :=
      hp.2.trans (he v)
    have hmark : connectedComponentIn ((Subtype.val : C → ℂ) ⁻¹' K)ᶜ
        (⟨x (e v),hp.1.1⟩ : C) = S :=
      MCWDClassification.source_dual_component_eq_of_physical_mark S (x (e v)) hp.1 hphysical
    have hvalue : M S = (∫ y in connectedComponentIn (C \ K) (x (e v)),δ y^2)/
        (∫⁻ y in connectedComponentIn (Ω \ ⋃ j,A j) (f.representative (x (e v))),σ y).toReal := by
      rw [hM v,←hp.2,(hΔ (e v)).1]
    have hm := hmean (x (e v)) hp.1 i
    rw [hmark,←hvalue] at hm
    rw [hmeans Q hQE S i]
    exact hm
  have hdefect := f.forwardComponent_native_positive_defect_le_source_connectivity hn hz n hΩ ha
    hreg hfinite hR haR K H F hcharts hcover hcuts hpair haxis Q hQV hQE
  exact MCWDClassification.ahlfors_original_principal_bound_of_label_means Q hQ label w
    (fun B _ => (hbounds B).1) (fun B _ => (hbounds B).2) ℓ hℓ M h hh hq hcompare
    (∫ y in C,δ y^2) (∫⁻ y in Ω,σ y).toReal
    ((MCWDClassification.sphereConnectivity (f.forwardComponent z n : Set ℂ)).toNat : ℝ)
    L ENNReal.toReal_nonneg harea hdefect hlength
end WanderingDynamics.PlaneMeromorphicMap
