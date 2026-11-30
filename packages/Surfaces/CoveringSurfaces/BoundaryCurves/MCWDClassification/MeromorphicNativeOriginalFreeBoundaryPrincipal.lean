module
public import MCWDClassification.MeromorphicNativeOriginalPrincipalBound
public import MCWDClassification.NativeOriginalCircleLengthSum
public import MCWDClassification.MeromorphicNativeFreeLengthAtMark
@[expose] public section
noncomputable section
open Set Function Filter Metric MeasureTheory Schoenflies
open scoped Topology Graph ENNReal BigOperators
attribute [local instance] Classical.propDecidable
namespace WanderingDynamics.PlaneMeromorphicMap

/-- SAME-radius principal estimate with NO graph charge or length-total
input. Literal native free-boundary charges, their finite REAL sum, and
their agreement with every actual physical sourcepiece are derived from
the original source Jordan/network geometry. The remaining ordinary
local mean estimate is expressed with that physical piece's own free
boundary, exactly the quantity supplied by canonical side-bank geometry. -/
theorem forwardComponent_native_original_principal_of_free_boundary_means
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
    (hAclosed : IsClosed (⋃ i,A i))
    (ζ d : ι → ℂ) (r : ι → ℝ) (hd : ∀ i,d i ≠ 0) (hr : ∀ i,0 < r i)
    (hq : 2 < Fintype.card ι) :
    let U := (f.forwardComponent z n : Set ℂ)
    let W := U ∩ f.representative ⁻¹' Ω
    let C := connectedComponentIn (W ∩ ball 0 R) a
    let K := closure C ∩ f.representative ⁻¹' (⋃ i,A i)
    let δ := NoWanderingDomains.sphericalDeriv (FunctionTheory.meromorphicSphereValue f.representative)
    let σ := fun y : ℂ => ENNReal.ofReal (4/(1+‖y‖^2)^2)
    let ρ := U.indicator (fun y => ENNReal.ofReal (δ y))
    let L := TauCeti.circleLIntegral ((frontier C ∩ W).indicator ρ) 0 R
    ∀ (H : ℂ ≃ₜ Plane) (F : Finset (Set Plane)) (T : ι → Finset (Set Plane)),
      (∀ B ∈ F,∃! i,B ∈ T i) →
      (∀ x : frontier C,∃ e : OpenPartialHomeomorph (frontier C) ℝ,x ∈ e.source) →
      (⋃ B ∈ F,B) = H '' K →
      (∀ B ∈ F,∃ p q,p ≠ q ∧ IsArcBetween B p q ∧
        p ∈ H '' frontier C ∧ q ∈ H '' frontier C ∧ B \ {p,q} ⊆ H '' C) →
      (∀ B ∈ F,∀ D ∈ F,B ≠ D → Disjoint B D) →
      (∀ p ∈ K,p ∈ C → ∃ e : OpenPartialHomeomorph ℂ ℂ,
        p ∈ e.source ∧ e p = 0 ∧ ∀ w ∈ e.source,w ∈ K ↔ (e w).re = 0) →
      ∀ b : Finset (Set ℂ),(∀ B ∈ b,TauCeti.IsJordanCurve B) →
        (∀ B ∈ b,∀ D ∈ b,B ≠ D → Disjoint B D) → frontier C = ⋃ B ∈ b,B →
      ∀ Q : Graph (Set C) (Set Plane),[Q.Finite] → Q.Connected →
        V(Q) = connectedComponentIn ((Subtype.val : C → ℂ) ⁻¹' K)ᶜ ''
          ((Subtype.val : C → ℂ) ⁻¹' K)ᶜ → E(Q) = (F : Set (Set Plane)) →
      ∀ h : ℝ,0 ≤ h → L < ∞ →
        (∀ x (hx : x ∈ C \ K),∀ i,
          |(∫ y in connectedComponentIn (C \ K) x,δ y^2)/
              (∫⁻ y in connectedComponentIn (Ω \ ⋃ j,A j) (f.representative x),σ y).toReal -
            (∑ B ∈ (T i).filter (fun B => Q.Inc B
              (connectedComponentIn ((Subtype.val : C → ℂ) ⁻¹' K)ᶜ (⟨x,hx.1⟩ : C))),
              (MCWDClassification.affineSphericalTrace (ζ i) (d i) (Icc (-r i) (r i))
                (f.representative '' (H.symm '' B))).toReal /
              (MCWDClassification.affineSphericalTrace (ζ i) (d i) (Icc (-r i) (r i)) univ).toReal)| ≤
            h*(TauCeti.circleLIntegral ((frontier (connectedComponentIn (C \ K) x) ∩
              f.representative ⁻¹' (connectedComponentIn (Ω \ ⋃ j,A j) (f.representative x))).indicator ρ) 0 R).toReal) →
        (∫ y in C,δ y^2) ≤ 12*(∫⁻ y in Ω,σ y).toReal*
          ((MCWDClassification.sphereConnectivity (f.forwardComponent z n : Set ℂ)).toNat : ℝ) +
          (∫⁻ y in Ω,σ y).toReal*
            (4*((Fintype.card ι : ℝ)*((Fintype.card ι : ℝ)-1)/((Fintype.card ι : ℝ)-2))+1)*h*L.toReal := by
  classical
  dsimp only
  intro H F T hlabels hcharts hcover hcuts hpair haxis b hJ hdis hfront Q inst hQ hQV hQE h hh hL hmean
  let U := (f.forwardComponent z n : Set ℂ)
  let W := U ∩ f.representative ⁻¹' Ω
  let C := connectedComponentIn (W ∩ ball 0 R) a
  let K := closure C ∩ f.representative ⁻¹' (⋃ i,A i)
  let δ := NoWanderingDomains.sphericalDeriv (FunctionTheory.meromorphicSphereValue f.representative)
  let ρ := U.indicator (fun y => ENNReal.ofReal (δ y))
  let L := TauCeti.circleLIntegral ((frontier C ∩ W).indicator ρ) 0 R
  have hW : IsOpen W := f.forwardComponent_target_preimage_isOpen hz n hΩ
  have hC : IsOpen C := (hW.inter isOpen_ball).connectedComponentIn
  have haC : a ∈ W ∩ ball (0 : ℂ) R := ⟨ha,by simpa only [mem_ball,dist_zero_right] using haR⟩
  have hCc : IsConnected C := isConnected_connectedComponentIn_iff.mpr haC
  obtain ⟨_hCk,hCreg,_harea⟩ := f.forwardComponent_compact_target_radial_cut_area hn hz n Ω hΩk hΩV a R
  have hK : IsClosed K := ((f.analyticOnNhd_regularSet.mono hCreg).continuousOn).preimage_isClosed_of_isClosed isClosed_closure hAclosed
  have hhits := MCWDClassification.proper_arc_network_frontier_inter_finite H hC F hcover hcuts
  have hweights := MCWDClassification.native_original_free_circle_length_sum hC hCc hK hW.measurableSet
    b hJ hdis hfront hhits Q hQV 0 hR ρ
  have hNonneg := (hweights.2 hL).2.1
  have hTotal := (hweights.2 hL).2.2
  let ℓ := fun S : Set C => (TauCeti.circleLIntegral
    (((frontier ((Subtype.val : C → ℂ) '' S) ∩ (frontier C ∩ W)) \ K).indicator ρ) 0 R).toReal
  apply f.forwardComponent_native_original_principal_of_piece_means hn hz n hΩ hΩk hΩV ha
    hreg hfinite hR haR A hpoly ζ d r hd hr hq H F T hlabels hcharts hcover hcuts hpair haxis
    Q hQ hQV hQE ℓ L.toReal h hh (fun S _ => hNonneg S) hTotal.le
  intro x hx i
  dsimp only [ℓ]
  rw [(f.forwardComponent_native_free_circle_length_at_mark hn hz n hΩ hΩk hΩV a R
    (⋃ i,A i) hAclosed x hx).2]
  exact hmean x hx i
end WanderingDynamics.PlaneMeromorphicMap
