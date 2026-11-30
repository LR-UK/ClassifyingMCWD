module
public import MCWDClassification.CompactSourceWholeLayerIncidence
public import MCWDClassification.FiniteGivenRelativePeripheralSelection
public import MCWDClassification.MeromorphicNativePiecePhysicalImage
public import MCWDClassification.MeromorphicNetworkPieceTraceData
public import MCWDClassification.MeromorphicNativePieceLayerPhysicalSupport
@[expose] public section
noncomputable section
open Set Function Filter Metric Schoenflies MeasureTheory MCWDClassification
open scoped Topology BigOperators ENNReal unitInterval
open LeanEval.Topology.ClassificationOfSurfaces.Moise (PolygonalCircle)
namespace WanderingDynamics.PlaneMeromorphicMap

/-- Source-only peripheral certificate for the ACTUAL native source
piece. The finite exception is derived BEFORE any graph. Counts vanish
off the actual target cell; positive layers are global and their entire
frontiers are physical. The callback selects peripheral edges on ANY
retained graph avoiding the exception, preserving a given relative family. -/
theorem forwardComponent_native_piece_whole_peripheral_certificate
    (f : PlaneMeromorphicMap) (hn : ¬ ∃ c,∀ w,f.representative w = c)
    {z : ℂ} (hz : z ∈ f.fatouSet) (n : ℕ)
    {ι : Type*} [Fintype ι] {Ω : Set ℂ}
    (hΩ : IsOpen Ω) (hΩk : IsCompact (closure Ω))
    (hΩV : closure Ω ⊆ f.forwardComponent z (n+1))
    (s : Finset (Set ℂ)) (hJ : ∀ B ∈ s,TauCeti.IsJordanCurve B)
    (hdis : ∀ B ∈ s,∀ D ∈ s,B ≠ D → Disjoint B D)
    (hfront : frontier Ω = ⋃ B ∈ s,B)
    (hcircle : ∀ B ∈ s,∃ J : PolygonalCircle,
      J.carrier = EremenkosConjecture.complexPlaneHomeomorph '' B)
    (havoid : Disjoint (frontier Ω)
      (MCWDClassification.planeCriticalValues f.representative (f.forwardComponent z n)))
    (A : ι → Set ℂ) (p q : ι → ℂ)
    (hpoly : ∀ i,IsPolygonal (EremenkosConjecture.complexPlaneHomeomorph '' A i))
    (harc : ∀ i,IsArcBetween (EremenkosConjecture.complexPlaneHomeomorph '' A i)
      (EremenkosConjecture.complexPlaneHomeomorph (p i))
      (EremenkosConjecture.complexPlaneHomeomorph (q i)))
    (hinterior : ∀ i,A i \ {p i,q i} ⊆ Ω) (hpair : Pairwise (Disjoint on A))
    (hAavoid : ∀ i,Disjoint (A i)
      (MCWDClassification.planeCriticalValues f.representative (f.forwardComponent z n)))
    (a : ℂ) {R : ℝ} (hR : 0 < R)
    (hcritical : ∀ v ∈ (f.forwardComponent z n : Set ℂ),‖v‖ = R → deriv f.representative v ≠ 0)
    (hfinite : ∀ b : ℂ,(frontier ((f.forwardComponent z n : Set ℂ) ∩
      f.representative ⁻¹' connectedComponentIn (Ω \ ⋃ i,A i) b) ∩ sphere (0 : ℂ) R).Finite)
    (x : ℂ) (hx : x ∈ (connectedComponentIn ((((f.forwardComponent z n : Set ℂ) ∩ f.representative ⁻¹' Ω)) ∩ ball 0 R) a) \ (closure (connectedComponentIn ((((f.forwardComponent z n : Set ℂ) ∩ f.representative ⁻¹' Ω)) ∩ ball 0 R) a) ∩ f.representative ⁻¹' (⋃ i,A i)))
    (J : Finset (Set ℂ)) (hJsource : ∀ B ∈ J,TauCeti.IsJordanCurve B)
    (hdisSource : ∀ B ∈ J,∀ B' ∈ J,B ≠ B' → Disjoint B B')
    (hfrontSource : frontier (connectedComponentIn ((connectedComponentIn ((((f.forwardComponent z n : Set ℂ) ∩ f.representative ⁻¹' Ω)) ∩ ball 0 R) a) \ (closure (connectedComponentIn ((((f.forwardComponent z n : Set ℂ) ∩ f.representative ⁻¹' Ω)) ∩ ball 0 R) a) ∩ f.representative ⁻¹' (⋃ i,A i))) x) = ⋃ B ∈ J,B) :
    let U := (f.forwardComponent z n : Set ℂ)
    let C := connectedComponentIn ((U ∩ f.representative ⁻¹' Ω) ∩ ball 0 R) a
    let K := closure C ∩ f.representative ⁻¹' (⋃ i,A i)
    let D := connectedComponentIn (C \ K) x
    let Δ := connectedComponentIn (Ω \ ⋃ i,A i) (f.representative x)
    let S := f.representative '' frontier D
    let count := fibreMultiplicity f.representative D
    ∃ E : Set ℂ,E.Finite ∧
      (∀ y,y ∉ Δ → count y = 0) ∧
      (∀ k : ℕ,Δ ∩ {y | (k+1 : ℕ∞) ≤ count y} = {y | (k+1 : ℕ∞) ≤ count y} ∧
        frontier (Δ ∩ {y | (k+1 : ℕ∞) ≤ count y}) ⊆ S) ∧
      ∀ (V : Finset S) (G : Finset (Set S)),
        (∀ y : S,y.val ∈ E → y ∈ V) → (⋃ B ∈ G,B) = univ →
        (∀ B ∈ G,IsPreconnected (B \ (V : Set S))) →
        (∀ B ∈ G,((Subtype.val : S → ℂ) '' (B \ (V : Set S))).Nonempty) →
        (∀ B ∈ G,((Subtype.val : S → ℂ) '' (B \ (V : Set S))) ⊆ Δ ∨
          ((Subtype.val : S → ℂ) '' (B \ (V : Set S))) ⊆ frontier Δ) →
        ∀ (k : ℕ) (HR : Finset (Set S)),
          (∀ B ∈ HR,((Subtype.val : S → ℂ) '' (B \ (V : Set S))) ⊆ Δ) →
          let W := Δ ∩ {y | (k+1 : ℕ∞) ≤ count y}
          ∃ HP : Finset (Set S),HP ⊆ G ∧ Disjoint HR HP ∧
            (∀ B ∈ HP,((Subtype.val : S → ℂ) '' (B \ (V : Set S))) ⊆ frontier W) ∧
            (∀ B ∈ HP,((Subtype.val : S → ℂ) '' (B \ (V : Set S))) ⊆ frontier Δ) ∧
            ((frontier W \ Δ) \ ((Subtype.val : S → ℂ) '' (V : Set S))) ⊆
              ⋃ B ∈ HP,(Subtype.val : S → ℂ) '' (B \ (V : Set S)) := by
  classical
  let U := (f.forwardComponent z n : Set ℂ)
  let C := connectedComponentIn ((U ∩ f.representative ⁻¹' Ω) ∩ ball (0 : ℂ) R) a
  let K := closure C ∩ f.representative ⁻¹' (⋃ i,A i)
  let D := connectedComponentIn (C \ K) x
  let Δ := connectedComponentIn (Ω \ ⋃ i,A i) (f.representative x)
  let S := f.representative '' frontier D
  let count := fibreMultiplicity f.representative D
  let P := EremenkosConjecture.complexPlaneHomeomorph
  have hAc (i : ι) : IsClosed (A i) := by
    have heq : P.symm '' (P '' A i) = A i := P.symm_image_image _
    exact (heq ▸ ((harc i).isArc.isCompact.image P.symm.continuous)).isClosed
  have hA : IsClosed (⋃ i,A i) := isClosed_iUnion_of_finite hAc
  obtain ⟨DO,VO,hDO,hVO,hDc,_hΔc,hDk,hDreg,_hDU,hmap⟩ :=
    f.forwardComponent_network_piece_compact_regular_trace_data hn hz n hΩ hΩk hΩV a R
      (⋃ i,A i) hA x hx
  have hDo : IsOpen D := by simpa only [hDO] using DO.isOpen
  have hDconn : IsConnected D := by simpa only [hDO] using hDc
  have hDcompact : IsCompact (closure D) := by simpa only [hDO] using hDk
  have hDregular : closure D ⊆ f.regularSet := by simpa only [hDO] using hDreg
  have hΔo : IsOpen Δ := by simpa only [hVO] using VO.isOpen
  have hm : MapsTo f.representative D Δ := by simpa only [hDO,hVO] using hmap
  obtain ⟨T,E₀,_hT,hE₀,hTE,hsource,himage,_hrelimage⟩ :=
    f.forwardComponent_native_piece_physical_image_regular_off_finite hn hz n
      hΩ hΩk hΩV s hJ hdis hfront hcircle havoid A p q hpoly harc hinterior hpair
      hAavoid a hR hcritical hfinite x hx
  obtain ⟨E,hE,hInc⟩ := f.exists_compact_source_whole_layer_edge_incidence
    hn D hDo hDconn hDcompact hDregular J hJsource hdisSource hfrontSource
    T E₀ hE₀ hTE hsource himage
  have hzero (y : ℂ) (hy : y ∉ Δ) : count y = 0 := by
    apply fibreMultiplicity_eq_zero_of_empty
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro z hz
    exact hy (hz.2 ▸ hm hz.1)
  have hGlobal (k : ℕ) : Δ ∩ {y | (k+1 : ℕ∞) ≤ count y} = {y | (k+1 : ℕ∞) ≤ count y} ∧
      frontier (Δ ∩ {y | (k+1 : ℕ∞) ≤ count y}) ⊆ S := by
    constructor
    · simpa only [Nat.cast_succ] using positive_weighted_layer_eq_global
        (mapsTo_iff_image_subset.mp hm) (Nat.succ_pos k)
    · exact f.forwardComponent_native_piece_positive_layer_absolute_support
        hn hz n hΩ hΩk hΩV a R (⋃ i,A i) hA x hx k
  refine ⟨E,hE,hzero,hGlobal,?_⟩
  intro V G hEV hcover hconn hne hclass k HR hHR
  have hinc (B : Set S) (hB : B ∈ G) :
      ((Subtype.val : S → ℂ) '' (B \ (V : Set S))) ⊆
          frontier (Δ ∩ {y | (k+1 : ℕ∞) ≤ count y}) ∨
      Disjoint ((Subtype.val : S → ℂ) '' (B \ (V : Set S)))
          (frontier (Δ ∩ {y | (k+1 : ℕ∞) ≤ count y})) := by
    let edge := (Subtype.val : S → ℂ) '' (B \ (V : Set S))
    have hpre : IsPreconnected edge := (hconn B hB).image _ continuous_subtype_val.continuousOn
    have hsub : edge ⊆ S \ E := by
      rintro y ⟨p,hp,rfl⟩
      exact ⟨p.property,fun hpE => hp.2 (hEV p hpE)⟩
    have hh := hInc edge hpre hsub (k+1)
    simpa only [(hGlobal k).1] using hh
  exact finite_peripheral_selection_with_given_relative V G HR hΔo (hGlobal k).2
    hcover hne hinc hclass hHR
end WanderingDynamics.PlaneMeromorphicMap
