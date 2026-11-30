module
public import MCWDClassification.BothCellTargetMetricAtlas
public import MCWDClassification.OccupiedMetricAtlasMixedSeparator
@[expose] public section
noncomputable section
open Set Function Filter Metric MeasureTheory Schoenflies
open scoped Topology ENNReal NNReal BigOperators
open LeanEval.Topology.ClassificationOfSurfaces.Moise (PolygonalCircle)
namespace MCWDClassification
/-- The Ahlfors mixed spherical-area/ORIGINAL affine-trace separator applies
to EACH SAME actual target cell. All boundary/metric/cap data and constants
are DERIVED from the original polygonal target and actual two-cell cuts.
The ordinary actual relative curve/separation data remain explicit; no
source-piece normalization, canonical-layer decomposition or total-length
claim is smuggled into this target-base theorem. -/
theorem both_target_cells_actual_mixed_area_trace_separator
    {ι : Type*} [Fintype ι] {Ω : Set ℂ} (hΩ : IsOpen Ω) (hΩc : IsConnected Ω)
    (hΩk : IsCompact (closure Ω))
    (s : Finset (Set ℂ)) (hJ : ∀ C ∈ s,TauCeti.IsJordanCurve C)
    (hdis : ∀ C ∈ s,∀ D ∈ s,C ≠ D → Disjoint C D)
    (hfront : frontier Ω = ⋃ C ∈ s,C)
    (hPoly : ∀ C ∈ s,∃ J : PolygonalCircle,J.carrier = EremenkosConjecture.complexPlaneHomeomorph '' C)
    (A : ι → Set ℂ) (p q : ι → ℂ) (hAΩ : ∀ i,A i ⊆ closure Ω)
    (hpoly : ∀ i,IsPolygonal (EremenkosConjecture.complexPlaneHomeomorph '' A i))
    (harc : ∀ i,IsArcBetween (EremenkosConjecture.complexPlaneHomeomorph '' A i)
      (EremenkosConjecture.complexPlaneHomeomorph (p i)) (EremenkosConjecture.complexPlaneHomeomorph (q i)))
    (hinterior : ∀ i,A i \ {p i,q i} ⊆ Ω)
    (hends : ∀ i,p i ∈ frontier Ω ∧ q i ∈ frontier Ω)
    (hpair : Pairwise (Disjoint on A))
    (l u : ℂ) (hl : l ∈ Ω \ ⋃ i,A i) (hu : u ∈ Ω \ ⋃ i,A i)
    (hne : connectedComponentIn (Ω \ ⋃ i,A i) l ≠ connectedComponentIn (Ω \ ⋃ i,A i) u)
    (htraces : ∀ i,A i ⊆ frontier (connectedComponentIn (Ω \ ⋃ i,A i) l) ∩
      frontier (connectedComponentIn (Ω \ ⋃ i,A i) u)) :
    ∀ x ∈ ({l,u} : Set ℂ),
      let Δ := connectedComponentIn (Ω \ ⋃ i,A i) x
      IsOpen Δ ∧ IsConnected Δ ∧ IsCompact (closure Δ) ∧
      ∃ b : Finset (Set ℂ),(⋃ C ∈ b,C) = frontier Δ ∧
        (∀ C ∈ b,TauCeti.IsJordanCurve C) ∧
        (∀ C ∈ b,∀ D ∈ b,C ≠ D → Disjoint C D) ∧
    ∃ a : ℝ,0 < a ∧ ∃ b : ℝ,0 < b ∧
      ∀ (I : Type) [Fintype I] (c : I → ActualRelativeCurve Δ) (L : I → ℝ),
      (∀ i j,i ≠ j → Disjoint (c i).relativeCarrier (c j).relativeCarrier) →
      (∀ i,0 ≤ L i) →
      (∀ i,eVariationOn (fun t => NoWanderingDomains.stereoEmbed ((c i).trace t : OnePoint ℂ)) univ ≤
        ENNReal.ofReal (L i)) →
      ∀ A B : Set ℂ,IsOpen A → IsOpen B → Disjoint A B → A ⊆ Δ → B ⊆ Δ →
      Δ \ (⋃ i,(c i).relativeCarrier) ⊆ A ∪ B →
      ∀ x v : ℂ,v ≠ 0 → ∀ J : Set ℝ,
      ((∫⁻ z in A,ENNReal.ofReal (4/(1+‖z‖^2)^2)) ≤
          4 * (ENNReal.ofReal (a*(∑ i,L i)) * NNReal.pi) ∧
        affineSphericalTrace x v J A ≤ ENNReal.ofReal (b*(∑ i,L i))) ∨
      ((∫⁻ z in B,ENNReal.ofReal (4/(1+‖z‖^2)^2)) ≤
          4 * (ENNReal.ofReal (a*(∑ i,L i)) * NNReal.pi) ∧
        affineSphericalTrace x v J B ≤ ENNReal.ofReal (b*(∑ i,L i))) := by
  intro x hx
  dsimp only
  obtain ⟨hΔ,hΔc,hΔk,b,hb,hbJ,hbd,T,K,K',e,V,δ,hK1,hKi1,hδ,hcharts,hcover⟩ :=
    both_target_cells_derived_uniform_metric_atlas hΩ hΩc hΩk s hJ hdis hfront hPoly
      A p q hAΩ hpoly harc hinterior hends hpair l u hl hu hne htraces x hx
  refine ⟨hΔ,hΔc,hΔk,b,hb,hbJ,hbd,?_⟩
  exact occupied_metric_atlas_mixed_area_trace_separator hΔ hΔc
    (hΔk.isBounded.subset subset_closure) T K K' e V δ hK1 hKi1 hδ hcharts hcover

end MCWDClassification
