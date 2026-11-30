module
public import MCWDClassification.MeromorphicLiftedCrosscutRealHalfLineCharts
public import MCWDClassification.CompactRealHalfLineSubdivisionValence

@[expose] public section
noncomputable section
open Set Metric MeasureTheory Filter Function
open scoped Topology
namespace WanderingDynamics.PlaneMeromorphicMap

/-- ACTUAL finite embedded ARC SUBDIVISION WITH DERIVED VERTEX VALENCE of the same compact lifted
crosscut carrier, retaining every derived target/circle endpoint candidate
as a vertex. Finite patches, parameter cuts and cross-patch intersections
are constructed from the derived real/half-line atlas. The explicit open
edge is B\V; no ambient-interior equality or finite subdivision/graph
premise is used. Connected-component intervals/no cycles remain separate. -/
theorem forwardComponent_fixed_arc_finite_subdivision_with_vertex_valence
    (f : PlaneMeromorphicMap) (hn : ¬ ∃ c, ∀ w, f.representative w = c)
    {z : ℂ} (hz : z ∈ f.fatouSet) (n : ℕ)
    {Ω : Set ℂ} (hΩ : IsOpen Ω) (hΩc : IsConnected Ω) (hΩk : IsCompact (closure Ω))
    (hΩV : closure Ω ⊆ f.forwardComponent z (n+1))
    (s : Finset (Set ℂ)) (hJ : ∀ B ∈ s,TauCeti.IsJordanCurve B)
    (hdis : ∀ B ∈ s,∀ D ∈ s,B ≠ D → Disjoint B D)
    (hfront : frontier Ω = ⋃ B ∈ s,B) (a : ℂ)
    (A P : Set ℂ) (hA : IsClosed A) (hAΩ : A ⊆ closure Ω) (hP : P.Finite)
    (hinterior : A \ P ⊆ Ω)
    (harcs : ∀ y ∈ A \ P,FunctionTheory.HasRegularAnalyticArcAt (A \ P) y)
    (havoid : Disjoint A
      (MCWDClassification.planeCriticalValues f.representative (f.forwardComponent z n)))
    (hPfront : A ∩ P ⊆ frontier Ω)
    (hstraight : ∀ y ∈ A ∩ P,∃ b : ℂ,y ≠ b ∧
      ∀ᶠ w in 𝓝 y,w ∈ A ↔ w ∈ segment ℝ y b) :
    ∃ N : Set ℝ,volume N = 0 ∧ (0 : ℝ) ∈ N ∧
      ∀ R,0 < R → R ∉ N →
        let W := (f.forwardComponent z n : Set ℂ) ∩ f.representative ⁻¹' Ω
        let C := connectedComponentIn (W ∩ ball (0 : ℂ) R) a
        let K := closure C ∩ f.representative ⁻¹' A
        let E := (K ∩ f.representative ⁻¹' P) ∪ (K ∩ sphere (0 : ℂ) R)
        IsCompact K ∧ E.Finite ∧ E ⊆ K ∧
        (∀ p ∈ K,p ∉ E → p ∈ C ∧ FunctionTheory.HasRegularAnalyticArcAt K p) ∧
        (∀ p : K,(p : ℂ) ∉ E → ∃ e : OpenPartialHomeomorph K ℝ,p ∈ e.source) ∧
        (∀ p : K,(p : ℂ) ∈ E → ∃ e : OpenPartialHomeomorph K NNReal,
          p ∈ e.source ∧ e p = 0) ∧
        (∀ p : K,(∃ e : OpenPartialHomeomorph K ℝ,p ∈ e.source) ∨
          (∃ e : OpenPartialHomeomorph K NNReal,p ∈ e.source ∧ e p = 0)) ∧
        ∃ (V : Finset K) (F : Finset (Set K)),
          E ⊆ (Subtype.val : K → ℂ) '' (V : Set K) ∧
          (∀ p : K,(p : ℂ) ∈ E → p ∈ V) ∧ (⋃ B ∈ F,B) = univ ∧
          (∀ B ∈ F,IsCompact B ∧ IsClosed B ∧ IsOpen (B \ (V : Set K)) ∧
            IsPreconnected (B \ (V : Set K)) ∧ closure (B \ (V : Set K)) = B ∧
            Disjoint (B \ (V : Set K)) (V : Set K) ∧
            frontier (B \ (V : Set K)) ⊆ (V : Set K) ∧
            ∃ (γ : ℝ → K) (p q : ℝ),p < q ∧ ContinuousOn γ (Icc p q) ∧ InjOn γ (Icc p q) ∧
              B = γ '' Icc p q ∧ B \ (V : Set K) = γ '' Ioo p q ∧
              frontier (B \ (V : Set K)) = {γ p,γ q} ∧
              γ p ≠ γ q ∧ γ p ∈ V ∧ γ q ∈ V) ∧
          (∀ B ∈ F,∀ D ∈ F,B ≠ D →
            Disjoint (B \ (V : Set K)) (D \ (V : Set K)) ∧ B ∩ D ⊆ (V : Set K)) ∧
          (∀ p ∈ V,(p : ℂ) ∈ E → ∃ B ∈ F,∀ D ∈ F,p ∈ D ↔ D = B) ∧
          (∀ p ∈ V,(p : ℂ) ∉ E → ∃ B ∈ F,∃ D ∈ F,B ≠ D ∧
            ∀ Q ∈ F,p ∈ Q ↔ Q = B ∨ Q = D) := by
  classical
  obtain ⟨N,hN,hzero,hgeometry⟩ :=
    f.forwardComponent_fixed_arc_real_halfline_charts hn hz n hΩ hΩc hΩk hΩV
      s hJ hdis hfront a A P hA hAΩ hP hinterior harcs havoid hPfront hstraight
  refine ⟨N,hN,hzero,?_⟩
  intro R hR hRN
  let W := (f.forwardComponent z n : Set ℂ) ∩ f.representative ⁻¹' Ω
  let C := connectedComponentIn (W ∩ ball (0 : ℂ) R) a
  let K := closure C ∩ f.representative ⁻¹' A
  let E := (K ∩ f.representative ⁻¹' P) ∪ (K ∩ sphere (0 : ℂ) R)
  obtain ⟨hK,hE,hEK,hregular,hreal,hhalf,hcharts⟩ := hgeometry R hR hRN
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let markers : Set K := (Subtype.val : K → ℂ) ⁻¹' E
  have hmarkers : markers.Finite := Set.Finite.preimage Subtype.val_injective.injOn hE
  let M : Finset K := hmarkers.toFinset
  obtain ⟨V,F,hMV,hcover,hcert,hpair,hrealVal,hhalfVal⟩ :=
    MCWDClassification.compact_real_halfline_finite_arc_subdivision_with_valence K hcharts M
  have hvertex : ∀ p : K,(p : ℂ) ∈ E → p ∈ V := by
    intro p hp
    exact hMV (hmarkers.mem_toFinset.mpr hp)
  have hEimage : E ⊆ (Subtype.val : K → ℂ) '' (V : Set K) := by
    intro p hp
    exact ⟨⟨p,hEK hp⟩,hvertex ⟨p,hEK hp⟩ hp,rfl⟩
  refine ⟨hK,hE,hEK,hregular,hreal,hhalf,hcharts,V,F,hEimage,hvertex,hcover,hcert,hpair,?_,?_⟩
  · intro p hp hpE
    obtain ⟨e,he,he0⟩ := hhalf p hpE
    exact hhalfVal p hp e he he0
  · intro p hp hpE
    obtain ⟨e,he⟩ := hreal p hpE
    exact hrealVal p hp e he

end WanderingDynamics.PlaneMeromorphicMap
