module
public import MCWDClassification.MeromorphicPolygonalNetworkSourceDual
public import MCWDClassification.PolygonalNetworkPreArcPresentation
@[expose] public section
noncomputable section
open Set Function Filter Metric MeasureTheory Schoenflies
open scoped Topology Graph
namespace WanderingDynamics.PlaneMeromorphicMap
/-- The actual unordered polygonal target cuts themselves suffice for
one-radius source-network lifting. Ordered presentations and closedness
are DERIVED on the original carriers; no new cuts or source graph assumed. -/
theorem forwardComponent_geometric_polygonal_network_source_dual
    {ι : Type*} [Fintype ι]
    (f : PlaneMeromorphicMap) (hn : ¬ ∃ c,∀ w,f.representative w = c)
    {z : ℂ} (hz : z ∈ f.fatouSet) (n : ℕ)
    {Ω : Set ℂ} (hΩ : IsOpen Ω) (hΩc : IsConnected Ω) (hΩk : IsCompact (closure Ω))
    (hΩV : closure Ω ⊆ f.forwardComponent z (n+1))
    (s : Finset (Set ℂ)) (hJ : ∀ D ∈ s,TauCeti.IsJordanCurve D)
    (hdis : ∀ D ∈ s,∀ D' ∈ s,D ≠ D' → Disjoint D D')
    (hfront : frontier Ω = ⋃ D ∈ s,D) (a : ℂ)
    (ha : a ∈ (f.forwardComponent z n : Set ℂ) ∩ f.representative ⁻¹' Ω)
    (A : ι → Set ℂ) (hAΩ : ∀ i,A i ⊆ closure Ω)
    (p q : ι → ℂ)
    (hpoly : ∀ i,IsPolygonal (EremenkosConjecture.complexPlaneHomeomorph '' A i))
    (harc : ∀ i,IsArcBetween (EremenkosConjecture.complexPlaneHomeomorph '' A i)
      (EremenkosConjecture.complexPlaneHomeomorph (p i))
      (EremenkosConjecture.complexPlaneHomeomorph (q i)))
    (hinterior : ∀ i,A i \ {p i,q i} ⊆ Ω)
    (havoid : ∀ i,Disjoint (A i)
      (MCWDClassification.planeCriticalValues f.representative (f.forwardComponent z n)))
    (hends : ∀ i,p i ∈ frontier Ω ∧ q i ∈ frontier Ω)
    (hApair : Pairwise (Disjoint on A)) :
    ∃ N : Set ℝ,volume N = 0 ∧ (0 : ℝ) ∈ N ∧ ∀ R : ℝ,0 < R → R ∉ N → ‖a‖ < R →
      let W := (f.forwardComponent z n : Set ℂ) ∩ f.representative ⁻¹' Ω
      let C := connectedComponentIn (W ∩ ball (0 : ℂ) R) a
      let K := closure C ∩ f.representative ⁻¹' (⋃ i,A i)
      let H := EremenkosConjecture.complexPlaneHomeomorph
      IsOpen C ∧ IsConnected C ∧ IsCompact K ∧
      ∃ (T : ι → Finset (Set Plane)) (F : Finset (Set Plane)),
        (∀ i,(⋃ D ∈ T i,D) = H '' (closure C ∩ f.representative ⁻¹' A i)) ∧
        (⋃ D ∈ F,D) = H '' K ∧ (∀ D ∈ F,∃! i,D ∈ T i) ∧
        (∀ D ∈ F,∃ p q,p ≠ q ∧ IsArcBetween D p q ∧
          p ∈ H '' frontier C ∧ q ∈ H '' frontier C ∧ D \ {p,q} ⊆ H '' C) ∧
        (∀ D ∈ F,∀ D' ∈ F,D ≠ D' → Disjoint D D') ∧
        (∀ p ∈ K,p ∈ C → ∃ e : OpenPartialHomeomorph ℂ ℂ,
          p ∈ e.source ∧ e p = 0 ∧ ∀ w ∈ e.source,w ∈ K ↔ (e w).re = 0) ∧
        ∃ Q : Graph (Set C) (Set Plane),Q.Finite ∧ Q.Connected ∧
          V(Q) = connectedComponentIn ((Subtype.val : C → ℂ) ⁻¹' K)ᶜ ''
            ((Subtype.val : C → ℂ) ⁻¹' K)ᶜ ∧
          E(Q) = (F : Set (Set Plane)) ∧
          ∀ D S,Q.Inc D S ↔ D ∈ F ∧ S ∈ V(Q) ∧
            (Subtype.val : C → ℂ) ⁻¹' (H.symm '' D) ⊆ frontier S := by
  let H := EremenkosConjecture.complexPlaneHomeomorph
  obtain ⟨m,B,hB⟩ := MCWDClassification.polygonal_network_exists_preArc_presentations H A p q hpoly harc
  have hA (i : ι) : IsClosed (A i) := by
    have hb : H.symm '' (H '' A i) = A i := by simp only [image_image,H.symm_apply_apply,image_id']
    rw [← hb]
    exact ((harc i).isArc.isCompact.image H.symm.continuous).isClosed
  have h0 (i : ι) : H.symm ((B i).vertex 0) = p i := by rw [(hB i).2.1,H.symm_apply_apply]
  have h1 (i : ι) : H.symm ((B i).vertex (m i+1)) = q i := by rw [(hB i).2.2,H.symm_apply_apply]
  exact f.forwardComponent_polygonal_network_source_dual hn hz n hΩ hΩc hΩk hΩV
    s hJ hdis hfront a ha A hA hAΩ m B (fun i => (hB i).1)
    (fun i => by
      change A i \ {H.symm ((B i).vertex 0),H.symm ((B i).vertex (m i+1))} ⊆ Ω
      rw [h0 i,h1 i]
      exact hinterior i) havoid
    (fun i => by
      change H.symm ((B i).vertex 0) ∈ frontier Ω ∧ H.symm ((B i).vertex (m i+1)) ∈ frontier Ω
      rw [h0 i,h1 i]
      exact hends i) hApair
end WanderingDynamics.PlaneMeromorphicMap
