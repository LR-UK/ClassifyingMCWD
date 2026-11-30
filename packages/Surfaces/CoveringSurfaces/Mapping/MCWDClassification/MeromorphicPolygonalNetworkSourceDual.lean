module
public import MCWDClassification.MeromorphicPolygonalProperCrosscutComponents
public import MCWDClassification.FiniteDisjointProperArcNetworks
@[expose] public section
noncomputable section
open Set Function Filter Metric MeasureTheory Schoenflies
open scoped Topology Graph
namespace WanderingDynamics.PlaneMeromorphicMap
/-- ONE null-radius selection works simultaneously for EVERY original
polygonal target cut. At the SAME radius all actual lifted proper arcs
combine into the genuine connected source-piece dual of the WHOLE network.
No finite source family, graph, adjacency or Euler conclusion is an input. -/
theorem forwardComponent_polygonal_network_source_dual
    {ι : Type*} [Fintype ι]
    (f : PlaneMeromorphicMap) (hn : ¬ ∃ c,∀ w,f.representative w = c)
    {z : ℂ} (hz : z ∈ f.fatouSet) (n : ℕ)
    {Ω : Set ℂ} (hΩ : IsOpen Ω) (hΩc : IsConnected Ω) (hΩk : IsCompact (closure Ω))
    (hΩV : closure Ω ⊆ f.forwardComponent z (n+1))
    (s : Finset (Set ℂ)) (hJ : ∀ D ∈ s,TauCeti.IsJordanCurve D)
    (hdis : ∀ D ∈ s,∀ D' ∈ s,D ≠ D' → Disjoint D D')
    (hfront : frontier Ω = ⋃ D ∈ s,D) (a : ℂ)
    (ha : a ∈ (f.forwardComponent z n : Set ℂ) ∩ f.representative ⁻¹' Ω)
    (A : ι → Set ℂ) (hA : ∀ i,IsClosed (A i)) (hAΩ : ∀ i,A i ⊆ closure Ω)
    (m : ι → ℕ) (B : ∀ i,PreArc (m i))
    (htarget : ∀ i,EremenkosConjecture.complexPlaneHomeomorph '' A i = (B i).carrier)
    (hinterior : ∀ i,A i \ {EremenkosConjecture.complexPlaneHomeomorph.symm ((B i).vertex 0),
      EremenkosConjecture.complexPlaneHomeomorph.symm ((B i).vertex (m i+1))} ⊆ Ω)
    (havoid : ∀ i,Disjoint (A i)
      (MCWDClassification.planeCriticalValues f.representative (f.forwardComponent z n)))
    (hends : ∀ i,EremenkosConjecture.complexPlaneHomeomorph.symm ((B i).vertex 0) ∈ frontier Ω ∧
      EremenkosConjecture.complexPlaneHomeomorph.symm ((B i).vertex (m i+1)) ∈ frontier Ω)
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
  classical
  have hchoice (i : ι) := f.forwardComponent_polygonal_arc_proper_crosscut_components
    hn hz n hΩ hΩc hΩk hΩV s hJ hdis hfront a (A i) (hA i) (hAΩ i) (B i)
      (htarget i) (hinterior i) (havoid i) (hends i)
  choose N hN hzero hgeometry using hchoice
  let M : Set ℝ := {0} ∪ ⋃ i,N i
  refine ⟨M,measure_union_null (by simp) ((measure_iUnion_null_iff).mpr hN),
    Or.inl (mem_singleton _),?_⟩
  intro R hR hRM haR
  let W := (f.forwardComponent z n : Set ℂ) ∩ f.representative ⁻¹' Ω
  let C := connectedComponentIn (W ∩ ball (0 : ℂ) R) a
  let K := closure C ∩ f.representative ⁻¹' (⋃ i,A i)
  let Ki := fun i => closure C ∩ f.representative ⁻¹' A i
  let H := EremenkosConjecture.complexPlaneHomeomorph
  have hC : IsOpen C := ((f.forwardComponent_target_preimage_isOpen hz n hΩ).inter isOpen_ball).connectedComponentIn
  have haC : a ∈ C := mem_connectedComponentIn ⟨ha,by simpa only [mem_ball,dist_zero_right] using haR⟩
  have hCc : IsConnected C := ⟨⟨a,haC⟩,isPreconnected_connectedComponentIn⟩
  have hNi (i : ι) : R ∉ N i := fun h => hRM (Or.inr (mem_iUnion.mpr ⟨i,h⟩))
  have hdata (i : ι) : ∃ T : Finset (Set Plane),IsCompact (Ki i) ∧
      (⋃ D ∈ T,D) = H '' Ki i ∧
      (∀ D ∈ T,∃ p q,p ≠ q ∧ IsArcBetween D p q ∧
        p ∈ H '' frontier C ∧ q ∈ H '' frontier C ∧ D \ {p,q} ⊆ H '' C) ∧
      (∀ D ∈ T,∀ D' ∈ T,D ≠ D' → Disjoint D D') ∧
      ∀ p ∈ Ki i,p ∈ C → ∃ e : OpenPartialHomeomorph ℂ ℂ,
        p ∈ e.source ∧ e p = 0 ∧ ∀ w ∈ e.source,w ∈ Ki i ↔ (e w).re = 0 := by
    obtain ⟨hK,_hE,_hEK,_hinside,haxis,_hplaque,T,hcover,hcuts,hpair,_hcomp⟩ :=
      hgeometry i R hR (hNi i)
    refine ⟨T,hK,hcover,?_,hpair,?_⟩
    · intro D hD
      obtain ⟨p,q,hpq,harc,hp,hq,hint,_⟩ := hcuts D hD
      exact ⟨p,q,hpq,harc,hp,hq,hint⟩
    · intro p hp hpC
      apply haxis p hp
      intro hpE
      have hpW : p ∈ W := (connectedComponentIn_subset _ _ hpC).1
      have hpball : p ∈ ball (0 : ℂ) R := (connectedComponentIn_subset _ _ hpC).2
      rcases hpE with hpP | hpR
      · have hpfront : f.representative p ∈ frontier Ω := by
          rcases mem_insert_iff.mp hpP.2 with hh | hh
          · exact hh ▸ (hends i).1
          · exact mem_singleton_iff.mp hh ▸ (hends i).2
        exact (hΩ.frontier_eq ▸ hpfront).2 hpW.2
      · exact (ne_of_lt (show dist p 0 < R from hpball)) hpR.2
  choose T hKi hcover hcuts hpair haxis using hdata
  have hKpair : Pairwise (Disjoint on Ki) := by
    intro i j hij
    exact disjoint_left.mpr (fun p hp hq => disjoint_left.mp (hApair hij) hp.2 hq.2)
  have hKU : K = ⋃ i,Ki i := by
    ext p
    constructor
    · rintro ⟨hp,hf⟩
      obtain ⟨i,hi⟩ := mem_iUnion.mp hf
      exact mem_iUnion.mpr ⟨i,⟨hp,hi⟩⟩
    · intro hp
      obtain ⟨i,hi⟩ := mem_iUnion.mp hp
      exact ⟨hi.1,mem_iUnion.mpr ⟨i,hi.2⟩⟩
  obtain ⟨hK,F,hF,hlabels,hproper,hFp,hunionaxis⟩ :=
    MCWDClassification.finite_disjoint_proper_arc_network_union H C Ki hKi hKpair T hcover hcuts hpair haxis
  have hFk : (⋃ D ∈ F,D) = H '' K := by rwa [← hKU] at hF
  have hKaxis : ∀ p ∈ K,p ∈ C → ∃ e : OpenPartialHomeomorph ℂ ℂ,
      p ∈ e.source ∧ e p = 0 ∧ ∀ w ∈ e.source,w ∈ K ↔ (e w).re = 0 := by
    rwa [← hKU] at hunionaxis
  have hdual := MCWDClassification.exists_connected_dual_graph_of_axis_proper_arcs H hC hCc F hFk hproper hKaxis
  have hKtotal : IsCompact K := by rwa [← hKU] at hK
  exact ⟨hC,hCc,hKtotal,T,F,hcover,hFk,hlabels,hproper,hFp,hKaxis,hdual⟩
end WanderingDynamics.PlaneMeromorphicMap
