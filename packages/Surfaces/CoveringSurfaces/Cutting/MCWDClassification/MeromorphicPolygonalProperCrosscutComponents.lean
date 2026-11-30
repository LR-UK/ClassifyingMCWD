module
public import MCWDClassification.MeromorphicPolygonalCrosscutIntervals
public import MCWDClassification.FullNamedPathEndpointDegrees
@[expose] public section
noncomputable section
open Set Metric MeasureTheory Filter Function Schoenflies unitInterval
open scoped Topology Graph
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1000000
namespace WanderingDynamics.PlaneMeromorphicMap

/-- The actual lifted polygonal-crosscut components are genuine PROPER
crosscuts of the SAME marked cut: distinct boundary endpoints, interior
inside C, and exactly those two points in the derived endpoint set E.
Finite disjointness, exact union and actual component identities are outputs.
All geometry comes from the original named drawing and endpoint degrees. -/
theorem forwardComponent_polygonal_arc_proper_crosscut_components
    (f : PlaneMeromorphicMap) (hn : ¬ ∃ c,∀ w,f.representative w = c)
    {z : ℂ} (hz : z ∈ f.fatouSet) (n : ℕ)
    {Ω : Set ℂ} (hΩ : IsOpen Ω) (hΩc : IsConnected Ω) (hΩk : IsCompact (closure Ω))
    (hΩV : closure Ω ⊆ f.forwardComponent z (n+1))
    (s : Finset (Set ℂ)) (hJ : ∀ D ∈ s,TauCeti.IsJordanCurve D)
    (hdis : ∀ D ∈ s,∀ D' ∈ s,D ≠ D' → Disjoint D D')
    (hfront : frontier Ω = ⋃ D ∈ s,D) (a : ℂ)
    (A : Set ℂ) (hA : IsClosed A) (hAΩ : A ⊆ closure Ω)
    {m : ℕ} (B : PreArc m)
    (htarget : EremenkosConjecture.complexPlaneHomeomorph '' A = B.carrier)
    (hinterior : A \ {EremenkosConjecture.complexPlaneHomeomorph.symm (B.vertex 0),
      EremenkosConjecture.complexPlaneHomeomorph.symm (B.vertex (m+1))} ⊆ Ω)
    (havoid : Disjoint A
      (MCWDClassification.planeCriticalValues f.representative (f.forwardComponent z n)))
    (hends : EremenkosConjecture.complexPlaneHomeomorph.symm (B.vertex 0) ∈ frontier Ω ∧
      EremenkosConjecture.complexPlaneHomeomorph.symm (B.vertex (m+1)) ∈ frontier Ω) :
    let H := EremenkosConjecture.complexPlaneHomeomorph
    let P := {H.symm (B.vertex 0),H.symm (B.vertex (m+1))}
    ∃ N : Set ℝ,volume N = 0 ∧ (0 : ℝ) ∈ N ∧
      ∀ R,0 < R → R ∉ N →
        let W := (f.forwardComponent z n : Set ℂ) ∩ f.representative ⁻¹' Ω
        let C := connectedComponentIn (W ∩ ball (0 : ℂ) R) a
        let K := closure C ∩ f.representative ⁻¹' A
        let E := (K ∩ f.representative ⁻¹' P) ∪ (K ∩ sphere (0 : ℂ) R)
        let H := EremenkosConjecture.complexPlaneHomeomorph
        IsCompact K ∧ E.Finite ∧ E ⊆ K ∧
        (∀ p ∈ K,p ∉ E → p ∈ C) ∧
        (∀ p ∈ K,p ∉ E → ∃ q : OpenPartialHomeomorph ℂ ℂ,p ∈ q.source ∧ q p = 0 ∧
          ∀ w ∈ q.source,w ∈ K ↔ (q w).re = 0) ∧
        (∀ p ∈ K,p ∉ E → Nonempty (MCWDClassification.TwoSidedCurvePlaque K p)) ∧
        ∃ T : Finset (Set Plane),(⋃ B ∈ T,B) = H '' K ∧
          (∀ B ∈ T,∃ p q,p ≠ q ∧ Schoenflies.IsArcBetween B p q ∧
            p ∈ H '' frontier C ∧ q ∈ H '' frontier C ∧
            B \ {p,q} ⊆ H '' C ∧ B ∩ H '' E = {p,q}) ∧
          (∀ B ∈ T,∀ D ∈ T,B ≠ D → Disjoint B D) ∧
          ∀ B ∈ T,∀ x ∈ B,connectedComponentIn (H '' K) x = B := by
  classical
  let H := EremenkosConjecture.complexPlaneHomeomorph
  let P : Set ℂ := {H.symm (B.vertex 0),H.symm (B.vertex (m+1))}
  obtain ⟨N,hN,hzero,hgeometry⟩ :=
    f.forwardComponent_polygonal_arc_topological_interval_components hn hz n hΩ hΩc hΩk hΩV
      s hJ hdis hfront a A hA hAΩ B htarget hinterior havoid hends
  refine ⟨N,hN,hzero,?_⟩
  intro R hR hRN
  let W := (f.forwardComponent z n : Set ℂ) ∩ f.representative ⁻¹' Ω
  let C := connectedComponentIn (W ∩ ball (0 : ℂ) R) a
  let K := closure C ∩ f.representative ⁻¹' A
  let E := (K ∩ f.representative ⁻¹' P) ∪ (K ∩ sphere (0 : ℂ) R)
  let H := EremenkosConjecture.complexPlaneHomeomorph
  obtain ⟨hK,hE,hEK,hinside,hregular,haxis,hplaque,hreal,hhalf,hcharts,V,F,G,d,hEV,hcover,hfin,hdraw,hpoint,
    hV,hF,hInc,hmarked,hloop,hdegrees,hvalues,hbounds,hpaths,hfamily,himages,hparams⟩ :=
    hgeometry R hR hRN
  let : G.Finite := hfin
  obtain ⟨_,_,_,_,_,hTopoGraph⟩ := hfamily
  have hW : IsOpen W := f.forwardComponent_target_preimage_isOpen hz n hΩ
  have hC : IsOpen C := (hW.inter isOpen_ball).connectedComponentIn
  have hPfront : A ∩ P ⊆ frontier Ω := by
    rintro p ⟨_,hp⟩
    rcases mem_insert_iff.mp hp with rfl | hp
    · exact hends.1
    · have heq : p = H.symm (B.vertex (m+1)) := mem_singleton_iff.mp hp
      exact heq.symm ▸ hends.2
  have hEfront : E ⊆ frontier C := by
    intro p hp
    have hpK : p ∈ K := hEK hp
    have hpnot : p ∉ C := by
      intro hpC
      have hpW : p ∈ W := (connectedComponentIn_subset _ _ hpC).1
      have hpball : p ∈ ball (0 : ℂ) R := (connectedComponentIn_subset _ _ hpC).2
      rcases hp with hpP | hpR
      · have hpf : f.representative p ∈ frontier Ω := hPfront ⟨hpK.2,hpP.2⟩
        exact (hΩ.frontier_eq ▸ hpf).2 hpW.2
      · have hlt : dist p 0 < R := hpball
        have heq : dist p 0 = R := hpR.2
        exact (ne_of_lt hlt) heq
    rw [hC.frontier_eq]
    exact ⟨hpK.1,hpnot⟩
  have hdegreeE (p : ℂ) (hp : p ∈ E) : G.degree (H p) = 1 := by
    obtain ⟨q,hq,hqp⟩ := hEV hp
    have hh := hdegrees q hq
    rw [hqp,ite_eq_left hp] at hh
    exact hh
  have hEndE (x : Plane) (hx : x ∈ V(G)) (hd : G.degree x = 1) : x ∈ H '' E := by
    rw [hV] at hx
    obtain ⟨c,⟨p,hp,hpc⟩,hcx⟩ := hx
    have hpx : H (p : ℂ) = x := (congrArg H hpc).trans hcx
    have hpdeg : G.degree (H (p : ℂ)) = 1 := hpx.symm ▸ hd
    have hpE : (p : ℂ) ∈ E := by
      by_cases hnE : (p : ℂ) ∈ E
      · exact hnE
      · have hd2 : G.degree (H (p : ℂ)) = 2 := by
          have hh := hdegrees p hp
          change G.degree (H (p : ℂ)) = (if (p : ℂ) ∈ E then 1 else 2) at hh
          simpa only [ite_eq_right hnE] using hh
        omega
    exact ⟨p,hpE,hpx⟩
  let T := G.vertexFinset.image (fun u => Graph.pointSet (G.induce (G.component u)) d)
  have hTcover : (⋃ B ∈ T,B) = H '' K := by
    rw [←hpoint,Graph.pointSet_eq_iUnion_component G d]
    ext x
    simp only [T,Finset.mem_image,Graph.mem_vertexFinset,mem_iUnion,exists_prop]
    constructor
    · rintro ⟨B,⟨u,hu,rfl⟩,hx⟩
      exact ⟨u,hu,hx⟩
    · rintro ⟨u,hu,hx⟩
      exact ⟨_,⟨u,hu,rfl⟩,hx⟩
  refine ⟨hK,hE,hEK,hinside,haxis,hplaque,T,hTcover,?_,?_,?_⟩
  · intro B hB
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hB
    have hu' : u ∈ V(G) := Graph.mem_vertexFinset.mp hu
    let J := G.induce (G.component u)
    obtain ⟨hJf,hJc,hJd,hJdeg,p,q,L,hpq,hpath⟩ := hpaths u hu'
    let : J.Finite := hJf
    have hJloop (e) (x) : ¬ J.IsLoopAt e x := fun hl => hloop e x hl.1
    have harc := hJd.isArcBetween_pointSet_of_full_path hpath hpq
    have hpE : p ∈ H '' E := hEndE p (G.component_subset_vertexSet hpath.source_mem)
      ((hJdeg p hpath.source_mem).symm.trans
        (hpath.source_degree_eq_one_of_no_loops hpq (fun e => hJloop e p)))
    have hqE : q ∈ H '' E := hEndE q (G.component_subset_vertexSet hpath.target_mem)
      ((hJdeg q hpath.target_mem).symm.trans
        (hpath.target_degree_eq_one_of_no_loops hpq (fun e => hJloop e q)))
    have hends (x : Plane) (hx : x ∈ Graph.pointSet J d) (hxE : x ∈ H '' E) :
        x = p ∨ x = q := by
      obtain ⟨y,hyE,hyx⟩ := hxE
      have hxV : x ∈ V(G) := hyx ▸ hmarked y hyE
      have hxJ : x ∈ V(J) := hdraw.vertex_mem_component_of_mem_pointSet_induce hxV hx
      have hdx : G.degree x = 1 := hyx ▸ hdegreeE y hyE
      exact (hpath.degree_eq_one_iff_endpoints hpq hJloop hxJ).mp ((hJdeg x hxJ).trans hdx)
    have hBsub : Graph.pointSet J d ⊆ H '' K := by
      intro x hx
      rw [←hpoint,Graph.pointSet_eq_iUnion_component G d]
      exact mem_iUnion₂.mpr ⟨u,hu',hx⟩
    have hinter : Graph.pointSet J d \ {p,q} ⊆ H '' C := by
      intro x hx
      obtain ⟨y,hyK,hyx⟩ := hBsub hx.1
      have hyNotE : y ∉ E := by
        intro hyE
        rcases hends x hx.1 ⟨y,hyE,hyx⟩ with heq | heq
        · exact hx.2 (by simp only [heq,mem_insert_iff,mem_singleton_iff,true_or])
        · exact hx.2 (by simp only [heq,mem_insert_iff,mem_singleton_iff,or_true])
      exact ⟨y,hinside y hyK hyNotE,hyx⟩
    have hEeq : Graph.pointSet J d ∩ H '' E = {p,q} := by
      ext x
      constructor
      · intro hx
        simpa only [mem_insert_iff,mem_singleton_iff] using hends x hx.1 hx.2
      · intro hx
        rcases mem_insert_iff.mp hx with rfl | hx
        · exact ⟨harc.left_mem,hpE⟩
        · have heq : x = q := mem_singleton_iff.mp hx
          exact heq.symm ▸ ⟨harc.right_mem,hqE⟩
    exact ⟨p,q,hpq,harc,image_mono hEfront hpE,image_mono hEfront hqE,hinter,hEeq⟩
  · intro B hB D hD hne
    obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hB
    obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hD
    exact (hdraw.pointSet_induce_component_eq_or_disjoint u v).resolve_left hne
  · intro B hB x hx
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hB
    exact hTopoGraph u (Graph.mem_vertexFinset.mp hu) x hx

end WanderingDynamics.PlaneMeromorphicMap
