module
public import MCWDClassification.NamedArcGraphConstruction
public import MCWDClassification.EmbeddedSubarcUnitParameterisation

@[expose] public section
noncomputable section
open Set Function Schoenflies unitInterval
open scoped Graph
namespace MCWDClassification

/-- Construct the ACTUAL named PRIMAL graph of an explicit open-edge unit
arc subdivision. No degree or drawing conclusion is an input. The vertex
embedding and original carrier names are retained; parallel edges are not
collapsed. Open edges are A\V, never ambient interior(A). -/
theorem exists_named_primal_drawing_of_explicit_unit_arc_subdivision
    {K : Type*} [TopologicalSpace K] (e : K → Plane) (he : Continuous e) (hei : Injective e)
    (V : Finset K) (F : Finset (Set K)) (hcover : (⋃ A ∈ F,A) = univ)
    (hcert : ∀ A ∈ F,∃ δ : ℝ → K,ContinuousOn δ (Icc 0 1) ∧ InjOn δ (Icc 0 1) ∧
      A = δ '' Icc 0 1 ∧ A \ (V : Set K) = δ '' Ioo 0 1 ∧
      δ 0 ≠ δ 1 ∧ δ 0 ∈ V ∧ δ 1 ∈ V)
    (hinter : ∀ A ∈ F,∀ B ∈ F,A ≠ B → A ∩ B ⊆ (V : Set K)) :
    ∃ (G : Graph Plane (Set K)) (d : Set K → ℝ → Plane),
      G.Finite ∧ G.IsDrawing d ∧ Graph.pointSet G d = range e ∧
      V(G) = e '' (V : Set K) ∧ E(G) = (F : Set (Set K)) ∧
      (∀ A x,G.Inc A x ↔ A ∈ F ∧ (x = d A 0 ∨ x = d A 1)) ∧
      (∀ A ∈ F,d A '' I = e '' A ∧ d A '' Ioo 0 1 = e '' (A \ (V : Set K))) ∧
      ∀ A ∈ F,∃ δ : ℝ → K,ContinuousOn δ (Icc 0 1) ∧ InjOn δ (Icc 0 1) ∧
        A = δ '' Icc 0 1 ∧ A \ (V : Set K) = δ '' Ioo 0 1 ∧
        (∀ t,d A t = e (δ t)) ∧ δ 0 ≠ δ 1 ∧ δ 0 ∈ V ∧ δ 1 ∈ V := by
  classical
  choose δ hδ using hcert
  let d : Set K → ℝ → Plane := fun A t => if h : A ∈ F then e (δ A h t) else 0
  have hd (A) (hA : A ∈ F) (t : ℝ) : d A t = e (δ A hA t) := by simp [d,hA]
  let VP : Finset Plane := V.image e
  have hVP (x : Plane) : x ∈ VP ↔ ∃ v ∈ V,e v = x := by simp [VP]
  have hv (A) (hA : A ∈ F) : d A 0 ∈ VP ∧ d A 1 ∈ VP := by
    obtain ⟨_,_,_,_,_,hv0,hv1⟩ := hδ A hA
    rw [hd A hA 0,hd A hA 1]
    exact ⟨(hVP _).mpr ⟨_,hv0,rfl⟩,(hVP _).mpr ⟨_,hv1,rfl⟩⟩
  let G := namedArcGraph VP F d hv
  have harc (A) (hA : A ∈ F) : d A '' I = e '' A := by
    calc
      d A '' I = (fun t => e (δ A hA t)) '' I := by congr 1;exact funext (hd A hA)
      _ = e '' (δ A hA '' I) := (image_image ..).symm
      _ = e '' A := by rw [←(hδ A hA).2.2.1]
  have hopenarc (A) (hA : A ∈ F) : d A '' Ioo 0 1 = e '' (A \ (V : Set K)) := by
    calc
      d A '' Ioo 0 1 = (fun t => e (δ A hA t)) '' Ioo 0 1 := by congr 1;exact funext (hd A hA)
      _ = e '' (δ A hA '' Ioo 0 1) := (image_image ..).symm
      _ = e '' (A \ (V : Set K)) := by rw [←(hδ A hA).2.2.2.1]
  have hvertex : ∀ A ∈ F,∀ x ∈ (VP : Set Plane),x ∈ d A '' I → x = d A 0 ∨ x = d A 1 := by
    intro A hA x hx hxa
    obtain ⟨v,hvV,rfl⟩ := (hVP x).mp hx
    obtain ⟨t,ht,het⟩ := hxa
    have het' : δ A hA t = v := hei ((hd A hA t).symm.trans het)
    have hnot : t ∉ Ioo (0 : ℝ) 1 := by
      intro hti
      have hvi : v ∈ A \ (V : Set K) := (hδ A hA).2.2.2.1 ▸ ⟨t,hti,het'⟩
      exact hvi.2 hvV
    have hends : t = 0 ∨ t = 1 := by
      rcases ht with ⟨h0,h1⟩
      simp only [mem_Ioo,not_and_or,not_lt] at hnot
      rcases hnot with hn | hn <;> [left;right] <;> linarith
    rcases hends with rfl | rfl
    · exact Or.inl het.symm
    · exact Or.inr het.symm
  have hp : ∀ A ∈ F,ContinuousOn (d A) I ∧ InjOn (d A) I := by
    intro A hA
    have hdeq : d A = fun t => e (δ A hA t) := funext (hd A hA)
    rw [hdeq]
    exact ⟨he.comp_continuousOn (hδ A hA).1,
      fun _ ht _ hs h => (hδ A hA).2.1 ht hs (hei h)⟩
  have hdraw : G.IsDrawing d := namedArcGraph_isDrawing VP F d hv hp hvertex (by
    intro A hA B hB hne x hx
    rw [harc A hA] at hx
    rw [harc B hB] at hx
    obtain ⟨u,hu,heu⟩ := hx.1
    obtain ⟨v,hv',hev⟩ := hx.2
    have hve : v = u := hei (hev.trans heu.symm)
    subst v
    exact (hVP x).mpr ⟨u,hinter A hA B hB hne ⟨hu,hv'⟩,heu⟩)
  have hfin : G.Finite := ⟨VP.finite_toSet,F.finite_toSet⟩
  refine ⟨G,d,hfin,hdraw,?_,?_,rfl,?_,?_,?_⟩
  · apply Subset.antisymm
    · rintro x (hx | hx)
      · obtain ⟨v,_,rfl⟩ := (hVP x).mp hx; exact mem_range_self v
      · obtain ⟨A,hA,hx⟩ := mem_iUnion₂.mp hx
        change x ∈ d A '' I at hx
        obtain ⟨v,_,rfl⟩ := harc A hA ▸ hx
        exact mem_range_self v
    · rintro x ⟨v,rfl⟩
      have hvU : v ∈ ⋃ A ∈ F,A := hcover.symm ▸ mem_univ v
      obtain ⟨A,hA,hvA⟩ := mem_iUnion₂.mp hvU
      exact Graph.edgeArc_subset_pointSet (G := G) (drawing := d) hA
        (show e v ∈ d A '' I from (harc A hA).symm ▸ ⟨v,hvA,rfl⟩)
  · simp only [G,namedArcGraph,VP,Finset.coe_image]
  · exact fun A x => namedArcGraph_inc_iff VP F d hv A x
  · exact fun A hA => ⟨harc A hA,hopenarc A hA⟩
  · intro A hA
    obtain ⟨hc,hi,hclosed,hopen,hne,hv0,hv1⟩ := hδ A hA
    exact ⟨δ A hA,hc,hi,hclosed,hopen,hd A hA,hne,hv0,hv1⟩

end MCWDClassification


