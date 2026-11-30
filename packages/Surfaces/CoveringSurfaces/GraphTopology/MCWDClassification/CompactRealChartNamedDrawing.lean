module
public import MCWDClassification.NamedArcGraphConstruction
public import MCWDClassification.CompactRealChartValenceTwoSubdivision
@[expose] public section
noncomputable section
open Set Schoenflies unitInterval
open scoped Graph
namespace MCWDClassification
attribute [local instance] Classical.propDecidable

/-- Convert a genuine endpoint-only subdivision of a plane carrier to its
actual finite multigraph drawing. Arc names are retained as the edge type. -/
theorem exists_named_drawing_of_unit_arc_subdivision (K : Set Plane)
    (V : Finset K) (F : Finset (Set K))
    (hcover : (⋃ A ∈ F, A) = univ)
    (hcert : ∀ A ∈ F, Disjoint (interior A) (V : Set K) ∧
      ∃ δ : ℝ → K, ContinuousOn δ (Icc 0 1) ∧ InjOn δ (Icc 0 1) ∧
        A = δ '' Icc 0 1 ∧ interior A = δ '' Ioo 0 1 ∧
        frontier A = {δ 0,δ 1} ∧ δ 0 ≠ δ 1 ∧ δ 0 ∈ V ∧ δ 1 ∈ V)
    (hinter : ∀ A ∈ F, ∀ B ∈ F, A ≠ B → A ∩ B ⊆ (V : Set K))
    (hdegree : ∀ v ∈ V, (F.filter (fun A => v ∈ frontier A)).card = 2) :
    ∃ (G : Graph Plane (Set K)) (d : Set K → ℝ → Plane),
      G.Finite ∧ G.IsDrawing d ∧ Graph.pointSet G d = K ∧
      V(G) = Subtype.val '' (V : Set K) ∧ E(G) = (F : Set (Set K)) ∧
      (∀ x ∈ V(G), G.degree x = 2) := by
  classical
  choose δ hδ using fun A hA => (hcert A hA).2
  let d : Set K → ℝ → Plane := fun A t => if h : A ∈ F then (δ A h t).val else 0
  have hd (A : Set K) (hA : A ∈ F) (t : ℝ) : d A t = (δ A hA t).val := by simp [d,hA]
  let VP : Finset Plane := V.image Subtype.val
  have hVP (x : Plane) : x ∈ VP ↔ ∃ v ∈ V, (v : Plane) = x := by simp [VP]
  have hv (A : Set K) (hA : A ∈ F) : d A 0 ∈ VP ∧ d A 1 ∈ VP := by
    rw [hd A hA 0,hd A hA 1]
    exact ⟨(hVP _).mpr ⟨_,(hδ A hA).2.2.2.2.2.2.1,rfl⟩,
      (hVP _).mpr ⟨_,(hδ A hA).2.2.2.2.2.2.2,rfl⟩⟩
  let G := namedArcGraph VP F d hv
  have harc (A : Set K) (hA : A ∈ F) : d A '' I = Subtype.val '' A := by
    calc
      d A '' I = (fun t => (δ A hA t).val) '' I := by congr 1; exact funext (hd A hA)
      _ = Subtype.val '' (δ A hA '' I) := (Set.image_image ..).symm
      _ = Subtype.val '' A := by rw [← (hδ A hA).2.2.1]
  have hvertex : ∀ A ∈ F, ∀ x ∈ (VP : Set Plane), x ∈ d A '' I → x = d A 0 ∨ x = d A 1 := by
    intro A hA x hx hxa
    obtain ⟨v,hvV,rfl⟩ := (hVP x).mp hx
    obtain ⟨t,ht,het⟩ := hxa
    have het' : δ A hA t = v := Subtype.val_injective ((hd A hA t).symm.trans het)
    have hnot : t ∉ Ioo (0 : ℝ) 1 := by
      intro hti
      have hvi : v ∈ interior A := (hδ A hA).2.2.2.1 ▸ ⟨t,hti,het'⟩
      exact Set.disjoint_left.mp (hcert A hA).1 hvi hvV
    have hends : t = 0 ∨ t = 1 := by rcases ht with ⟨h0,h1⟩; simp only [mem_Ioo,not_and_or,not_lt] at hnot; rcases hnot with hnot | hnot <;> [left;right] <;> linarith
    rcases hends with rfl | rfl
    · exact Or.inl het.symm
    · exact Or.inr het.symm
  have hp : ∀ A ∈ F, ContinuousOn (d A) I ∧ InjOn (d A) I := by
    intro A hA
    have hdeq : d A = fun t => (δ A hA t).val := funext (hd A hA)
    rw [hdeq]
    exact ⟨continuous_subtype_val.comp_continuousOn (hδ A hA).1,
      fun _ ht _ hs he => (hδ A hA).2.1 ht hs (Subtype.val_injective he)⟩
  have hdraw : G.IsDrawing d := namedArcGraph_isDrawing VP F d hv hp hvertex (by
    intro A hA B hB hne x hx
    rw [harc A hA] at hx
    rw [harc B hB] at hx
    obtain ⟨u,hu,heu⟩ := hx.1
    obtain ⟨v,hv',hev⟩ := hx.2
    have heq : v = u := Subtype.val_injective (hev.trans heu.symm)
    subst v
    exact (hVP x).mpr ⟨u,hinter A hA B hB hne ⟨hu,hv'⟩,heu⟩)
  have hfin : G.Finite := ⟨VP.finite_toSet,F.finite_toSet⟩
  refine ⟨G,d,hfin,hdraw,?_,?_,rfl,?_⟩
  · apply Set.Subset.antisymm
    · rintro x (hx | hx)
      · obtain ⟨v,_,rfl⟩ := (hVP x).mp hx; exact v.property
      · obtain ⟨A,hA,hx⟩ := mem_iUnion₂.mp hx
        change x ∈ d A '' I at hx
        obtain ⟨v,_,rfl⟩ := harc A hA ▸ hx; exact v.property
    · intro x hx
      have hu : (⟨x,hx⟩ : K) ∈ ⋃ A ∈ F, A := hcover.symm ▸ mem_univ _
      obtain ⟨A,hA,hxA⟩ := mem_iUnion₂.mp hu
      exact Graph.edgeArc_subset_pointSet (G := G) (drawing := d) hA (show x ∈ d A '' I from (harc A hA).symm ▸ ⟨⟨x,hx⟩,hxA,rfl⟩)
  · simp only [G,namedArcGraph,VP,Finset.coe_image]
  · intro x hx
    obtain ⟨v,hvV,rfl⟩ := (hVP x).mp hx
    rw [namedArcGraph_degree VP F d hv (by
      intro A hA he
      exact (hδ A hA).2.2.2.2.2.1 (Subtype.val_injective (by simpa only [hd A hA 0,hd A hA 1] using he)))]
    have heq : F.filter (fun A => (v : Plane) = d A 0 ∨ (v : Plane) = d A 1) = F.filter (fun A => v ∈ frontier A) := by
      apply Finset.filter_congr
      intro A hA
      rw [(hδ A hA).2.2.2.2.1,hd A hA 0,hd A hA 1]
      simp only [mem_insert_iff,mem_singleton_iff,Subtype.val_injective.eq_iff]
    rw [heq]
    exact hdegree v hvV

/-- A compact plane carrier locally homeomorphic to the real line has a
constructed finite curved multigraph of degree two occupying exactly it. -/
theorem exists_named_degree_two_drawing_of_compact_real_charts
    (K : Set Plane) (hK : IsCompact K)
    (hcharts : ∀ x : K, ∃ e : OpenPartialHomeomorph K ℝ, x ∈ e.source)
    (W : Finset K) :
    ∃ (G : Graph Plane (Set K)) (d : Set K → ℝ → Plane),
      G.Finite ∧ G.IsDrawing d ∧ Graph.pointSet G d = K ∧
      (∀ w ∈ W, (w : Plane) ∈ V(G)) ∧ (∀ x ∈ V(G), G.degree x = 2) := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  obtain ⟨V,F,hcover,hWV,hcert,hinter,_,hdeg⟩ := finite_real_chart_unit_arc_subdivision_valence_two K hcharts W
  obtain ⟨G,d,hfin,hdraw,hpoint,hV,_,hdegree⟩ := exists_named_drawing_of_unit_arc_subdivision K V F hcover
    (fun A hA => ⟨(hcert A hA).2.2.2.2.1,(hcert A hA).2.2.2.2.2.2⟩)
    (fun A hA B hB hne => (hinter A hA B hB hne).2) hdeg
  exact ⟨G,d,hfin,hdraw,hpoint,fun w hw => hV.symm ▸ ⟨w,hWV hw,rfl⟩,hdegree⟩
end MCWDClassification

