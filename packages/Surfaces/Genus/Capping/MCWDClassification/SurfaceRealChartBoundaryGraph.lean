module
public import MCWDClassification.SurfaceArcDrawing
public import MCWDClassification.CompactRealChartValenceTwoSubdivision

@[expose] public section
set_option autoImplicit false
noncomputable section
open Set Function unitInterval
open scoped Graph
namespace MCWDClassification

/-- Convert the actual finite real-chart arc subdivision into a finite
degree-two drawing in its original Hausdorff carrier. No ambient plane,
circle classification, or boundary parametrization is assumed. -/
theorem exists_surface_degree_two_drawing_of_compact_real_charts
    (K : Type*) [TopologicalSpace K] [T2Space K] [CompactSpace K] [Nonempty K]
    (hcharts : ∀ x : K, ∃ e : OpenPartialHomeomorph K ℝ, x ∈ e.source)
    (W : Finset K) :
    ∃ (G : Graph K (Set K)) (d : Set K → ℝ → K),
      G.Finite ∧ SurfaceArcDrawing G d ∧ surfaceDrawingCarrier G d = univ ∧
      (∀ w ∈ W, w ∈ V(G)) ∧ (∀ x ∈ V(G), G.degree x = 2) := by
  classical
  obtain ⟨V,F,hcover,hWV,hcert,hinter,_,hdeg⟩ :=
    finite_real_chart_unit_arc_subdivision_valence_two K hcharts W
  have hbasic (A : Set K) (hA : A ∈ F) :
      Disjoint (interior A) (V : Set K) ∧
      ∃ δ : ℝ → K, ContinuousOn δ (Icc 0 1) ∧ InjOn δ (Icc 0 1) ∧
        A = δ '' Icc 0 1 ∧ interior A = δ '' Ioo 0 1 ∧
        frontier A = {δ 0,δ 1} ∧ δ 0 ≠ δ 1 ∧ δ 0 ∈ V ∧ δ 1 ∈ V :=
    ⟨(hcert A hA).2.2.2.2.1,(hcert A hA).2.2.2.2.2.2⟩
  choose δ hδ using fun A hA => (hbasic A hA).2
  let base : K := Classical.choice inferInstance
  let d : Set K → ℝ → K := fun A t => if h : A ∈ F then δ A h t else base
  have hd (A : Set K) (hA : A ∈ F) (t : ℝ) : d A t = δ A hA t := by simp [d,hA]
  have hv (A : Set K) (hA : A ∈ F) : d A 0 ∈ V ∧ d A 1 ∈ V := by
    rw [hd A hA 0, hd A hA 1]
    exact ⟨(hδ A hA).2.2.2.2.2.2.1,(hδ A hA).2.2.2.2.2.2.2⟩
  let G := surfaceNamedArcGraph V F d hv
  have harc (A : Set K) (hA : A ∈ F) : d A '' I = A := by
    have hdeq : d A = δ A hA := funext (hd A hA)
    rw [hdeq]
    exact (hδ A hA).2.2.1.symm
  have hp (A : Set K) (hA : A ∈ F) : ContinuousOn (d A) I ∧ InjOn (d A) I := by
    have hdeq : d A = δ A hA := funext (hd A hA)
    rw [hdeq]
    exact ⟨(hδ A hA).1,(hδ A hA).2.1⟩
  have hvertex (A : Set K) (hA : A ∈ F) (x : K) (hx : x ∈ V)
      (hxa : x ∈ d A '' I) : x = d A 0 ∨ x = d A 1 := by
    obtain ⟨t,ht,het⟩ := hxa
    have hnot : t ∉ Ioo (0 : ℝ) 1 := by
      intro hti
      have hxi : x ∈ interior A := by
        rw [(hδ A hA).2.2.2.1]
        exact ⟨t,hti,(hd A hA t).symm.trans het⟩
      exact Set.disjoint_left.mp (hbasic A hA).1 hxi hx
    have hends : t = 0 ∨ t = 1 := by
      rcases ht with ⟨h0,h1⟩
      simp only [mem_Ioo,not_and_or,not_lt] at hnot
      rcases hnot with hnot | hnot
      · exact Or.inl (le_antisymm hnot h0)
      · exact Or.inr (le_antisymm h1 hnot)
    rcases hends with rfl | rfl
    · exact Or.inl het.symm
    · exact Or.inr het.symm
  have hdraw : SurfaceArcDrawing G d := surfaceNamedArcGraph_isDrawing V F d hv hp hvertex (by
    intro A hA B hB hne x hx
    rw [harc A hA,harc B hB] at hx
    exact (hinter A hA B hB hne).2 hx)
  have hfin : G.Finite := ⟨V.finite_toSet,F.finite_toSet⟩
  refine ⟨G,d,hfin,hdraw,?_,fun w hw => hWV hw,?_⟩
  · apply Set.eq_univ_of_forall
    intro x
    have hu : x ∈ ⋃ A ∈ F, A := hcover.symm ▸ mem_univ x
    obtain ⟨A,hA,hxA⟩ := mem_iUnion₂.mp hu
    exact Or.inr (mem_iUnion₂.mpr ⟨A,hA,(harc A hA).symm ▸ hxA⟩)
  · intro x hx
    rw [surfaceNamedArcGraph_degree V F d hv (by
      intro A hA he
      exact (hδ A hA).2.2.2.2.2.1
        (by simpa only [hd A hA 0,hd A hA 1] using he))]
    have heq : F.filter (fun A => x = d A 0 ∨ x = d A 1) =
        F.filter (fun A => x ∈ frontier A) := by
      apply Finset.filter_congr
      intro A hA
      rw [(hδ A hA).2.2.2.2.1,hd A hA 0,hd A hA 1]
      simp only [mem_insert_iff,mem_singleton_iff]
    rw [heq]
    exact hdeg x hx

#print axioms exists_surface_degree_two_drawing_of_compact_real_charts
end MCWDClassification
