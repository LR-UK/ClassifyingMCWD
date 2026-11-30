module
public import MCWDClassification.FiniteClosedPartitionConnected
public import MCWDClassification.FiniteEmbeddedArcVertexSubdivision
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Order.IntermediateValue
@[expose] public section
noncomputable section
open Set Function
namespace MCWDClassification

/-- Between actual seams, a connected subarc in a finite closed physical
cover belongs to ONE original piece. Closedness retains its two endpoints;
no piece assignment or parameter matching is supplied. -/
theorem closed_subarc_in_one_piece_of_avoiding_seams
    {X ι : Type*} [TopologicalSpace X] [Finite ι]
    (P : ι → Set X) (hclosed : ∀ i,IsClosed (P i)) (V : Set X)
    (hpair : ∀ i j,i ≠ j → P i ∩ P j ⊆ V)
    (γ : ℝ → X) {a b : ℝ} (hab : a < b)
    (hc : ContinuousOn γ (Icc a b))
    (hcover : γ '' Icc a b ⊆ ⋃ i,P i)
    (havoid : Disjoint (γ '' Ioo a b) V) :
    ∃ i,γ '' Icc a b ⊆ P i := by
  let D := Ioo a b
  let : PreconnectedSpace D := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ioo
  let : Nonempty D := ⟨⟨(a+b)/2,by dsimp [D];constructor <;> linarith⟩⟩
  let u : D → X := fun t => γ t
  have hu : Continuous u := (hc.mono Ioo_subset_Icc_self).domRestrict
  let Q : ι → Set D := fun i => u ⁻¹' P i
  have hQclosed : ∀ i,IsClosed (Q i) := fun i => (hclosed i).preimage hu
  have hQpair : ∀ i j,i ≠ j → Disjoint (Q i) (Q j) := by
    intro i j hij
    apply disjoint_left.mpr
    intro t hti htj
    exact disjoint_left.mp havoid ⟨t,t.property,rfl⟩ (hpair i j hij ⟨hti,htj⟩)
  have hQcover : (⋃ i,Q i) = univ := by
    apply eq_univ_iff_forall.mpr
    intro t
    obtain ⟨i,hi⟩ := mem_iUnion.mp (hcover ⟨t,Ioo_subset_Icc_self t.property,rfl⟩)
    exact mem_iUnion.mpr ⟨i,hi⟩
  obtain ⟨i,hi⟩ := exists_univ_of_finite_disjoint_closed_cover Q hQclosed hQpair hQcover
  have hopen : γ '' Ioo a b ⊆ P i := by
    rintro z ⟨t,ht,rfl⟩
    have hh : (⟨t,ht⟩ : D) ∈ Q i := by rw [hi];trivial
    exact hh
  refine ⟨i,?_⟩
  have hcls : closure (Ioo a b) = Icc a b := closure_Ioo hab.ne
  have himage : γ '' Icc a b ⊆ closure (γ '' Ioo a b) := by
    rw [← hcls]
    exact ContinuousOn.image_closure (hcls ▸ hc)
  exact himage.trans (closure_minimal hopen (hclosed i))

/-- Finite actual physical seam intersections produce a finite subdivision
and an original-piece assignment of an embedded unit arc. The original
parameter intervals, their exact coverage and disjoint open images survive. -/
theorem finite_embedded_arc_closed_piece_assignment
    {X ι : Type*} [TopologicalSpace X] [Finite ι]
    (P : ι → Set X) (hclosed : ∀ i,IsClosed (P i))
    (V : Set X) (hV : V.Finite)
    (hpair : ∀ i j,i ≠ j → P i ∩ P j ⊆ V)
    (γ : ℝ → X) (hc : ContinuousOn γ (Icc 0 1)) (hi : InjOn γ (Icc 0 1))
    (hcover : γ '' Icc 0 1 ⊆ ⋃ i,P i) :
    ∃ (E : Finset (ℝ × ℝ)) (piece : E → ι),
      (∀ q ∈ E,0 ≤ q.1 ∧ q.1 < q.2 ∧ q.2 ≤ 1 ∧
        γ q.1 ∈ insert (γ 0) (insert (γ 1) V) ∧
        γ q.2 ∈ insert (γ 0) (insert (γ 1) V) ∧
        Disjoint (γ '' Ioo q.1 q.2) (insert (γ 0) (insert (γ 1) V))) ∧
      (∀ q : E,γ '' Icc q.val.1 q.val.2 ⊆ P (piece q)) ∧
      (⋃ q ∈ E,γ '' Icc q.1 q.2) = γ '' Icc 0 1 ∧
      (⋃ q ∈ E,γ '' Ioo q.1 q.2) =
        (γ '' Icc 0 1) \ insert (γ 0) (insert (γ 1) V) ∧
      ∀ q ∈ E,∀ r ∈ E,q ≠ r → Disjoint (γ '' Ioo q.1 q.2) (γ '' Ioo r.1 r.2) := by
  classical
  let T := insert (γ 0) (insert (γ 1) V)
  have hT : T.Finite := (hV.insert _).insert _
  obtain ⟨E,hE,hEc,hEo,hEd⟩ := finite_embedded_arc_subdivision_at_vertices γ hi T hT
    (mem_insert _ _) (mem_insert_of_mem _ (mem_insert _ _))
  have hassign (q : E) : ∃ i,γ '' Icc q.val.1 q.val.2 ⊆ P i := by
    have hq := hE q q.property
    have hsub : Icc q.val.1 q.val.2 ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc hq.1 hq.2.2.1
    apply closed_subarc_in_one_piece_of_avoiding_seams P hclosed V hpair γ hq.2.1
      (hc.mono hsub) ((image_mono hsub).trans hcover)
    exact hq.2.2.2.2.2.mono_right (fun _ hz => mem_insert_of_mem _ (mem_insert_of_mem _ hz))
  choose piece hp using hassign
  exact ⟨E,piece,hE,hp,hEc,hEo,hEd⟩
end MCWDClassification
