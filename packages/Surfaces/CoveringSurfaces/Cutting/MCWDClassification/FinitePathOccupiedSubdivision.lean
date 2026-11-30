module
public import MCWDClassification.FiniteEmbeddedArcVertexSubdivision
public import MCWDClassification.ExplicitOpenEmbeddedIntervalGeometry
public import MCWDClassification.ConnectedSectorOccupation
public import Mathlib.Topology.Path
@[expose] public section
noncomputable section
open Set Function
namespace MCWDClassification

/-- Split an ORIGINAL injective path at all given finite physical markers
and DERIVE its occupied pieces from actual frontier support. This permits
unchanged peripheral crossings to be kept as vertices of circular joins.
No occupied subarc, matching, or finite subdivision is assumed. -/
theorem finite_injective_path_occupied_subdivision
    {X : Type*} [TopologicalSpace X] [T2Space X] {x y : X}
    (q : Path x y) (hqi : Injective q) (V W : Set X) (hV : V.Finite)
    (hx : x ∈ V) (hy : y ∈ V) (hfront : range q ∩ frontier W ⊆ V) :
    ∃ (E : Finset (ℝ × ℝ)) (J : Set E),J.Finite ∧
      (∀ ab ∈ E,0 ≤ ab.1 ∧ ab.1 < ab.2 ∧ ab.2 ≤ 1 ∧
        q.extend ab.1 ∈ V ∧ q.extend ab.2 ∈ V ∧ Disjoint (q.extend '' Ioo ab.1 ab.2) V) ∧
      (∀ ab : E,ab ∈ J ↔ q.extend '' Ioo ab.val.1 ab.val.2 ⊆ W) ∧
      (∀ ab : E,ab ∉ J → q.extend '' Ioo ab.val.1 ab.val.2 ⊆ (closure W)ᶜ) ∧
      (∀ ab ∈ E,∀ cd ∈ E,ab ≠ cd → Disjoint (q.extend '' Ioo ab.1 ab.2) (q.extend '' Ioo cd.1 cd.2)) ∧
      (⋃ ab : E,⋃ (_ : ab ∈ J),q.extend '' Ioo ab.val.1 ab.val.2) = W ∩ (range q \ V) ∧
      (⋃ ab : E,⋃ (_ : ab ∈ J),q.extend '' Icc ab.val.1 ab.val.2) = closure (W ∩ (range q \ V)) ∧
      (∀ ab : E,ab ∈ J → q.extend '' Icc ab.val.1 ab.val.2 ⊆ closure W) := by
  classical
  have hi : InjOn q.extend (Icc (0 : ℝ) 1) := by
    intro s hs t ht heq
    rw [q.extend_apply hs,q.extend_apply ht] at heq
    exact congrArg Subtype.val (hqi heq)
  obtain ⟨E,hE,_hclosed,hopen,hdis⟩ := finite_embedded_arc_subdivision_at_vertices
    q.extend hi V hV (by simpa using hx) (by simpa using hy)
  have hfull : q.extend '' Icc (0 : ℝ) 1 = range q := q.image_extend_of_subset (Subset.refl _)
  let Q := fun ab : E => q.extend '' Ioo ab.val.1 ab.val.2
  have hc (ab : E) : IsConnected (Q ab) :=
    (isConnected_Ioo (hE ab ab.property).2.1).image _ q.continuous_extend.continuousOn
  have hcover : (⋃ ab ∈ (univ : Set E),Q ab) = range q \ V := by
    ext z
    constructor
    · intro hz
      obtain ⟨ab,_,hz⟩ := mem_iUnion₂.mp hz
      rw [← hfull,← hopen]
      exact mem_iUnion₂.mpr ⟨ab,ab.property,hz⟩
    · intro hz
      rw [← hfull,← hopen] at hz
      obtain ⟨ab,hab,hz⟩ := mem_iUnion₂.mp hz
      exact mem_iUnion₂.mpr ⟨⟨ab,hab⟩,mem_univ _,hz⟩
  have havoid : Disjoint (range q \ V) (frontier W) :=
    Set.disjoint_left.mpr (fun z hz hf => hz.2 (hfront ⟨hz.1,hf⟩))
  obtain ⟨J,hJ,_,hJiff,hout,hJunion⟩ := finite_connected_sector_occupied_labels
    (univ : Set E) Q (range q \ V) W (Set.toFinite _) (fun ab _ => hc ab) hcover havoid
  have hclosure (ab : E) : closure (Q ab) = q.extend '' Icc ab.val.1 ab.val.2 :=
    continuous_interval_image_closure_open_image q.extend (hE ab ab.property).2.1 q.continuous_extend.continuousOn
  refine ⟨E,J,hJ,hE,fun ab => hJiff ab (mem_univ _),
    fun ab hj => hout ab (mem_univ _) hj,hdis,hJunion,?_,?_⟩
  · rw [← hJunion,closure_iUnion_of_finite]
    apply iUnion_congr
    intro ab
    rw [closure_iUnion_of_finite]
    apply iUnion_congr
    intro _
    exact (hclosure ab).symm
  · intro ab hj
    rw [← hclosure]
    exact closure_mono ((hJiff ab (mem_univ _)).mp hj)
end MCWDClassification
