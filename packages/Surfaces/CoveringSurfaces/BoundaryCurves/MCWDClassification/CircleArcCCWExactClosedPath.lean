module
public import MCWDClassification.CircleArcCCWPathIdentification
@[expose] public section
noncomputable section
open Set Function Metric Schoenflies
namespace MCWDClassification

/-- A literal path's closed carrier consists of its open parameter image
and its two original endpoints. -/
theorem path_range_eq_open_image_union_endpoints {X : Type*} [TopologicalSpace X]
    {x y : X} (q : Path x y) :
    range q = q '' Ioo (0 : unitInterval) 1 ∪ {x,y} := by
  ext z
  constructor
  · rintro ⟨t,rfl⟩
    by_cases ht0 : t = 0
    · right; simp [ht0]
    by_cases ht1 : t = 1
    · right; simp [ht1]
    exact Or.inl ⟨t,⟨lt_of_le_of_ne (show 0 ≤ t from t.property.1) (Ne.symm ht0),
      lt_of_le_of_ne (show t ≤ 1 from t.property.2) ht1⟩,rfl⟩
  · rintro (⟨t,_,rfl⟩ | hz)
    · exact mem_range_self t
    · rcases (show z=x ∨ z=y by simpa only [mem_insert_iff,mem_singleton_iff] using hz) with rfl | rfl
      · exact ⟨0,q.source⟩
      · exact ⟨1,q.target⟩

/-- The actual counterclockwise gap has a literal injective closed path
joining the ORIGINAL endpoints, with exact carrier and exact closure.
The chosen path is one of the existing two oriented circle paths. -/
theorem circle_arcCCW_exact_closed_path {x y : Circle} (hne : x ≠ y) :
    let Q := {z : Circle | Complex.orthonormalBasisOneI.repr (z : ℂ) ∈ Plane.arcCCW
      (Complex.orthonormalBasisOneI.repr (x : ℂ)) (Complex.orthonormalBasisOneI.repr (y : ℂ))}
    ∃ q : Path x y,Injective q ∧ range q = Q ∪ {x,y} ∧
      closure Q = range q ∧ (q = Circle.path x y ∨ q = (Circle.path y x).symm) := by
  let Q := {z : Circle | Complex.orthonormalBasisOneI.repr (z : ℂ) ∈ Plane.arcCCW
      (Complex.orthonormalBasisOneI.repr (x : ℂ)) (Complex.orthonormalBasisOneI.repr (y : ℂ))}
  obtain ⟨_,_,hca,_,_,hcb,_,_⟩ := circle_path_two_open_arc_components hne
  rcases circle_arcCCW_eq_one_open_circle_path hne with h | h
  · refine ⟨Circle.path x y,Circle.path_injective_of_ne hne,?_,?_,Or.inl rfl⟩
    · exact (path_range_eq_open_image_union_endpoints _).trans (congrArg (fun T => T ∪ {x,y}) h.symm)
    · exact congrArg closure h |>.trans hca
  · refine ⟨(Circle.path y x).symm,?_,?_,?_,Or.inr rfl⟩
    · exact (Circle.path_injective_of_ne hne.symm).comp unitInterval.symm_bijective.injective
    · rw [Path.symm_range,path_range_eq_open_image_union_endpoints,← h]
      congr 1
      exact Set.pair_comm _ _
    · rw [Path.symm_range]
      exact congrArg closure h |>.trans hcb
end MCWDClassification
