module
public import MCWDClassification.CirclePathOpenArcComponents
public import MCWDClassification.FinitePhysicalCircleExactGapJoins
public import TauCeti.Topology.JordanCurve.Basic
@[expose] public section
noncomputable section
open Set Function
namespace MCWDClassification

/-- TWO distinct points split the actual Jordan carrier into its two
literal injective circle-path images. The chosen circle parametrization
and path equations are retained for finite subarc/variation bookkeeping;
no relative curve or subdivision is supplied as an assumption. -/
theorem jordan_subtype_two_complementary_injective_paths
    {X : Type*} [TopologicalSpace X] {C : Set X} (hC : TauCeti.IsJordanCurve C)
    (x y : C) (hne : x ≠ y) :
    ∃ (e : C ≃ₜ Circle) (q : Path x y) (r : Path y x),
      Injective q ∧ Injective r ∧
      (∀ t,q t = e.symm (Circle.path (e x) (e y) t)) ∧
      (∀ t,r t = e.symm (Circle.path (e y) (e x) t)) ∧
      Disjoint (q '' Ioo (0 : unitInterval) 1) (r '' Ioo (0 : unitInterval) 1) ∧
      q '' Ioo (0 : unitInterval) 1 ∪ r '' Ioo (0 : unitInterval) 1 = ({x,y} : Set C)ᶜ ∧
      range q ∪ range r = univ := by
  obtain ⟨e⟩ := TauCeti.isJordanCurve_iff.mp hC
  have he : e x ≠ e y := fun h => hne (e.injective h)
  let q : Path x y := {
    toFun := fun t => e.symm (Circle.path (e x) (e y) t)
    continuous_toFun := e.symm.continuous.comp (Circle.path (e x) (e y)).continuous
    source' := by simp
    target' := by simp }
  let r : Path y x := {
    toFun := fun t => e.symm (Circle.path (e y) (e x) t)
    continuous_toFun := e.symm.continuous.comp (Circle.path (e y) (e x)).continuous
    source' := by simp
    target' := by simp }
  have hq : Injective q := e.symm.injective.comp (Circle.path_injective_of_ne he)
  have hr : Injective r := e.symm.injective.comp (Circle.path_injective_of_ne he.symm)
  obtain ⟨_ho,_hc,_hcl,_ho',_hc',_hcl',hDis,hUnion⟩ := circle_path_two_open_arc_components he
  have hdis : Disjoint (q '' Ioo (0 : unitInterval) 1) (r '' Ioo (0 : unitInterval) 1) := by
    apply disjoint_left.mpr
    rintro z ⟨s,hs,hsz⟩ ⟨t,ht,htz⟩
    have heq : Circle.path (e x) (e y) s = Circle.path (e y) (e x) t :=
      e.symm.injective (hsz.trans htz.symm)
    exact disjoint_left.mp hDis ⟨s,hs,rfl⟩ ⟨t,ht,heq.symm⟩
  have hcover : q '' Ioo (0 : unitInterval) 1 ∪ r '' Ioo (0 : unitInterval) 1 = ({x,y} : Set C)ᶜ := by
    ext z
    constructor
    · rintro (hz | hz)
      · exact ((injective_path_open_image_eq_range_sdiff_endpoints q hq) ▸ hz).2
      · have hn := ((injective_path_open_image_eq_range_sdiff_endpoints r hr) ▸ hz).2
        simpa only [mem_compl_iff,pair_comm y x] using hn
    · intro hz
      have hzx : z ≠ x := fun h => hz (mem_insert_iff.mpr (Or.inl h))
      have hzy : z ≠ y := fun h => hz (mem_insert_iff.mpr (Or.inr (mem_singleton_iff.mpr h)))
      have hez : e z ∈ ({e x,e y} : Set Circle)ᶜ := by
        intro h
        rcases mem_insert_iff.mp h with hx | hy
        · exact hzx (e.injective hx)
        · exact hzy (e.injective (mem_singleton_iff.mp hy))
      have hzU := hUnion.symm ▸ hez
      rcases hzU with ⟨t,ht,hpt⟩ | ⟨t,ht,hpt⟩
      · left
        refine ⟨t,ht,?_⟩
        change e.symm (Circle.path (e x) (e y) t) = z
        rw [hpt,e.symm_apply_apply]
      · right
        refine ⟨t,ht,?_⟩
        change e.symm (Circle.path (e y) (e x) t) = z
        rw [hpt,e.symm_apply_apply]
  refine ⟨e,q,r,hq,hr,(fun _ => rfl),(fun _ => rfl),hdis,hcover,?_⟩
  ext z
  constructor
  · intro _
    trivial
  · intro _
    by_cases hx : z = x
    · subst z
      exact Or.inl ⟨0,q.source⟩
    by_cases hy : z = y
    · subst z
      exact Or.inl ⟨1,q.target⟩
    have hz : z ∈ ({x,y} : Set C)ᶜ := by simp only [mem_compl_iff,mem_insert_iff,mem_singleton_iff];tauto
    rcases hcover.symm ▸ hz with hzq | hzr
    · exact Or.inl (image_subset_range _ _ hzq)
    · exact Or.inr (image_subset_range _ _ hzr)
end MCWDClassification
