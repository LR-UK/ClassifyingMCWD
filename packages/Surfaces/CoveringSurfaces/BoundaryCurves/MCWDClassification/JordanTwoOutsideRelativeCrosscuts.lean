module
public import MCWDClassification.JordanTwoComplementaryPaths
public import MCWDClassification.FinitePathActualRelativeCrosscuts
@[expose] public section
noncomputable section
open Set Function
open scoped unitInterval
namespace MCWDClassification

/-- A Jordan carrier with TWO points outside the relative target splits
into finitely many genuine crosscuts. The actual circle homeomorphism,
two original paths and literal affine subinterval traces are retained.
No crosscut family or variation budget is supplied as an assumption. -/
theorem jordan_two_outside_actual_relative_crosscuts
    {C Ω : Set ℂ} (hC : TauCeti.IsJordanCurve C) (hΩ : IsOpen Ω)
    (hCcl : C ⊆ closure Ω)
    (hfinite : (frontier ((Subtype.val : C → ℂ) ⁻¹' Ω)).Finite)
    (x y : C) (hne : x ≠ y) (hx : (x : ℂ) ∉ Ω) (hy : (y : ℂ) ∉ Ω) :
    ∃ (e : C ≃ₜ Circle) (q : Path x y) (r : Path y x),
      Injective q ∧ Injective r ∧
      (∀ t,q t = e.symm (Circle.path (e x) (e y) t)) ∧
      (∀ t,r t = e.symm (Circle.path (e y) (e x) t)) ∧
      ∃ (Idx : Type) (_ : Fintype Idx) (c : Idx → ActualRelativeCurve Ω),
        (∀ i j,i ≠ j → Disjoint (c i).relativeCarrier (c j).relativeCarrier) ∧
        (⋃ i,(c i).relativeCarrier) = C ∩ Ω ∧
        ∀ i,∃ a b : ℝ,0 ≤ a ∧ a < b ∧ b ≤ 1 ∧
          (((∀ t : unitInterval,(c i).trace t = (q.extend (a+(b-a)*(t : ℝ)) : ℂ)) ∧
            (c i).relativeCarrier = (fun t => (q.extend t : ℂ)) '' Ioo a b ∧
            eVariationOn (fun t => NoWanderingDomains.stereoEmbed ((c i).trace t : OnePoint ℂ)) univ =
              eVariationOn (fun t => NoWanderingDomains.stereoEmbed (q.extend t : OnePoint ℂ)) (Icc a b)) ∨
          ((∀ t : unitInterval,(c i).trace t = (r.extend (a+(b-a)*(t : ℝ)) : ℂ)) ∧
            (c i).relativeCarrier = (fun t => (r.extend t : ℂ)) '' Ioo a b ∧
            eVariationOn (fun t => NoWanderingDomains.stereoEmbed ((c i).trace t : OnePoint ℂ)) univ =
              eVariationOn (fun t => NoWanderingDomains.stereoEmbed (r.extend t : OnePoint ℂ)) (Icc a b))) := by
  classical
  obtain ⟨e,q,r,hqi,hri,hqe,hre,hdis,_hopen,hfull⟩ :=
    jordan_subtype_two_complementary_injective_paths hC x y hne
  let W : Set C := (Subtype.val : C → ℂ) ⁻¹' Ω
  let V : Set C := insert x (insert y (frontier W))
  have hV : V.Finite := (hfinite.insert y).insert x
  have hWopen : IsOpen W := hΩ.preimage continuous_subtype_val
  have hVo : ∀ z ∈ V,(z : ℂ) ∉ Ω := by
    intro z hz
    rcases mem_insert_iff.mp hz with rfl | hz
    · exact hx
    rcases mem_insert_iff.mp hz with rfl | hz
    · exact hy
    · rw [hWopen.frontier_eq] at hz
      exact fun h => hz.2 h
  have hf (s : Set C) : s ∩ frontier W ⊆ V :=
    fun _ hz => mem_insert_of_mem _ (mem_insert_of_mem _ hz.2)
  obtain ⟨E0,J0,_hJ0,hE0,c0,ht0,hc0,hv0,hd0,hu0⟩ :=
    finite_subtype_path_actual_relative_crosscuts hΩ hCcl q hqi V hV
      (mem_insert _ _) (mem_insert_of_mem _ (mem_insert _ _)) hVo (hf _)
  obtain ⟨E1,J1,_hJ1,hE1,c1,ht1,hc1,hv1,hd1,hu1⟩ :=
    finite_subtype_path_actual_relative_crosscuts hΩ hCcl r hri V hV
      (mem_insert_of_mem _ (mem_insert _ _)) (mem_insert _ _) hVo (hf _)
  have htargets : Disjoint (Ω ∩ ((Subtype.val : C → ℂ) '' range q))
      (Ω ∩ ((Subtype.val : C → ℂ) '' range r)) := by
    apply disjoint_left.mpr
    rintro z ⟨hz,zz,hzq,hzz⟩ ⟨_,ww,hwr,hww⟩
    have hzw : zz = ww := Subtype.val_injective (hzz.trans hww.symm)
    subst ww
    have hzΩ : (zz : ℂ) ∈ Ω := hzz ▸ hz
    have hn : zz ∉ ({x,y} : Set C) := by
      intro hh
      rcases mem_insert_iff.mp hh with rfl | hh
      · exact hx hzΩ
      · exact hy ((mem_singleton_iff.mp hh) ▸ hzΩ)
    have hzqo : zz ∈ q '' Ioo (0 : unitInterval) 1 := by
      rw [injective_path_open_image_eq_range_sdiff_endpoints q hqi]
      exact ⟨hzq,hn⟩
    have hzro : zz ∈ r '' Ioo (0 : unitInterval) 1 := by
      rw [injective_path_open_image_eq_range_sdiff_endpoints r hri]
      exact ⟨hwr,by simpa only [pair_comm y x] using hn⟩
    exact disjoint_left.mp hdis hzqo hzro
  have h01 (i : J0) (j : J1) : Disjoint (c0 i).relativeCarrier (c1 j).relativeCarrier := by
    apply htargets.mono
    · rw [← hu0]
      exact fun _ hz => mem_iUnion.mpr ⟨i,hz⟩
    · rw [← hu1]
      exact fun _ hz => mem_iUnion.mpr ⟨j,hz⟩
  let Idx := J0 ⊕ J1
  let : Fintype J0 := Fintype.ofFinite J0
  let : Fintype J1 := Fintype.ofFinite J1
  let c : Idx → ActualRelativeCurve Ω := Sum.elim c0 c1
  refine ⟨e,q,r,hqi,hri,hqe,hre,Idx,inferInstance,c,?_,?_,?_⟩
  · intro i j hij
    cases i with
    | inl i =>
      cases j with
      | inl j => exact hd0 i j (fun hh => hij (congrArg Sum.inl hh))
      | inr j => exact h01 i j
    | inr i =>
      cases j with
      | inl j => exact (h01 j i).symm
      | inr j => exact hd1 i j (fun hh => hij (congrArg Sum.inr hh))
  · have hunion : (⋃ i : Idx,(c i).relativeCarrier) =
        (Ω ∩ ((Subtype.val : C → ℂ) '' range q)) ∪
        (Ω ∩ ((Subtype.val : C → ℂ) '' range r)) := by
      rw [← hu0,← hu1]
      exact iUnion_sum
    rw [hunion]
    ext z
    constructor
    · rintro (⟨hz,zz,_hzq,rfl⟩ | ⟨hz,zz,_hzr,rfl⟩)
      · exact ⟨zz.property,hz⟩
      · exact ⟨zz.property,hz⟩
    · rintro ⟨hzC,hzΩ⟩
      have hz : (⟨z,hzC⟩ : C) ∈ range q ∪ range r := hfull.symm ▸ mem_univ _
      rcases hz with hz | hz
      · exact Or.inl ⟨hzΩ,⟨⟨z,hzC⟩,hz,rfl⟩⟩
      · exact Or.inr ⟨hzΩ,⟨⟨z,hzC⟩,hz,rfl⟩⟩
  · intro i
    cases i with
    | inl i =>
      exact ⟨i.val.val.1,i.val.val.2,(hE0 i.val i.val.property).1,
        (hE0 i.val i.val.property).2.1,(hE0 i.val i.val.property).2.2.1,
        Or.inl ⟨ht0 i,hc0 i,hv0 i⟩⟩
    | inr i =>
      exact ⟨i.val.val.1,i.val.val.2,(hE1 i.val i.val.property).1,
        (hE1 i.val i.val.property).2.1,(hE1 i.val i.val.property).2.2.1,
        Or.inr ⟨ht1 i,hc1 i,hv1 i⟩⟩
end MCWDClassification
