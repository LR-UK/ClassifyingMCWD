module
public import MCWDClassification.SubtypePathIntervalActualCrosscut
public import MCWDClassification.FinitePathOccupiedSubdivision
@[expose] public section
noncomputable section
open Set Function
open scoped unitInterval
namespace MCWDClassification

/-- Finite actual crosscuts obtained by splitting the ORIGINAL subtype
path at its actual finite transition markers. All original real parameter
intervals, exact affine traces and exact variations remain visible. -/
theorem finite_subtype_path_actual_relative_crosscuts
    {C Ω : Set ℂ} (hΩ : IsOpen Ω) (hC : C ⊆ closure Ω)
    {x y : C} (q : Path x y) (hqi : Injective q)
    (V : Set C) (hV : V.Finite) (hx : x ∈ V) (hy : y ∈ V)
    (houtside : ∀ z ∈ V,(z : ℂ) ∉ Ω)
    (hfront : range q ∩ frontier ((Subtype.val : C → ℂ) ⁻¹' Ω) ⊆ V) :
    ∃ (E : Finset (ℝ × ℝ)) (J : Set E),J.Finite ∧
      (∀ ab ∈ E,0 ≤ ab.1 ∧ ab.1 < ab.2 ∧ ab.2 ≤ 1 ∧
        q.extend ab.1 ∈ V ∧ q.extend ab.2 ∈ V ∧ Disjoint (q.extend '' Ioo ab.1 ab.2) V) ∧
      ∃ c : J → ActualRelativeCurve Ω,
        (∀ ab : J,∀ t : I,(c ab).trace t =
          (q.extend (ab.val.val.1+(ab.val.val.2-ab.val.val.1)*(t : ℝ)) : ℂ)) ∧
        (∀ ab : J,(c ab).relativeCarrier =
          (fun t => (q.extend t : ℂ)) '' Ioo ab.val.val.1 ab.val.val.2) ∧
        (∀ ab : J,eVariationOn
          (fun t => NoWanderingDomains.stereoEmbed ((c ab).trace t : OnePoint ℂ)) univ =
          eVariationOn (fun t => NoWanderingDomains.stereoEmbed (q.extend t : OnePoint ℂ))
            (Icc ab.val.val.1 ab.val.val.2)) ∧
        (∀ ab cd : J,ab ≠ cd → Disjoint (c ab).relativeCarrier (c cd).relativeCarrier) ∧
        (⋃ ab : J,(c ab).relativeCarrier) = Ω ∩ ((Subtype.val : C → ℂ) '' range q) := by
  classical
  let W : Set C := (Subtype.val : C → ℂ) ⁻¹' Ω
  obtain ⟨E,J,hJ,hE,hocc,_hout,hdis,hcover,_hclosed,_hclW⟩ :=
    finite_injective_path_occupied_subdivision q hqi V W hV hx hy hfront
  have hcut (ab : J) := subtype_path_interval_actual_crosscut hΩ hC q hqi
    (hE ab.val ab.val.property).1 (hE ab.val ab.val.property).2.1
    (hE ab.val ab.val.property).2.2.1
    (houtside _ (hE ab.val ab.val.property).2.2.2.1)
    (houtside _ (hE ab.val ab.val.property).2.2.2.2.1)
    (fun t ht => ((hocc ab.val).mp ab.property) ⟨t,ht,rfl⟩)
  choose c htrace hcarrier _hinj _hrange hvar using hcut
  refine ⟨E,J,hJ,hE,c,htrace,hcarrier,hvar,?_,?_⟩
  · intro ab cd hne
    rw [hcarrier ab,hcarrier cd]
    apply disjoint_left.mpr
    rintro z ⟨s,hs,hsz⟩ ⟨t,ht,htz⟩
    have heq : q.extend s = q.extend t := Subtype.val_injective (hsz.trans htz.symm)
    have hne' : ab.val.val ≠ cd.val.val := by
      intro h
      exact hne (Subtype.ext (Subtype.ext h))
    exact disjoint_left.mp (hdis ab.val ab.val.property cd.val cd.val.property hne')
      ⟨s,hs,rfl⟩ ⟨t,ht,heq.symm⟩
  · ext z
    constructor
    · intro hz
      obtain ⟨ab,hz⟩ := mem_iUnion.mp hz
      rw [hcarrier ab] at hz
      obtain ⟨t,ht,rfl⟩ := hz
      have hW : q.extend t ∈ W := ((hocc ab.val).mp ab.property) ⟨t,ht,rfl⟩
      have hmem : q.extend t ∈ range q := by
        have ht' : t ∈ Icc (0 : ℝ) 1 :=
          ⟨(hE ab.val ab.val.property).1.trans ht.1.le,
            ht.2.le.trans (hE ab.val ab.val.property).2.2.1⟩
        exact ⟨⟨t,ht'⟩,q.extend_apply ht' |>.symm⟩
      exact ⟨hW,⟨q.extend t,hmem,rfl⟩⟩
    · rintro ⟨hz,zz,hzq,rfl⟩
      have hnot : zz ∉ V := fun hv => houtside zz hv hz
      have hW : zz ∈ W := hz
      have hmem : zz ∈ W ∩ (range q \ V) := ⟨hW,hzq,hnot⟩
      rw [← hcover] at hmem
      obtain ⟨ab,hj,hmem⟩ := mem_iUnion₂.mp hmem
      refine mem_iUnion.mpr ⟨⟨ab,hj⟩,?_⟩
      rw [hcarrier]
      obtain ⟨t,ht,heq⟩ := hmem
      exact ⟨t,ht,congrArg Subtype.val heq⟩
end MCWDClassification
