module
public import MCWDClassification.CanonicalCirclePathMetric
public import TauCeti.Topology.JordanCurve.Basic
@[expose] public section
noncomputable section
open Set Function Metric
open scoped ENNReal
namespace MCWDClassification

/-- TWO fixed original circle arcs cover a physical vertex circle. Their
only common points are the two opposite fixed endpoints, and each retains
an injective parameter and the existing one-turn spherical budget. -/
theorem physical_circle_two_reference_arcs (p : ℂ) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ β : Bool → ℝ → ℂ,
      (∀ b,ContinuousOn (β b) (Icc 0 1) ∧ InjOn (β b) (Icc 0 1) ∧
        β b '' Icc 0 1 ⊆ sphere p ρ ∧
        eVariationOn (fun t => NoWanderingDomains.stereoEmbed (β b t : OnePoint ℂ)) (Icc 0 1) ≤
          ENNReal.ofReal (4*Real.pi*ρ)) ∧
      (⋃ b,β b '' Icc 0 1) = sphere p ρ ∧
      (∀ b c,b ≠ c → (β b '' Icc 0 1) ∩ (β c '' Icc 0 1) ⊆ {p+(ρ : ℂ),p-(ρ : ℂ)}) := by
  let H := TauCeti.sphereCircleHomeomorph p hρ
  let F : Circle → ℂ := fun z => (H.symm z : ℂ)
  have hFc : Continuous F := continuous_subtype_val.comp H.symm.continuous
  have hFi : Injective F := Subtype.val_injective.comp H.symm.injective
  have hF (z : Circle) : F z = p+(ρ : ℂ)*(z : ℂ) := TauCeti.coe_sphereCircleHomeomorph_symm_apply p hρ z
  let α : Bool → Circle := fun b => if b then 1 else -1
  have hne (b : Bool) : α b ≠ α (!b) := by
    intro heq
    have hh := congrArg (fun z : Circle => (z : ℂ)) heq
    cases b <;> norm_num [α] at hh
  let q := fun b => Circle.path (α b) (α (!b))
  let β : Bool → ℝ → ℂ := fun b t => F ((q b).extend t)
  have hβ (b : Bool) : β b '' Icc 0 1 = F '' range (q b) := by
    change (F ∘ (q b).extend) '' Icc 0 1 = _
    rw [show (F ∘ (q b).extend) '' Icc 0 1 = F '' ((q b).extend '' Icc 0 1) from
      (image_image F (q b).extend (Icc 0 1)).symm,
      (q b).image_extend_of_subset (Subset.refl _)]
  have hβc (b : Bool) : Continuous (β b) := hFc.comp (q b).continuous_extend
  refine ⟨β,?_,?_,?_⟩
  · intro b
    refine ⟨(hβc b).continuousOn,?_,?_,?_⟩
    · intro s hs t ht heq
      have hqeq := hFi heq
      rw [(q b).extend_apply hs,(q b).extend_apply ht] at hqeq
      exact congrArg Subtype.val ((Circle.path_injective_of_ne (hne b)) hqeq)
    · rintro z ⟨t,ht,rfl⟩
      exact (H.symm ((q b).extend t)).property
    · have hmetric := circle_path_physical_spherical_variation p hρ (α b) (α (!b))
      have hcomp := eVariationOn.comp_le_of_monotoneOn
        (fun t : unitInterval => NoWanderingDomains.stereoEmbed (F (q b t) : OnePoint ℂ))
        (projIcc 0 1 zero_le_one) ((monotone_projIcc zero_le_one).monotoneOn (Icc 0 1))
        (mapsTo_univ _ _)
      exact hcomp.trans (by simpa only [hF] using hmetric)
  · ext z
    constructor
    · intro hz
      obtain ⟨b,t,ht,rfl⟩ := mem_iUnion.mp hz
      exact (H.symm ((q b).extend t)).property
    · intro hz
      let v : Circle := H ⟨z,hz⟩
      have hv : F v = z := congrArg Subtype.val (H.symm_apply_apply ⟨z,hz⟩)
      have hvr : v ∈ range (q true) ∪ range (q false) := by
        have hu : range (q true) ∪ range (q false) = univ := by
          simpa [q,α] using Circle.range_path_union_range_path (hne true)
        rw [hu]
        trivial
      rcases hvr with hvq | hvq
      · exact mem_iUnion.mpr ⟨true,hβ true ▸ ⟨v,hvq,hv⟩⟩
      · exact mem_iUnion.mpr ⟨false,hβ false ▸ ⟨v,hvq,hv⟩⟩
  · intro b c hbc z hz
    rw [hβ b,hβ c] at hz
    obtain ⟨v,hv,hvz⟩ := hz.1
    obtain ⟨w,hw,hwz⟩ := hz.2
    have hvw : v = w := hFi (hvz.trans hwz.symm)
    have hcb : c = !b := by cases b <;> cases c <;> simp_all
    subst c
    have hvboth : v ∈ range (Circle.path (α b) (α (!b))) ∩ range (Circle.path (α (!b)) (α b)) := by
      refine ⟨hv,?_⟩
      change w ∈ range (Circle.path (α (!b)) (α (!(!b)))) at hw
      rw [Bool.not_not] at hw
      exact hvw ▸ hw
    rw [Circle.range_path_inter_range_path (hne b)] at hvboth
    have hαmem (a : Bool) : F (α a) ∈ ({p+(ρ : ℂ),p-(ρ : ℂ)} : Set ℂ) := by
      cases a <;> simp [hF,α,sub_eq_add_neg]
    rcases hvboth with hv | hv
    · exact hvz ▸ (hv ▸ hαmem b)
    · rw [mem_singleton_iff] at hv
      exact hvz ▸ (hv ▸ hαmem (!b))
end MCWDClassification
