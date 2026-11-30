module
public import MCWDClassification.AnalyticExtendedHalfArcExactAxisParameter
public import MCWDClassification.FiniteAnalyticExtendedHalfArcPatches
public import MCWDClassification.EmbeddedHalfArcGermRestriction
@[expose] public section
noncomputable section
open Set Function Filter
open scoped Topology
namespace MCWDClassification

/-- Actual finite extended half-germs give local OPEN carrier arcs with
retained regular ANALYTIC AMBIENT extensions. Carrier clamping is used only
outside [0,1]; no derivative of a clamped or topological corner parameter is
asserted. Geometric representatives, windows, open edges and cover are derived. -/
theorem finite_analytic_extended_half_germs_axis_arc_patch
    {ι : Type*} [Fintype ι] (S : Set ℂ) (γ : ι → ℝ → ℂ) (A : ι → Set ℂ)
    (p : ℂ) (hpS : p ∈ S)
    (hc : ∀ i,ContinuousOn (γ i) (Icc 0 1))
    (hi : ∀ i,InjOn (γ i) (Icc 0 1)) (hzero : ∀ i,γ i 0 = p)
    (hS : ∀ i,γ i '' Icc 0 1 ⊆ S)
    (hA : ∀ i,FunctionTheory.HasRegularAnalyticArcAt (A i) p)
    (hextend : ∀ i,∀ᶠ z in 𝓝 p,z ∈ γ i '' Icc 0 1 → z ∈ A i)
    (hgerm : ∀ᶠ z in 𝓝 p,z ∈ S ↔ z ∈ ⋃ i,γ i '' Icc 0 1) :
    ∃ (T : Finset (ℝ → S)) (M : Set S),
      (∀ η ∈ T,ContinuousOn η (Icc 0 1) ∧ InjOn η (Icc 0 1) ∧
        IsOpen (η '' Ioo 0 1) ∧
        ∃ β : ℝ → ℂ,AnalyticOnNhd ℝ β (Icc 0 1) ∧
          (∀ t ∈ Icc 0 1,deriv β t ≠ 0) ∧ (∀ t ∈ Icc 0 1,β t = (η t : ℂ)) ∧
          ∃ (e : OpenPartialHomeomorph ℂ ℂ) (d : ℝ),
            AnalyticOnNhd ℂ e e.source ∧ AnalyticOnNhd ℂ e.symm e.target ∧ d ≠ 0 ∧
            (∀ t ∈ Icc (0 : ℝ) 1,(((d*t : ℝ) : ℂ)*Complex.I) ∈ e.target) ∧
            ∀ t : ℝ,β t = e.symm (((d*t : ℝ) : ℂ)*Complex.I)) ∧
      IsOpen M ∧ (⟨p,hpS⟩ : S) ∈ M ∧ M ⊆ ⋃ η ∈ T,η '' Icc 0 1 := by
  classical
  have hpair0 (i j : ι) := analytic_extended_half_arcs_coincide_or_intersection_isolated
    (γ i) (γ j) p (hc i) (hi i) (hzero i) (hc j) (hi j) (hzero j)
    (hA i) (hA j) (hextend i) (hextend j)
  obtain ⟨U,F,j,δ,N,hU,hpU,hlabel,hrep,hscale,hdata,hpair,hN,hpN,hNU,hcover⟩ :=
    finite_embedded_germ_star_representatives S γ p hc hi hzero hS hgerm hpair0
  have hδextend (B : F) : ∀ᶠ z in 𝓝 p,z ∈ δ B '' Icc 0 1 → z ∈ A (j B) := by
    filter_upwards [hextend (j B)] with z hz hzδ
    have hzB := ((hdata B).2.2.2 hzδ).2
    rw [hrep B] at hzB
    exact hz hzB.2
  have hparam (B : F) := analytic_extended_half_arc_exact_axis_parameter (δ B) p
    (hdata B).1 (hdata B).2.1 (hdata B).2.2.1 (hA (j B)) (hδextend B) N hN hpN
  choose a β ha ha1 hsmall hβa hβd hβi hβ0 hβ1 hcc hoo hchart using hparam
  have hβS (B : F) : β B '' Icc 0 1 ⊆ S := by
    rw [hcc B]
    exact ((image_mono (Icc_subset_Icc le_rfl (ha1 B).le)).trans (hdata B).2.2.2).trans inter_subset_left
  have hδopen (B : F) := finite_compact_star_punctured_branch_isOpen S δ p
    (fun B => (hdata B).1) (fun B => (hdata B).2.1) (fun B => (hdata B).2.2.1)
    hpair N hN hcover B (ha B) (ha1 B).le
    ((image_mono Ioo_subset_Icc_self).trans (hsmall B))
  choose η hηc hηi hagree himage using (fun B : F =>
    exists_carrier_unit_arc_parameter S (β B) (hβa B).continuousOn (hβi B) (hβS B))
  have hnear : ∀ᶠ z in 𝓝 p,∀ B : F,z ∈ δ B '' Icc 0 1 ↔ z ∈ δ B '' Icc 0 (a B) := by
    apply Filter.eventually_all.mpr
    intro B
    exact embedded_half_arc_initial_germ_eq (δ B) p (hdata B).1 (hdata B).2.1
      (hdata B).2.2.1 (ha B) (ha1 B).le
  obtain ⟨O,hO,hOo,hpO⟩ := _root_.mem_nhds_iff.mp hnear
  let T : Finset (ℝ → S) := Finset.univ.image η
  let M : Set S := (Subtype.val : S → ℂ) ⁻¹' (N ∩ O)
  refine ⟨T,M,?_,(hN.inter hOo).preimage continuous_subtype_val,⟨hpN,hpO⟩,?_⟩
  · intro ζ hζ
    obtain ⟨B,_,rfl⟩ := Finset.mem_image.mp hζ
    refine ⟨(hηc B).continuousOn,hηi B,?_,β B,hβa B,hβd B,?_,hchart B⟩
    · rw [himage B (Ioo 0 1) Ioo_subset_Icc_self,hoo B]
      exact hδopen B
    · intro t ht
      exact (hagree B t ht).symm
  · intro x hx
    obtain ⟨B,hB⟩ := mem_iUnion.mp (hcover ⟨x.property,hx.1⟩)
    have hxshort := (hO hx.2 B).mp hB
    have hxβ : (x : ℂ) ∈ β B '' Icc 0 1 := by rwa [hcc B]
    have hxη : x ∈ η B '' Icc 0 1 := by rw [himage B (Icc 0 1) Subset.rfl];exact hxβ
    exact mem_iUnion₂.mpr ⟨η B,Finset.mem_image.mpr ⟨B,Finset.mem_univ B,rfl⟩,hxη⟩
end MCWDClassification
