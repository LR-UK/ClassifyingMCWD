module
public import MCWDClassification.EmbeddedOpenEdgeSubarcs
public import MCWDClassification.FiniteExplicitOpenEdgeDeduplication
public import MCWDClassification.FiniteAnalyticAxisArcPatches
@[expose] public section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function
namespace MCWDClassification

/-- Retain the SAME ambient regular analytic extension through existing
finite vertex cuts and exact geometric carrier deduplication. The selected
certificate retains its original curve index, so its analytic witness is
restricted to the actual edge interval without differentiating clamping. -/
theorem finite_explicit_open_arc_cover_axis_subdivision
    (S : Set ℂ)
    {ι : Type*} [Fintype ι] (γ : ι → ℝ → S)
    (hc : ∀ i,ContinuousOn (γ i) (Icc 0 1))
    (hi : ∀ i,InjOn (γ i) (Icc 0 1))
    (ho : ∀ i,IsOpen (γ i '' Ioo 0 1))
    (hmetric : ∀ i,∃ β : ℝ → ℂ,AnalyticOnNhd ℝ β (Icc 0 1) ∧
      (∀ t ∈ Icc 0 1,deriv β t ≠ 0) ∧ (∀ t ∈ Icc 0 1,β t = (γ i t : ℂ)) ∧
          ∃ (e : OpenPartialHomeomorph ℂ ℂ) (d : ℝ),
            AnalyticOnNhd ℂ e e.source ∧ AnalyticOnNhd ℂ e.symm e.target ∧ d ≠ 0 ∧
            (∀ t ∈ Icc 0 1,(((d*t : ℝ) : ℂ)*Complex.I) ∈ e.target) ∧
            ∀ t : ℝ,β t = e.symm (((d*t : ℝ) : ℂ)*Complex.I))
    (hcover : (⋃ i,γ i '' Icc 0 1) = univ) (W : Finset S) :
    ∃ (V : Finset S) (F : Finset (Set S)),W ⊆ V ∧ (⋃ A ∈ F,A) = univ ∧
      (∀ A ∈ F,IsCompact A ∧ IsClosed A ∧ IsOpen (A \ (V : Set S)) ∧
        IsPreconnected (A \ (V : Set S)) ∧ closure (A \ (V : Set S)) = A ∧
        Disjoint (A \ (V : Set S)) (V : Set S) ∧ frontier (A \ (V : Set S)) ⊆ (V : Set S) ∧
        ∃ (δ : ℝ → S) (a b : ℝ),a < b ∧ ContinuousOn δ (Icc a b) ∧ InjOn δ (Icc a b) ∧
          A = δ '' Icc a b ∧ A \ (V : Set S) = δ '' Ioo a b ∧
          frontier (A \ (V : Set S)) = {δ a,δ b} ∧
          δ a ≠ δ b ∧ δ a ∈ V ∧ δ b ∈ V ∧
          ∃ β : ℝ → ℂ,AnalyticOnNhd ℝ β (Icc a b) ∧
            (∀ t ∈ Icc a b,deriv β t ≠ 0) ∧ (∀ t ∈ Icc a b,β t = (δ t : ℂ)) ∧
          ∃ (e : OpenPartialHomeomorph ℂ ℂ) (d : ℝ),
            AnalyticOnNhd ℂ e e.source ∧ AnalyticOnNhd ℂ e.symm e.target ∧ d ≠ 0 ∧
            (∀ t ∈ Icc a b,(((d*t : ℝ) : ℂ)*Complex.I) ∈ e.target) ∧
            ∀ t : ℝ,β t = e.symm (((d*t : ℝ) : ℂ)*Complex.I)) ∧
      ∀ A ∈ F,∀ B ∈ F,A ≠ B → Disjoint (A \ (V : Set S)) (B \ (V : Set S)) ∧
        A ∩ B ⊆ (V : Set S) := by
  classical
  let V : Finset S := W ∪ (Finset.univ.image (fun x => γ x 0) ∪ Finset.univ.image (fun x => γ x 1))
  have hv0 (x : ι) : γ x 0 ∈ (V : Set S) :=
    Finset.mem_union_right W (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨x,Finset.mem_univ x,rfl⟩))
  have hv1 (x : ι) : γ x 1 ∈ (V : Set S) :=
    Finset.mem_union_right W (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x,Finset.mem_univ x,rfl⟩))
  have hsplit (x : ι) := finite_explicit_open_unit_arc_vertex_subdivision
    (γ x) (hc x) (hi x) (ho x) (V : Set S) V.finite_toSet (hv0 x) (hv1 x)
  choose E hE hcc _hoo _hdis using hsplit
  let I := Σ x : ι,{q // q ∈ E x}
  let ψ : I → ℝ → S := fun i => γ i.1
  let a : I → ℝ := fun i => i.2.val.1
  let b : I → ℝ := fun i => i.2.val.2
  have hspec (i : I) := hE i.1 i.2.val i.2.property
  obtain ⟨F,hF,hFcover,hcert,hpair⟩ := finite_explicit_open_embedded_interval_deduplication
    (Finset.univ : Finset I) ψ a b (V : Set S)
    (fun i _ => (hspec i).2.1)
    (fun i _ => (hspec i).2.2.2.1)
    (fun i _ => (hspec i).2.2.2.2.1)
    (fun i _ => (hspec i).2.2.2.2.2.1)
    (fun i _ => (hspec i).2.2.2.2.2.2.1)
    (fun i _ => (hspec i).2.2.2.2.2.2.2.1)
    (fun i _ => (hspec i).2.2.2.2.2.2.2.2)
  have hrawcover : (⋃ i ∈ (Finset.univ : Finset I),ψ i '' Icc (a i) (b i)) = univ := by
    apply eq_univ_iff_forall.mpr
    intro x
    have hx : x ∈ ⋃ y,γ y '' Icc 0 1 := by rw [hcover];trivial
    obtain ⟨y,hxy⟩ := mem_iUnion.mp hx
    rw [←hcc y] at hxy
    obtain ⟨q,hq,hxq⟩ := mem_iUnion₂.mp hxy
    exact mem_iUnion₂.mpr ⟨⟨y,⟨q,hq⟩⟩,Finset.mem_univ _,hxq⟩
  refine ⟨V,F,Finset.subset_union_left,hFcover.trans hrawcover,?_,hpair⟩
  intro A hA
  rcases hcert A hA with ⟨hK,hcl,ho,hpre,hdense,havoid,hfr,i,hi,hAi,hOi,hfront,hne,hv0',hv1'⟩
  rcases hspec i with ⟨hleft,hlt,hright,hc,hinj,_,_,_,_⟩
  obtain ⟨β,hβa,hβd,hβv,e,d,he,hei,hd,htarget,hformula⟩ := hmetric i.1
  have hs : Icc (a i) (b i) ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc hleft hright
  exact ⟨hK,hcl,ho,hpre,hdense,havoid,hfr,ψ i,a i,b i,hlt,hc,hinj,hAi,hOi,hfront,hne,hv0',hv1',
    β,hβa.mono hs,(fun t ht => hβd t (hs ht)),(fun t ht => hβv t (hs ht)),e,d,he,hei,hd,(fun t ht => htarget t (hs ht)),hformula⟩
end MCWDClassification
