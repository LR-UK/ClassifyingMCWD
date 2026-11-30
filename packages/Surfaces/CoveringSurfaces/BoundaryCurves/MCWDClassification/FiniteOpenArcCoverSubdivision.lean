module
public import MCWDClassification.EmbeddedOpenEdgeSubarcs
public import MCWDClassification.FiniteExplicitOpenEdgeDeduplication
@[expose] public section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function
namespace MCWDClassification

/-- A finite cover by ACTUAL embedded arcs with open punctured edges gives
an endpoint-preserving finite subdivision. This extends the already checked
real/half-line construction to genuine multi-branch carriers, without
requiring a one-dimensional chart at a hub. All original closed/open images
are retained through finite vertex cuts and exact carrier deduplication. -/
theorem finite_explicit_open_arc_cover_subdivision
    {K : Type*} [TopologicalSpace K] [T2Space K]
    {ι : Type*} [Fintype ι] (γ : ι → ℝ → K)
    (hc : ∀ i,ContinuousOn (γ i) (Icc 0 1))
    (hi : ∀ i,InjOn (γ i) (Icc 0 1))
    (ho : ∀ i,IsOpen (γ i '' Ioo 0 1))
    (hcover : (⋃ i,γ i '' Icc 0 1) = univ) (W : Finset K) :
    ∃ (V : Finset K) (F : Finset (Set K)),W ⊆ V ∧ (⋃ A ∈ F,A) = univ ∧
      (∀ A ∈ F,IsCompact A ∧ IsClosed A ∧ IsOpen (A \ (V : Set K)) ∧
        IsPreconnected (A \ (V : Set K)) ∧ closure (A \ (V : Set K)) = A ∧
        Disjoint (A \ (V : Set K)) (V : Set K) ∧ frontier (A \ (V : Set K)) ⊆ (V : Set K) ∧
        ∃ (δ : ℝ → K) (a b : ℝ),a < b ∧ ContinuousOn δ (Icc a b) ∧ InjOn δ (Icc a b) ∧
          A = δ '' Icc a b ∧ A \ (V : Set K) = δ '' Ioo a b ∧
          frontier (A \ (V : Set K)) = {δ a,δ b} ∧
          δ a ≠ δ b ∧ δ a ∈ V ∧ δ b ∈ V) ∧
      ∀ A ∈ F,∀ B ∈ F,A ≠ B → Disjoint (A \ (V : Set K)) (B \ (V : Set K)) ∧
        A ∩ B ⊆ (V : Set K) := by
  classical
  let V : Finset K := W ∪ (Finset.univ.image (fun x => γ x 0) ∪ Finset.univ.image (fun x => γ x 1))
  have hv0 (x : ι) : γ x 0 ∈ (V : Set K) :=
    Finset.mem_union_right W (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨x,Finset.mem_univ x,rfl⟩))
  have hv1 (x : ι) : γ x 1 ∈ (V : Set K) :=
    Finset.mem_union_right W (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x,Finset.mem_univ x,rfl⟩))
  have hsplit (x : ι) := finite_explicit_open_unit_arc_vertex_subdivision
    (γ x) (hc x) (hi x) (ho x) (V : Set K) V.finite_toSet (hv0 x) (hv1 x)
  choose E hE hcc _hoo _hdis using hsplit
  let I := Σ x : ι,{q // q ∈ E x}
  let ψ : I → ℝ → K := fun i => γ i.1
  let a : I → ℝ := fun i => i.2.val.1
  let b : I → ℝ := fun i => i.2.val.2
  have hspec (i : I) := hE i.1 i.2.val i.2.property
  obtain ⟨F,hF,hFcover,hcert,hpair⟩ := finite_explicit_open_embedded_interval_deduplication
    (Finset.univ : Finset I) ψ a b (V : Set K)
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
  rcases hspec i with ⟨_,hlt,_,hc,hinj,_,_,_,_⟩
  exact ⟨hK,hcl,ho,hpre,hdense,havoid,hfr,ψ i,a i,b i,hlt,hc,hinj,hAi,hOi,hfront,hne,hv0',hv1'⟩
end MCWDClassification
