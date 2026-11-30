module
public import MCWDClassification.CompactRealHalfLineArcCover
public import MCWDClassification.EmbeddedOpenEdgeSubarcs
public import MCWDClassification.FiniteExplicitOpenEdgeDeduplication
@[expose] public section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function
namespace MCWDClassification

/-- Construct a finite ACTUAL embedded-arc subdivision of a compact carrier
with real interior charts and centred half-line endpoint charts. Closed
carriers, regular open edges and prescribed vertices are retained; distinct
carriers intersect only at the constructed vertices. This does not yet
classify connected components as intervals or exclude cycles. -/
theorem compact_real_halfline_finite_arc_subdivision
    (K : Type*) [TopologicalSpace K] [T2Space K] [CompactSpace K]
    (hcharts : ∀ x : K,(∃ e : OpenPartialHomeomorph K ℝ,x ∈ e.source) ∨
      (∃ e : OpenPartialHomeomorph K NNReal,x ∈ e.source ∧ e x = 0))
    (W : Finset K) :
    ∃ (V : Finset K) (F : Finset (Set K)),W ⊆ V ∧ (⋃ A ∈ F,A) = univ ∧
      (∀ A ∈ F,IsCompact A ∧ IsClosed A ∧ IsOpen (A \ (V : Set K)) ∧
        IsPreconnected (A \ (V : Set K)) ∧ closure (A \ (V : Set K)) = A ∧
        Disjoint (A \ (V : Set K)) (V : Set K) ∧ frontier (A \ (V : Set K)) ⊆ (V : Set K) ∧
        ∃ (γ : ℝ → K) (a b : ℝ),a < b ∧ ContinuousOn γ (Icc a b) ∧ InjOn γ (Icc a b) ∧
          A = γ '' Icc a b ∧ A \ (V : Set K) = γ '' Ioo a b ∧
          frontier (A \ (V : Set K)) = {γ a,γ b} ∧
          γ a ≠ γ b ∧ γ a ∈ V ∧ γ b ∈ V) ∧
      ∀ A ∈ F,∀ B ∈ F,A ≠ B → Disjoint (A \ (V : Set K)) (B \ (V : Set K)) ∧
        A ∩ B ⊆ (V : Set K) := by
  classical
  obtain ⟨s,γ,N,hlocal,_,hcoverA⟩ := finite_closed_embedded_arc_cover_of_real_or_halfline_charts K hcharts
  let V : Finset K := W ∪ (s.image (fun x => γ x 0) ∪ s.image (fun x => γ x 1))
  have hv0 (x : {x // x ∈ s}) : γ x 0 ∈ (V : Set K) :=
    Finset.mem_union_right W (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨x,x.property,rfl⟩))
  have hv1 (x : {x // x ∈ s}) : γ x 1 ∈ (V : Set K) :=
    Finset.mem_union_right W (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x,x.property,rfl⟩))
  have hsplit (x : {x // x ∈ s}) := finite_explicit_open_unit_arc_vertex_subdivision
    (γ x) (hlocal x).1 (hlocal x).2.1 (hlocal x).2.2.1 (V : Set K) V.finite_toSet (hv0 x) (hv1 x)
  choose E hE hcc _hoo _hdis using hsplit
  let I := Σ x : {x // x ∈ s},{q // q ∈ E x}
  let ψ : I → ℝ → K := fun i => γ i.1
  let a : I → ℝ := fun i => i.2.val.1
  let b : I → ℝ := fun i => i.2.val.2
  have hspec (i : I) := hE i.1 i.2.val i.2.property
  obtain ⟨F,hF,hcover,hcert,hpair⟩ := finite_explicit_open_embedded_interval_deduplication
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
    have hx : x ∈ ⋃ y ∈ s,γ y '' Icc 0 1 := by rw [hcoverA];trivial
    obtain ⟨y,hy,hxy⟩ := mem_iUnion₂.mp hx
    rw [←hcc ⟨y,hy⟩] at hxy
    obtain ⟨q,hq,hxq⟩ := mem_iUnion₂.mp hxy
    exact mem_iUnion₂.mpr ⟨⟨⟨y,hy⟩,⟨q,hq⟩⟩,Finset.mem_univ _,hxq⟩
  refine ⟨V,F,Finset.subset_union_left,hcover.trans hrawcover,?_,hpair⟩
  intro A hA
  rcases hcert A hA with ⟨hK,hcl,ho,hpre,hdense,havoid,hfr,i,hi,hAi,hOi,hfront,hne,hv0',hv1'⟩
  rcases hspec i with ⟨_,hlt,_,hc,hinj,_,_,_,_⟩
  exact ⟨hK,hcl,ho,hpre,hdense,havoid,hfr,ψ i,a i,b i,hlt,hc,hinj,hAi,hOi,hfront,hne,hv0',hv1'⟩
end MCWDClassification
