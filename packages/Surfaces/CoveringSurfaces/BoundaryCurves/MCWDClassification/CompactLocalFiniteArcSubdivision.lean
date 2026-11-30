module
public import MCWDClassification.FiniteOpenArcCoverSubdivision
public import Mathlib.Topology.Compactness.Compact
@[expose] public section
noncomputable section
open Set Function
namespace MCWDClassification

/-- Compactness turns finite local multi-branch patches into an ACTUAL
finite global arc cover. A hub need not admit a real or half-line chart.
Every selected curve is retained from a local patch, with its open edge. -/
theorem compact_finite_local_open_arc_cover
    (K : Type*) [TopologicalSpace K] [T2Space K] [CompactSpace K]
    (hpatch : ∀ x : K,∃ (F : Finset (ℝ → K)) (N : Set K),
      (∀ γ ∈ F,ContinuousOn γ (Icc 0 1) ∧ InjOn γ (Icc 0 1) ∧ IsOpen (γ '' Ioo 0 1)) ∧
      IsOpen N ∧ x ∈ N ∧ N ⊆ ⋃ γ ∈ F,γ '' Icc 0 1) :
    ∃ F : Finset (ℝ → K),
      (∀ γ ∈ F,ContinuousOn γ (Icc 0 1) ∧ InjOn γ (Icc 0 1) ∧ IsOpen (γ '' Ioo 0 1)) ∧
      (⋃ γ ∈ F,γ '' Icc 0 1) = univ := by
  classical
  choose F N hlocal hNo hxN hNcover using hpatch
  have hcover : (univ : Set K) ⊆ ⋃ x,N x := fun x _ => mem_iUnion.mpr ⟨x,hxN x⟩
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover N hNo hcover
  let T := s.biUnion F
  have hT (γ : ℝ → K) : γ ∈ T ↔ ∃ x ∈ s,γ ∈ F x := Finset.mem_biUnion
  refine ⟨T,?_,?_⟩
  · intro γ hγ
    obtain ⟨x,_,hx⟩ := (hT γ).mp hγ
    exact hlocal x γ hx
  · apply eq_univ_iff_forall.mpr
    intro x
    obtain ⟨y,hy,hxy⟩ := mem_iUnion₂.mp (hs (mem_univ x))
    obtain ⟨γ,hγ,hxγ⟩ := mem_iUnion₂.mp (hNcover y hxy)
    exact mem_iUnion₂.mpr ⟨γ,(hT γ).mpr ⟨y,hy,hγ⟩,hxγ⟩

/-- Finite local embedded star patches suffice for a finite actual closed/
open edge subdivision with any prescribed vertices. The global cover and
all intersections are conclusions, not graph or normalization premises. -/
theorem compact_local_finite_open_arc_subdivision
    (K : Type*) [TopologicalSpace K] [T2Space K] [CompactSpace K]
    (hpatch : ∀ x : K,∃ (F : Finset (ℝ → K)) (N : Set K),
      (∀ γ ∈ F,ContinuousOn γ (Icc 0 1) ∧ InjOn γ (Icc 0 1) ∧ IsOpen (γ '' Ioo 0 1)) ∧
      IsOpen N ∧ x ∈ N ∧ N ⊆ ⋃ γ ∈ F,γ '' Icc 0 1)
    (W : Finset K) :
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
  obtain ⟨F,hF,hcover⟩ := compact_finite_local_open_arc_cover K hpatch
  let γ : F → ℝ → K := fun i => i.val
  have hcover' : (⋃ i : F,γ i '' Icc 0 1) = univ := by
    rw [←hcover]
    ext x
    constructor
    · intro hx
      obtain ⟨i,hi⟩ := mem_iUnion.mp hx
      exact mem_iUnion₂.mpr ⟨i.val,i.property,hi⟩
    · intro hx
      obtain ⟨i,hi,hxi⟩ := mem_iUnion₂.mp hx
      exact mem_iUnion.mpr ⟨⟨i,hi⟩,hxi⟩
  exact finite_explicit_open_arc_cover_subdivision γ
    (fun i => (hF i.val i.property).1) (fun i => (hF i.val i.property).2.1)
    (fun i => (hF i.val i.property).2.2) hcover' W
end MCWDClassification
