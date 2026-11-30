module
public import MCWDClassification.FiniteAxisAnalyticArcSubdivision
public import Mathlib.Topology.Compactness.Compact
@[expose] public section
noncomputable section
open Set Function
namespace MCWDClassification

/-- Retain each local ambient analytic witness while compactness turns finite local multi-branch patches into an ACTUAL
finite global arc cover. A hub need not admit a real or half-line chart.
Every selected curve is retained from a local patch, with its open edge. -/
theorem compact_finite_local_analytic_axis_arc_cover
    (S : Set ℂ) [CompactSpace S]
    (hpatch : ∀ x : S,∃ (F : Finset (ℝ → S)) (N : Set S),
      (∀ γ ∈ F,ContinuousOn γ (Icc 0 1) ∧ InjOn γ (Icc 0 1) ∧ IsOpen (γ '' Ioo 0 1) ∧
        ∃ β : ℝ → ℂ,AnalyticOnNhd ℝ β (Icc 0 1) ∧
          (∀ t ∈ Icc 0 1,deriv β t ≠ 0) ∧ (∀ t ∈ Icc 0 1,β t = (γ t : ℂ)) ∧
          ∃ (e : OpenPartialHomeomorph ℂ ℂ) (d : ℝ),
            AnalyticOnNhd ℂ e e.source ∧ AnalyticOnNhd ℂ e.symm e.target ∧ d ≠ 0 ∧
            (∀ t ∈ Icc 0 1,(((d*t : ℝ) : ℂ)*Complex.I) ∈ e.target) ∧
            ∀ t : ℝ,β t = e.symm (((d*t : ℝ) : ℂ)*Complex.I)) ∧
      IsOpen N ∧ x ∈ N ∧ N ⊆ ⋃ γ ∈ F,γ '' Icc 0 1) :
    ∃ F : Finset (ℝ → S),
      (∀ γ ∈ F,ContinuousOn γ (Icc 0 1) ∧ InjOn γ (Icc 0 1) ∧ IsOpen (γ '' Ioo 0 1) ∧
        ∃ β : ℝ → ℂ,AnalyticOnNhd ℝ β (Icc 0 1) ∧
          (∀ t ∈ Icc 0 1,deriv β t ≠ 0) ∧ (∀ t ∈ Icc 0 1,β t = (γ t : ℂ)) ∧
          ∃ (e : OpenPartialHomeomorph ℂ ℂ) (d : ℝ),
            AnalyticOnNhd ℂ e e.source ∧ AnalyticOnNhd ℂ e.symm e.target ∧ d ≠ 0 ∧
            (∀ t ∈ Icc 0 1,(((d*t : ℝ) : ℂ)*Complex.I) ∈ e.target) ∧
            ∀ t : ℝ,β t = e.symm (((d*t : ℝ) : ℂ)*Complex.I)) ∧
      (⋃ γ ∈ F,γ '' Icc 0 1) = univ := by
  classical
  choose F N hlocal hNo hxN hNcover using hpatch
  have hcover : (univ : Set S) ⊆ ⋃ x,N x := fun x _ => mem_iUnion.mpr ⟨x,hxN x⟩
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover N hNo hcover
  let T := s.biUnion F
  have hT (γ : ℝ → S) : γ ∈ T ↔ ∃ x ∈ s,γ ∈ F x := Finset.mem_biUnion
  refine ⟨T,?_,?_⟩
  · intro γ hγ
    obtain ⟨x,_,hx⟩ := (hT γ).mp hγ
    exact hlocal x γ hx
  · apply eq_univ_iff_forall.mpr
    intro x
    obtain ⟨y,hy,hxy⟩ := mem_iUnion₂.mp (hs (mem_univ x))
    obtain ⟨γ,hγ,hxγ⟩ := mem_iUnion₂.mp (hNcover y hxy)
    exact mem_iUnion₂.mpr ⟨γ,(hT γ).mpr ⟨y,hy,hγ⟩,hxγ⟩

/-- Retain ambient analytic witnesses through finite selection, cuts and deduplication.
Finite local embedded star patches suffice for a finite actual closed/
open edge subdivision with any prescribed vertices. The global cover and
all intersections are conclusions, not graph or normalization premises. -/
theorem compact_local_analytic_axis_arc_subdivision
    (S : Set ℂ) [CompactSpace S]
    (hpatch : ∀ x : S,∃ (F : Finset (ℝ → S)) (N : Set S),
      (∀ γ ∈ F,ContinuousOn γ (Icc 0 1) ∧ InjOn γ (Icc 0 1) ∧ IsOpen (γ '' Ioo 0 1) ∧
        ∃ β : ℝ → ℂ,AnalyticOnNhd ℝ β (Icc 0 1) ∧
          (∀ t ∈ Icc 0 1,deriv β t ≠ 0) ∧ (∀ t ∈ Icc 0 1,β t = (γ t : ℂ)) ∧
          ∃ (e : OpenPartialHomeomorph ℂ ℂ) (d : ℝ),
            AnalyticOnNhd ℂ e e.source ∧ AnalyticOnNhd ℂ e.symm e.target ∧ d ≠ 0 ∧
            (∀ t ∈ Icc 0 1,(((d*t : ℝ) : ℂ)*Complex.I) ∈ e.target) ∧
            ∀ t : ℝ,β t = e.symm (((d*t : ℝ) : ℂ)*Complex.I)) ∧
      IsOpen N ∧ x ∈ N ∧ N ⊆ ⋃ γ ∈ F,γ '' Icc 0 1)
    (W : Finset S) :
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
  obtain ⟨F,hF,hcover⟩ := compact_finite_local_analytic_axis_arc_cover S hpatch
  let γ : F → ℝ → S := fun i => i.val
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
  exact finite_explicit_open_arc_cover_axis_subdivision S γ
    (fun i => (hF i.val i.property).1) (fun i => (hF i.val i.property).2.1)
    (fun i => (hF i.val i.property).2.2.1) (fun i => (hF i.val i.property).2.2.2) hcover' W
end MCWDClassification
