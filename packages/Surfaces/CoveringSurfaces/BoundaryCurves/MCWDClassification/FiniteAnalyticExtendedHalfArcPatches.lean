module
public import MCWDClassification.AnalyticExtendedHalfArcIntersections
public import MCWDClassification.FiniteEmbeddedGermStarRepresentatives
public import MCWDClassification.CompactLocalFiniteArcSubdivision
@[expose] public section
noncomputable section
open Set Function Filter
open scoped Topology
namespace MCWDClassification

/-- ACTUAL topological half-arcs with regular analytic full-curve extensions
supply a finite local open-arc patch. Coincident half-germs and isolated
intersections are derived, then geometric representatives and all short
windows/open edges are constructed. Original half-parameters need not be
analytic (in particular, corner coordinates need not be conformal). -/
theorem finite_analytic_extended_half_arcs_local_open_arc_patch
    {ι : Type*} [Fintype ι] (S : Set ℂ) (γ : ι → ℝ → ℂ) (A : ι → Set ℂ)
    (p : ℂ) (hpS : p ∈ S)
    (hc : ∀ i,ContinuousOn (γ i) (Icc 0 1))
    (hi : ∀ i,InjOn (γ i) (Icc 0 1)) (hzero : ∀ i,γ i 0 = p)
    (hS : ∀ i,γ i '' Icc 0 1 ⊆ S)
    (hA : ∀ i,FunctionTheory.HasRegularAnalyticArcAt (A i) p)
    (hextend : ∀ i,∀ᶠ z in 𝓝 p,z ∈ γ i '' Icc 0 1 → z ∈ A i)
    (hgerm : ∀ᶠ z in 𝓝 p,z ∈ S ↔ z ∈ ⋃ i,γ i '' Icc 0 1) :
    ∃ (T : Finset (ℝ → S)) (N : Set S),
      (∀ δ ∈ T,ContinuousOn δ (Icc 0 1) ∧ InjOn δ (Icc 0 1) ∧ IsOpen (δ '' Ioo 0 1)) ∧
      IsOpen N ∧ (⟨p,hpS⟩ : S) ∈ N ∧ N ⊆ ⋃ δ ∈ T,δ '' Icc 0 1 := by
  apply finite_embedded_branch_germs_local_open_arc_patch S γ p hpS hc hi hzero hS hgerm
  intro i j
  exact analytic_extended_half_arcs_coincide_or_intersection_isolated (γ i) (γ j) p
    (hc i) (hi i) (hzero i) (hc j) (hi j) (hzero j) (hA i) (hA j) (hextend i) (hextend j)

/-- A compact physical carrier with actual finite analytically extended
half-arc germs at EVERY point has an exact finite open/closed subdivision.
The finite cover, vertex cuts, geometric deduplication and global edge
intersections are conclusions. At a multi-branch hub no real chart on the
whole carrier is assumed. -/
theorem compact_analytic_extended_half_arc_subdivision
    (S : Set ℂ) (hS : IsCompact S)
    (hlocal : ∀ p ∈ S,∃ (m : ℕ) (γ : Fin m → ℝ → ℂ) (A : Fin m → Set ℂ),
      (∀ i,ContinuousOn (γ i) (Icc 0 1) ∧ InjOn (γ i) (Icc 0 1) ∧
        γ i 0 = p ∧ γ i '' Icc 0 1 ⊆ S) ∧
      (∀ i,FunctionTheory.HasRegularAnalyticArcAt (A i) p) ∧
      (∀ i,∀ᶠ z in 𝓝 p,z ∈ γ i '' Icc 0 1 → z ∈ A i) ∧
      (∀ᶠ z in 𝓝 p,z ∈ S ↔ z ∈ ⋃ i,γ i '' Icc 0 1))
    (W : Finset S) :
    ∃ (V : Finset S) (F : Finset (Set S)),W ⊆ V ∧ (⋃ A ∈ F,A) = univ ∧
      (∀ A ∈ F,IsCompact A ∧ IsClosed A ∧ IsOpen (A \ (V : Set S)) ∧
        IsPreconnected (A \ (V : Set S)) ∧ closure (A \ (V : Set S)) = A ∧
        Disjoint (A \ (V : Set S)) (V : Set S) ∧ frontier (A \ (V : Set S)) ⊆ (V : Set S) ∧
        ∃ (δ : ℝ → S) (a b : ℝ),a < b ∧ ContinuousOn δ (Icc a b) ∧ InjOn δ (Icc a b) ∧
          A = δ '' Icc a b ∧ A \ (V : Set S) = δ '' Ioo a b ∧
          frontier (A \ (V : Set S)) = {δ a,δ b} ∧
          δ a ≠ δ b ∧ δ a ∈ V ∧ δ b ∈ V) ∧
      ∀ A ∈ F,∀ B ∈ F,A ≠ B → Disjoint (A \ (V : Set S)) (B \ (V : Set S)) ∧
        A ∩ B ⊆ (V : Set S) := by
  let : CompactSpace S := isCompact_iff_compactSpace.mp hS
  apply compact_local_finite_open_arc_subdivision S ?_ W
  intro p
  obtain ⟨m,γ,A,hγ,hA,hextend,hgerm⟩ := hlocal p p.property
  exact finite_analytic_extended_half_arcs_local_open_arc_patch S γ A p p.property
    (fun i => (hγ i).1) (fun i => (hγ i).2.1) (fun i => (hγ i).2.2.1)
    (fun i => (hγ i).2.2.2) hA hextend hgerm
end MCWDClassification
