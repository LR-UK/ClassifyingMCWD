module
public import MCWDClassification.FiniteIntervalPartitionVariation
public import MCWDClassification.FiniteEmbeddedArcVertexSubdivision
@[expose] public section
noncomputable section
open Set Function
open scoped BigOperators ENNReal
namespace MCWDClassification

/-- The SAME physical embedded-arc subdivision has exact original metric
variation. Its parameter cover is DERIVED from its literal physical cover
and original injectivity; no sorted grid or metric identity is assumed. -/
theorem embedded_arc_subdivision_metric_variation
    {X Y : Type*} [PseudoEMetricSpace Y] (γ : ℝ → X) (F : X → Y)
    (hi : InjOn γ (Icc (0 : ℝ) 1)) (E : Finset (ℝ × ℝ))
    (hE : ∀ p ∈ E,0 ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ 1)
    (hcover : (⋃ p ∈ E,γ '' Icc p.1 p.2) = γ '' Icc (0 : ℝ) 1)
    (hdis : ∀ p ∈ E,∀ q ∈ E,p ≠ q →
      Disjoint (γ '' Ioo p.1 p.2) (γ '' Ioo q.1 q.2)) :
    (∑ p ∈ E,eVariationOn (F ∘ γ) (Icc p.1 p.2)) =
      eVariationOn (F ∘ γ) (Icc (0 : ℝ) 1) := by
  have hsub (p) (hp : p ∈ E) : Icc p.1 p.2 ⊆ Icc (0 : ℝ) 1 :=
    Icc_subset_Icc (hE p hp).1 (hE p hp).2.2
  apply finite_interval_partition_metric_variation (F ∘ γ) E 0 1 zero_le_one
    (fun p hp => (hE p hp).2.1) hsub
  · intro p hp q hq hpq
    apply disjoint_left.mpr
    intro t htp htq
    exact disjoint_left.mp (hdis p hp q hq hpq) ⟨t,htp,rfl⟩ ⟨t,htq,rfl⟩
  · ext t
    constructor
    · intro ht
      obtain ⟨p,hp,htp⟩ := mem_iUnion₂.mp ht
      exact hsub p hp htp
    · intro ht
      have hγt : γ t ∈ ⋃ p ∈ E,γ '' Icc p.1 p.2 := hcover.symm ▸ ⟨t,ht,rfl⟩
      obtain ⟨p,hp,s,hs,hst⟩ := mem_iUnion₂.mp hγt
      have heq : s = t := hi (hsub p hp hs) ht hst
      exact mem_iUnion₂.mpr ⟨p,hp,heq ▸ hs⟩

/-- Add exact variation to the EXISTING finite actual vertex subdivision,
without changing its intervals, endpoints, carriers or disjointness. ONE
chosen subdivision works for EVERY observation into the given metric space. -/
theorem finite_embedded_arc_vertex_subdivision_with_metric_variation
    {X Y : Type*} [PseudoEMetricSpace Y] (γ : ℝ → X)
    (hi : InjOn γ (Icc (0 : ℝ) 1))
    (V : Set X) (hV : V.Finite) (h0 : γ 0 ∈ V) (h1 : γ 1 ∈ V) :
    ∃ E : Finset (ℝ × ℝ),
      (∀ p ∈ E,0 ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ 1 ∧
        γ p.1 ∈ V ∧ γ p.2 ∈ V ∧ Disjoint (γ '' Ioo p.1 p.2) V) ∧
      (⋃ p ∈ E,γ '' Icc p.1 p.2) = γ '' Icc (0 : ℝ) 1 ∧
      (⋃ p ∈ E,γ '' Ioo p.1 p.2) = (γ '' Icc (0 : ℝ) 1) \ V ∧
      (∀ p ∈ E,∀ q ∈ E,p ≠ q → Disjoint (γ '' Ioo p.1 p.2) (γ '' Ioo q.1 q.2)) ∧
      ∀ F : X → Y,(∑ p ∈ E,eVariationOn (F ∘ γ) (Icc p.1 p.2)) =
        eVariationOn (F ∘ γ) (Icc (0 : ℝ) 1) := by
  obtain ⟨E,hE,hclosed,hopen,hdis⟩ :=
    finite_embedded_arc_subdivision_at_vertices γ hi V hV h0 h1
  exact ⟨E,hE,hclosed,hopen,hdis,fun F => embedded_arc_subdivision_metric_variation γ F hi E
    (fun p hp => ⟨(hE p hp).1,(hE p hp).2.1,(hE p hp).2.2.1⟩) hclosed hdis⟩
end MCWDClassification
