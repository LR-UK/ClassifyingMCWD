module
public import MCWDClassification.EmbeddedJordanSeparation

@[expose] public section
open Set Function
namespace MCWDClassification

/-- Genus zero, expressed by the classical separating-circle convention for
connected boundaryless orientable surfaces: every embedded circle has
non-preconnected complement. Richards, On the Classification of Noncompact
Surfaces (1963), Section2, p260, states this characterization also for arbitrary
noncompact surfaces. It does not assume a planar/conformal embedding, a
finite-family separation theorem, or any end-boundary conclusion.

The predicate is expressible on general topological spaces; its interpretation
as genus zero is used here only for the paper's Hausdorff second-countable
Riemann surfaces. Comparison with a numerical genus invariant is separate. -/
def SurfaceGenusZero (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ C : Set X, TauCeti.IsJordanCurve C → ¬ IsPreconnected Cᶜ

/-- The separating-circle convention is invariant under homeomorphism. -/
theorem SurfaceGenusZero.of_homeomorph
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space X]
    (hX : SurfaceGenusZero X) (e : X ≃ₜ Y) : SurfaceGenusZero Y := by
  intro C hC hc
  have hJ : TauCeti.IsJordanCurve (e.symm '' C) :=
    hC.image e.symm.continuous.continuousOn e.symm.injective.injOn
  apply hX (e.symm '' C) hJ
  have hm := hc.image e.symm e.symm.continuous.continuousOn
  have heq : e.symm '' Cᶜ = (e.symm '' C)ᶜ := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩ ⟨z, hz, hzy⟩
      exact hy (e.symm.injective hzy ▸ hz)
    · intro hx
      refine ⟨e x, ?_, e.symm_apply_apply x⟩
      intro heC
      exact hx ⟨e x, heC, e.symm_apply_apply x⟩
  exact heq ▸ hm

/-- Open planar embeddings satisfy this genus-zero convention by the
existing Jordan separation theorem. This is only one implication and does
not assume or assert that genus zero supplies a desired embedding. -/
theorem SurfaceGenusZero.of_open_planar_embedding
    {X : Type*} [TopologicalSpace X] (f : X → Schoenflies.Plane)
    (hf : Topology.IsOpenEmbedding f) : SurfaceGenusZero X := by
  intro C hC hc
  obtain ⟨A, B, hA, hB, ⟨a, ha⟩, ⟨b, hb⟩, hd, hu⟩ :=
    jordan_separation_of_open_planar_embedding f hf hC
  have hcover : Cᶜ ⊆ A ∪ B := hu.symm ▸ Subset.rfl
  obtain ⟨x, _, hxA, hxB⟩ := hc A B hA hB hcover
    ⟨a, hu ▸ Or.inl ha, ha⟩ ⟨b, hu ▸ Or.inr hb, hb⟩
  exact disjoint_left.mp hd hxA hxB

end MCWDClassification

