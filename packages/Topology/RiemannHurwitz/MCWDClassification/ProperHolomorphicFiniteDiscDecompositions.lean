module
public import MCWDClassification.ProperHolomorphicDiscDecomposition

@[expose] public section
open Set Function Filter Metric
open scoped Topology
noncomputable section
namespace MCWDClassification

/-- Simultaneous small-disc decompositions about any finite target set.
The target closed discs are disjoint and lie in a prescribed open region;
each full source preimage has the actual disc/interior/frontier description
proved locally. The centres need not be regular values. -/
theorem proper_holomorphic_finite_disc_decompositions
    {f : ℂ → ℂ} (U V : TopologicalSpace.Opens ℂ) (hm : MapsTo f U V)
    (hf : DifferentiableOn ℂ f U) (hp : IsProperMap (hm.restrict f U V))
    (ho : IsOpenMap (hm.restrict f U V)) (Ω : Set ℂ) (hΩ : IsOpen Ω)
    (hΩV : Ω ⊆ V) (s : Finset ℂ) (hsΩ : (s : Set ℂ) ⊆ Ω) :
    ∃ r : ↥(s : Set ℂ) → ℝ, (∀ y : ↥(s : Set ℂ), 0 < r y) ∧
      (∀ y : ↥(s : Set ℂ), closedBall (y : ℂ) (r y) ⊆ Ω) ∧
      Pairwise (fun (y w : ↥(s : Set ℂ)) => Disjoint (closedBall (y : ℂ) (r y))
        (closedBall (w : ℂ) (r w))) ∧
      ∀ y : ↥(s : Set ℂ),
        ∃ O : ↥((U : Set ℂ) ∩ f ⁻¹' {(y : ℂ)}) → Set ℂ,
          (∀ a, IsOpen (O a) ∧ IsConnected (O a) ∧ (a : ℂ) ∈ O a ∧
            closure (O a) ⊆ U ∧ IsClosedTopologicalDisc (closure (O a)) ∧
            interior (closure (O a)) = O a ∧ TauCeti.IsJordanCurve (frontier (O a))) ∧
          Pairwise (fun a b => Disjoint (closure (O a)) (closure (O b))) ∧
          (U : Set ℂ) ∩ f ⁻¹' closedBall (y : ℂ) (r y) = ⋃ a, closure (O a) ∧
          (U : Set ℂ) ∩ f ⁻¹' ball (y : ℂ) (r y) = ⋃ a, O a ∧
          (U : Set ℂ) ∩ f ⁻¹' sphere (y : ℂ) (r y) = ⋃ a, frontier (O a) := by
  classical
  let I := ↥(s : Set ℂ)
  have hdec (y : I) := proper_holomorphic_small_disc_decomposition U V hm hf hp ho
    (⟨y, hΩV (hsΩ y.property)⟩ : V)
  choose δ hδ hmodel using hdec
  obtain ⟨W, hW, hsep⟩ := s.finite_toSet.t2_separation
  have hrad (y : I) : ∃ t : ℝ, 0 < t ∧ closedBall (y : ℂ) t ⊆ Ω ∩ W y :=
    nhds_basis_closedBall.mem_iff.mp ((hΩ.inter (hW y).2).mem_nhds
      ⟨hsΩ y.property, (hW y).1⟩)
  choose t ht htW using hrad
  let r : I → ℝ := fun y => min (t y) (δ y)
  have hr (y : I) : 0 < r y := lt_min (ht y) (hδ y)
  have hrt (y : I) : r y ≤ t y := min_le_left _ _
  have hrδ (y : I) : r y ≤ δ y := min_le_right _ _
  refine ⟨r, hr, fun y => ((closedBall_subset_closedBall (hrt y)).trans (htW y)).trans
    inter_subset_left, ?_, ?_⟩
  · intro y w hyw
    exact (hsep y.property w.property (Subtype.coe_injective.ne hyw)).mono
      (((closedBall_subset_closedBall (hrt y)).trans (htW y)).trans inter_subset_right)
      (((closedBall_subset_closedBall (hrt w)).trans (htW w)).trans inter_subset_right)
  · intro y
    exact (hmodel y (r y) (hr y) (hrδ y)).2

end MCWDClassification