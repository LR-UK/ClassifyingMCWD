module
public import MCWDClassification.ProperHolomorphicBoundaryPreimages
public import MCWDClassification.External.FunctionTheory.LocallyFiniteSeparation

@[expose] public section
open Set Function Topology
noncomputable section
namespace MCWDClassification

/-- Each connected member of a finite disjoint closed family is an entire
connected component of its union. This reuses the existing locally finite
closed-family separation lemma. -/
theorem connectedComponentIn_finite_disjoint_closed_family
    {X : Type*} [TopologicalSpace X] (s : Finset (Set X))
    (hclosed : ∀ A ∈ s, IsClosed A) (hconn : ∀ A ∈ s, IsPreconnected A)
    (hdis : ∀ A ∈ s, ∀ B ∈ s, A ≠ B → Disjoint A B)
    {A : Set X} (hAs : A ∈ s) {x : X} (hx : x ∈ A) :
    connectedComponentIn (⋃ B ∈ s, B) x = A := by
  classical
  let J := ↥(s : Set (Set X))
  let := Fintype.ofFinite J
  have hxS : x ∈ ⋃ B ∈ s, B := mem_iUnion₂.mpr ⟨A, hAs, hx⟩
  have hcover : connectedComponentIn (⋃ B ∈ s, B) x ⊆ ⋃ B : J, B.val := by
    intro y hy
    obtain ⟨B, hBs, hyB⟩ := mem_iUnion₂.mp (connectedComponentIn_subset _ _ hy)
    exact mem_iUnion.mpr ⟨⟨B, hBs⟩, hyB⟩
  have hp := FunctionTheory.preconnected_subset_member_of_locallyFinite_disjoint_closed
    (fun B : J => B.val) (fun B => hclosed B B.property) (locallyFinite_of_finite _)
    (fun B C hne => hdis B B.property C C.property (fun he => hne (Subtype.ext he)))
    isPreconnected_connectedComponentIn hcover (mem_connectedComponentIn hxS)
    (i := (⟨A, hAs⟩ : J)) hx
  apply Subset.antisymm hp
  exact (hconn A hAs).subset_connectedComponentIn hx
    (fun y hy => mem_iUnion₂.mpr ⟨A, hAs, hy⟩)

/-- The curves obtained by pulling back a finite regular Jordan boundary
family are the actual connected components of that full plane preimage,
not merely an arbitrary finite cover by Jordan subsets. -/
theorem finite_jordan_component_preimage_of_proper_open_holomorphic
    {f : ℂ → ℂ} (U V : TopologicalSpace.Opens ℂ) (hm : MapsTo f U V)
    (hf : DifferentiableOn ℂ f U) (hp : IsProperMap (hm.restrict f U V))
    (ho : IsOpenMap (hm.restrict f U V)) (s : Finset (Set ℂ))
    (hC : ∀ C ∈ s, TauCeti.IsJordanCurve C) (hCV : ∀ C ∈ s, C ⊆ V)
    (hdis : ∀ C ∈ s, ∀ D ∈ s, C ≠ D → Disjoint C D)
    (hreg : ∀ z ∈ U, f z ∈ ⋃ C ∈ s, C → deriv f z ≠ 0) :
    ∃ t : Finset (Set ℂ), (U : Set ℂ) ∩ f ⁻¹' (⋃ C ∈ s, C) = ⋃ A ∈ t, A ∧
      (∀ A ∈ t, TauCeti.IsJordanCurve A) ∧
      (∀ A ∈ t, ∀ B ∈ t, A ≠ B → Disjoint A B) ∧
      (∀ A ∈ t, A ⊆ U) ∧
      ∀ A ∈ t, ∀ a ∈ A,
        connectedComponentIn ((U : Set ℂ) ∩ f ⁻¹' (⋃ C ∈ s, C)) a = A := by
  obtain ⟨t, hP, hJ, hD, hU⟩ :=
    finite_jordan_boundary_preimage_of_proper_open_holomorphic U V hm hf hp ho
      s hC hCV hdis hreg
  refine ⟨t, hP, hJ, hD, hU, ?_⟩
  intro A hAt a ha
  rw [hP]
  exact connectedComponentIn_finite_disjoint_closed_family t
    (fun B hBt => (hJ B hBt).isClosed) (fun B hBt => (hJ B hBt).isConnected.isPreconnected)
    hD hAt ha

end MCWDClassification
