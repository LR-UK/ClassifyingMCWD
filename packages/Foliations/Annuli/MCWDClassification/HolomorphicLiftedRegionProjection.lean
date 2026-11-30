module
public import MCWDClassification.LiftedOpenRegionProjection
public import BoundedWanderingDomains.Surfaces.PlaneReading

@[expose] public section
open Set Function Topology AreaDeficit.Surfaces
open scoped Manifold
noncomputable section
namespace MCWDClassification
variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
  [IsManifold 𝓘(ℂ) 1 M]

/-- A lifted connected component as an open complex submanifold of the disc. -/
def liftedOpenRegion (p : DiscCover M) (A : TopologicalSpace.Opens M) (a : unitDisc) :
    TopologicalSpace.Opens unitDisc := by
  let : LocallyConnectedSpace unitDisc := ChartedSpace.locallyConnectedSpace ℂ unitDisc
  exact ⟨connectedComponentIn (p.projection ⁻¹' (A : Set M)) a,
    (A.isOpen.preimage p.continuous).connectedComponentIn⟩

/-- The restricted universal projection is holomorphic for the inherited
open-submanifold structures, as well as a surjective local homeomorphism.
This supplies the analytic projection input for band-coordinate descent. -/
theorem exists_holomorphic_lifted_open_region_projection
    (p : DiscCover M) (A : TopologicalSpace.Opens M) (hc : IsConnected (A : Set M))
    (a : unitDisc) (ha : p.projection a ∈ A) :
    ∃ f : C(liftedOpenRegion p A a, A),
      (∀ x, (f x : M) = p.projection x) ∧ IsQuotientMap f ∧
      IsLocalHomeomorph f ∧ MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f := by
  obtain ⟨hV, f0, hf, hquot, hloc⟩ :=
    exists_lifted_open_region_projection p A A.isOpen hc a ha
  let f : C(liftedOpenRegion p A a, A) := f0
  refine ⟨f, hf, hquot, hloc, ?_⟩
  apply mdifferentiable_lift (mdifferentiable_subtype_val A)
    A.isOpen.isOpenEmbedding_subtypeVal.isLocalHomeomorph f.continuous
  have heq : (Subtype.val : A → M) ∘ f =
      p.projection ∘ (Subtype.val : liftedOpenRegion p A a → unitDisc) := funext hf
  rw [heq]
  exact p.holomorphic.comp (mdifferentiable_subtype_val (liftedOpenRegion p A a))

end MCWDClassification
