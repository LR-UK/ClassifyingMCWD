module
public import MCWDClassification.DeckTopology
public import Mathlib.Topology.Homotopy.Lifting

@[expose] public section
noncomputable section
open Set Function AreaDeficit.Surfaces
open scoped Manifold
namespace MCWDClassification

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
  [IsManifold 𝓘(ℂ) 1 M]

/-- The actual deck transformations act by their underlying disc homeomorphisms. -/
@[instance_reducible]
def discDeckMulAction (p : DiscCover M) : MulAction (discDeckGroup p) unitDisc where
  smul g z := g.val.val z
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

/-- The actual holomorphic disc covering is the quotient by its actual deck group. -/
theorem discCover_isQuotientCoveringMap (p : DiscCover M) :
    letI := discDeckMulAction p
    IsQuotientCoveringMap p.projection (discDeckGroup p) := by
  let := discDeckMulAction p
  rw [isQuotientCoveringMap_iff_isCoveringMap_and]
  refine ⟨p.covering, p.surjective, ?_, ?_, ?_⟩
  · exact ⟨fun g => g.val.val.continuous⟩
  · exact {
      left_cancel' := fun g _ _ h => g.val.val.injective h
      right_cancel' := fun _ _ z h => discDeckGroup_eval_injective p z h }
  · intro a b
    rw [MulAction.mem_orbit_iff]
    constructor
    · intro h
      exact exists_discDeckGroup_element p b a h.symm
    · rintro ⟨g, hg⟩
      change g.val.val b = a at hg
      rw [← hg]
      exact g.property b

/-- The fundamental group of the base is the opposite of the actual
 holomorphic deck group, by the existing universal-cover monodromy theorem. -/
def discCoverFundamentalGroupEquiv (p : DiscCover M) (a : unitDisc) :
    FundamentalGroup M (p.projection a) ≃* (discDeckGroup p)ᵐᵒᵖ := by
  letI := discDeckMulAction p
  letI : SimplyConnectedSpace unitDisc := unitDisc_simplyConnected
  exact (discCover_isQuotientCoveringMap p).fundamentalGroupEquiv ⟨a, rfl⟩

end MCWDClassification
