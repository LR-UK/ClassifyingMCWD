module
public import MCWDClassification.DiscAutomorphismGroup
public import Mathlib.Topology.CompactOpen

@[expose] public section
open Set Function Topology
open scoped Manifold
noncomputable section
namespace MCWDClassification
open AreaDeficit.Surfaces

def discAutForward (e : DiscAut) : C(unitDisc, unitDisc) := ⟨e.val, e.val.continuous⟩
def discAutInverse (e : DiscAut) : C(unitDisc, unitDisc) := ⟨e.val.symm, e.val.symm.continuous⟩

/-- The forward and inverse continuous maps of a disc automorphism. -/
def discAutMaps (e : DiscAut) : C(unitDisc, unitDisc) × C(unitDisc, unitDisc) :=
  (discAutForward e, discAutInverse e)

/-- Auxiliary topology recording compact-open convergence of both maps.
Agreement with the manuscript's uniform topology is a separate obligation. -/
instance discAutTopology : TopologicalSpace DiscAut :=
  TopologicalSpace.induced discAutMaps inferInstance

theorem discAutMaps_isInducing : IsInducing discAutMaps := ⟨rfl⟩

theorem discAutMaps_isEmbedding : IsEmbedding discAutMaps := by
  refine ⟨discAutMaps_isInducing, ?_⟩
  intro e f h
  apply Subtype.ext
  apply Homeomorph.ext
  intro z
  exact congrArg (fun p : C(unitDisc, unitDisc) × C(unitDisc, unitDisc) => p.1 z) h

instance : T2Space DiscAut := discAutMaps_isEmbedding.t2Space

theorem continuous_discAut_forward :
    Continuous (fun e : DiscAut => discAutForward e) :=
  continuous_fst.comp discAutMaps_isInducing.continuous

theorem continuous_discAut_inverse :
    Continuous (fun e : DiscAut => discAutInverse e) :=
  continuous_snd.comp discAutMaps_isInducing.continuous

instance discAutDomainLocallyCompact : LocallyCompactSpace unitDisc := unitDisc.isOpen.locallyCompactSpace

instance : IsTopologicalGroup DiscAut where
  continuous_mul := by
    apply discAutMaps_isInducing.continuous_iff.mpr
    exact ((continuous_discAut_forward.comp continuous_fst).compCM
      (continuous_discAut_forward.comp continuous_snd)).prodMk
      ((continuous_discAut_inverse.comp continuous_snd).compCM
        (continuous_discAut_inverse.comp continuous_fst))
  continuous_inv := by
    apply discAutMaps_isInducing.continuous_iff.mpr
    exact continuous_discAut_inverse.prodMk continuous_discAut_forward

/-- Point evaluation is continuous in the auxiliary automorphism topology. -/
theorem continuous_discAut_eval (z : unitDisc) :
    Continuous (fun e : DiscAut => e.val z) :=
  (show Continuous (fun f : C(unitDisc, unitDisc) => f z) from continuous_eval_const z).comp continuous_discAut_forward

/-- The deck subgroup is closed, as the intersection of the covering equations. -/
theorem isClosed_discDeckGroup {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ) 1 M] (p : DiscCover M) :
    IsClosed (discDeckGroup p : Set DiscAut) := by
  change IsClosed {e : DiscAut | ∀ z, p.projection (e.val z) = p.projection z}
  simp only [ofPred_forall]
  apply isClosed_iInter
  intro z
  exact isClosed_eq (p.holomorphic.continuous.comp (continuous_discAut_eval z))
    continuous_const

end MCWDClassification


