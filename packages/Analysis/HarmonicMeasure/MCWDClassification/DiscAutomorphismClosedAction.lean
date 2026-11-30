module
public import MCWDClassification.DiscAutomorphismBoundary
public import Mathlib.Topology.DenseEmbedding

@[expose] public section
open Set Function Metric
noncomputable section
namespace MCWDClassification
open AreaDeficit.Surfaces

def discIntoClosedDisc (z : unitDisc) : ClosedDisc :=
  ⟨z, ball_subset_closedBall z.property⟩

theorem denseRange_discIntoClosedDisc : DenseRange discIntoClosedDisc := by
  have h : closedBall (0 : ℂ) 1 ⊆ closure (ball (0 : ℂ) 1) := by
    rw [closure_ball (0 : ℂ) (one_ne_zero : (1 : ℝ) ≠ 0)]
  apply (denseRange_inclusion_iff (show (unitDisc : Set ℂ) ⊆ closedBall (0 : ℂ) 1 from
    ball_subset_closedBall)).mpr
  simpa [unitDisc] using h

/-- The rational boundary extension as a continuous self-map of the closed disc. -/
def discAutClosedSelfMap (e : DiscAut) : C(ClosedDisc, ClosedDisc) :=
  ⟨fun z => ⟨discAutClosedMap e z,
      mem_closedBall_zero_iff.mpr (discAutClosedMap_norm_le_one e z)⟩,
    (discAutClosedMap e).continuous.subtype_mk _⟩

theorem discAutClosedSelfMap_agrees (e : DiscAut) (z : unitDisc) :
    discAutClosedSelfMap e (discIntoClosedDisc z) = discIntoClosedDisc (e.val z) :=
  Subtype.ext (discAutClosedMap_agrees e z)

theorem discAutClosedSelfMap_one (z : ClosedDisc) : discAutClosedSelfMap 1 z = z := by
  have heq : (discAutClosedSelfMap 1 : ClosedDisc → ClosedDisc) = id := by
    apply denseRange_discIntoClosedDisc.equalizer (discAutClosedSelfMap 1).continuous continuous_id
    funext u
    exact discAutClosedSelfMap_agrees 1 u
  exact congrFun heq z

theorem discAutClosedSelfMap_mul (e f : DiscAut) (z : ClosedDisc) :
    discAutClosedSelfMap (e * f) z = discAutClosedSelfMap e (discAutClosedSelfMap f z) := by
  have heq : (discAutClosedSelfMap (e * f) : ClosedDisc → ClosedDisc) =
      discAutClosedSelfMap e ∘ discAutClosedSelfMap f := by
    apply denseRange_discIntoClosedDisc.equalizer (discAutClosedSelfMap (e * f)).continuous
      ((discAutClosedSelfMap e).continuous.comp (discAutClosedSelfMap f).continuous)
    funext u
    simp only [Function.comp_apply, discAutClosedSelfMap_agrees]
    rfl
  exact congrFun heq z

/-- Extension gives a homeomorphism, with inverse the extension of the inverse. -/
def discAutClosedHomeomorph (e : DiscAut) : ClosedDisc ≃ₜ ClosedDisc where
  toFun := discAutClosedSelfMap e
  invFun := discAutClosedSelfMap e⁻¹
  left_inv z := by rw [← discAutClosedSelfMap_mul, inv_mul_cancel, discAutClosedSelfMap_one]
  right_inv z := by rw [← discAutClosedSelfMap_mul, mul_inv_cancel, discAutClosedSelfMap_one]
  continuous_toFun := (discAutClosedSelfMap e).continuous
  continuous_invFun := (discAutClosedSelfMap e⁻¹).continuous

/-- The boundary extension respects the automorphism group law. -/
def discAutClosedHomeomorphHom : DiscAut →* (ClosedDisc ≃ₜ ClosedDisc) where
  toFun := discAutClosedHomeomorph
  map_one' := by
    apply Homeomorph.ext
    intro z
    exact discAutClosedSelfMap_one z
  map_mul' e f := by
    apply Homeomorph.ext
    intro z
    exact discAutClosedSelfMap_mul e f z

end MCWDClassification
