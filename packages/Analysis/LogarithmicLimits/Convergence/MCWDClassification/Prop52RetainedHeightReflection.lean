module
public import MCWDClassification.ThinSystemRegularNeighborhoods
public import MCWDClassification.ConnectedLeafLevelRelations

@[expose] public section
open Set Function Filter Metric AreaDeficit.Surfaces
open scoped Topology Manifold
noncomputable section
namespace MCWDClassification.PreferredDiscLift.AnnularCoordinateData
variable {F : HyperbolicSystem} {z : F.U 0} {P : PreferredDiscLift F z}
    {G : ℕ → unitDisc → unitDisc} {H : ClosedSubgroup DiscAut}
    {c : C(unitDisc, ℂ)}

/-- Reverse the two ends of a retained strip while retaining the actual
system, preferred lifts, deck groups and orbit maps. This is the coordinate
change needed to match an arbitrary chosen normalized harmonic family. -/
def reflectedHeightCoordinate (c : C(unitDisc, ℂ)) (h : ℝ) : C(unitDisc, ℂ) :=
  ⟨fun a => -c a+(h : ℂ)*Complex.I,c.continuous.neg.add continuous_const⟩

/-- The retained strip admits the same data with its two height ends
interchanged. No new conjugacy or foliation existence result is assumed. -/
def reflectHeightData (A : AnnularCoordinateData P G H c)
    (h : ℝ) (hd : A.domain = translationStrip h) :
    AnnularCoordinateData P G H (reflectedHeightCoordinate c h) := by
  let R : ℂ → ℂ := fun w => -w+(h : ℂ)*Complex.I
  have hR : Continuous R := continuous_neg.add continuous_const
  have hRR (w : ℂ) : R (R w) = w := by dsimp only [R]; ring
  have hRm : MapsTo R A.domain A.domain := by
    intro w hw
    rw [hd] at hw ⊢
    change 0 < (R w).im ∧ (R w).im < h
    change 0 < w.im ∧ w.im < h at hw
    have him : (R w).im = h-w.im := by dsimp only [R]; simp; ring
    rw [him]
    constructor <;> linarith [hw.1,hw.2]
  exact {
    holomorphic := A.holomorphic
    limit_identity := A.limit_identity
    domain := A.domain
    domain_model := A.domain_model
    forward := fun a => R (A.forward a)
    inverse := fun w => A.inverse (R w)
    forward_continuous := hR.continuousOn.comp A.forward_continuous (fun _ _ => mem_univ _)
    inverse_continuous := A.inverse_continuous.comp hR.continuousOn hRm
    forward_maps := hRm.comp A.forward_maps
    inverse_maps := A.inverse_maps.comp hRm
    left_inverse := by
      intro a ha
      rw [hRR]
      exact A.left_inverse a ha
    right_inverse := by
      intro w hw
      rw [A.right_inverse _ (hRm hw),hRR]
    coordinate_eq := by
      intro a
      change R (A.forward a) = -c a+(h : ℂ)*Complex.I
      rw [A.coordinate_eq]
    translations := by
      intro γ hγ
      obtain ⟨t,ht⟩ := A.translations γ hγ
      refine ⟨-t,?_⟩
      intro a
      rw [ht a]
      dsimp only [R]
      push_cast
      ring
    hom := A.hom
    equivariant := A.equivariant
    cutoff := A.cutoff
    deck := A.deck
    deck_nonidentity := A.deck_nonidentity
    deck_limit := A.deck_limit }

/-- The reflected retained coordinate is holomorphic whenever the original
one is; its imaginary part is exactly the reflected SAME harmonic height. -/
theorem reflectedHeightCoordinate_holomorphic_and_height
    (hc : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) c) (h : ℝ) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (reflectedHeightCoordinate c h) ∧
      ∀ a, (reflectedHeightCoordinate c h a).im = h-(c a).im := by
  constructor
  · exact hc.neg.add mdifferentiable_const
  · intro a
    change (-c a+(h : ℂ)*Complex.I).im = h-(c a).im
    simp
    ring
end MCWDClassification.PreferredDiscLift.AnnularCoordinateData
