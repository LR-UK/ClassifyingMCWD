module
public import MCWDClassification.PreferredLiftData
public import MCWDClassification.DeckHomIterates
public import MCWDClassification.DiscSystemHyperbolicity

@[expose] public section
open Set Function
open scoped Manifold ContDiff
noncomputable section
namespace MCWDClassification
open AreaDeficit.Surfaces
namespace PreferredDiscLift
variable {F : HyperbolicSystem} {z : F.U 0}

/-- The preferred lift as an actual hyperbolic non-autonomous system.
Disc hyperbolicity is proved, and holomorphic/nonconstant maps come from L. -/
def toSystem (L : PreferredDiscLift F z) : HyperbolicSystem where
  U := fun _ => unitDisc
  topology := fun _ => inferInstance
  charts := fun _ => inferInstance
  analytic := fun _ => inferInstance
  hausdorff := fun _ => inferInstance
  secondCountable := fun _ => inferInstance
  connected := fun _ => by
    let : SimplyConnectedSpace unitDisc := unitDisc_simplyConnected
    infer_instance
  hyperbolic := fun _ => unitDisc_isHyperbolic
  map := L.map
  holomorphic := L.holomorphic
  nonconstant := L.nonconstant

/-- The orbit of zero in the lifted system is stationary. -/
theorem toSystem_orbit_zero (L : PreferredDiscLift F z) (n : ℕ) :
    L.toSystem.orbit discZero n = discZero := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change L.map n (L.toSystem.orbit discZero n) = discZero
    rw [ih, L.map_zero]

/-- The system iterate agrees with the lifted disc iterate used in Section 4. -/
theorem toSystem_iterate (L : PreferredDiscLift F z) (k n : ℕ) :
    L.toSystem.iterate k n = liftedDiscIterate L.map k n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change L.map (k + n) ∘ L.toSystem.iterate k n =
      L.map (k + n) ∘ liftedDiscIterate L.map k n
    rw [ih]
    rfl

end PreferredDiscLift
end MCWDClassification
