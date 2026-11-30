module
public import MCWDClassification.OrbitBehaviour

@[expose] public section
open Set
namespace MCWDClassification

/-- The grand orbit inside the initial surface, source lines 948–950:
points whose forward orbits eventually coincide. -/
def HyperbolicSystem.grandOrbit (F : HyperbolicSystem) (z : F.U 0) : Set (F.U 0) :=
  {w | F.EventuallyCoincident z w}

end MCWDClassification
