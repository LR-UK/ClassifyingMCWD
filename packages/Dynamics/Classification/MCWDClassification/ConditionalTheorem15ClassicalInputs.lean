module
public import MCWDClassification.ConditionalTheorem15FiniteConnectivity
public import MCWDClassification.Prop52FuchsianCyclicCentralizer

@[expose] public section
noncomputable section
open Set Function Filter AreaDeficit.Surfaces
namespace MCWDClassification

/-- The fundamental-group part of classical doubly-connected uniformisation:
the disc deck group over a plane domain of connectivity two is cyclic.
The theorem annularPlaneDeckCyclicity_proved establishes this property
using doubly-connected uniformisation. -/
def AnnularPlaneDeckCyclicity : Prop :=
  ∀ (V : TopologicalSpace.Opens ℂ), sphereConnectivity (V : Set ℂ) = 2 →
    ∀ p : DiscCover V, IsCyclic (discDeckGroup p)

end MCWDClassification

