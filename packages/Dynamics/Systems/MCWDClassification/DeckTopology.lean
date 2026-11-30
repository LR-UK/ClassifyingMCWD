module
public import MCWDClassification.DiscAutomorphismTopology
public import MCWDClassification.DiscRotations

@[expose] public section
open Set Function Topology
open scoped Manifold
noncomputable section
namespace MCWDClassification
open AreaDeficit.Surfaces

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
  [IsManifold 𝓘(ℂ) 1 M]

/-- Evaluation identifies a deck transformation uniquely. -/
theorem discDeckGroup_eval_injective (p : DiscCover M) (a : unitDisc) :
    Injective (fun e : discDeckGroup p => e.val.val a) := by
  let : SimplyConnectedSpace unitDisc := unitDisc_simplyConnected
  intro e f h
  have he : p.projection ∘ e.val.val = p.projection := funext e.property
  have hf : p.projection ∘ f.val.val = p.projection := funext f.property
  have hfun := p.covering.eq_of_comp_eq e.val.val.continuous
    f.val.val.continuous (he.trans hf.symm) a h
  apply Subtype.ext
  apply Subtype.ext
  apply Homeomorph.ext
  intro z
  exact congrFun hfun z

/-- The deck group is discrete in the auxiliary automorphism topology,
because continuous evaluation embeds it into a discrete covering fibre. -/
theorem discDeckGroup_discrete (p : DiscCover M) : DiscreteTopology (discDeckGroup p) := by
  let a : unitDisc := discZero
  let F : Set unitDisc := p.projection ⁻¹' {p.projection a}
  let : DiscreteTopology F := (p.covering (p.projection a)).1
  let ev : discDeckGroup p → F := fun e => ⟨e.val.val a, e.property a⟩
  have hc : Continuous ev :=
    ((continuous_discAut_eval a).comp continuous_subtype_val).subtype_mk _
  apply DiscreteTopology.of_continuous_injective hc
  let : SimplyConnectedSpace unitDisc := unitDisc_simplyConnected
  intro e f h
  exact discDeckGroup_eval_injective p a (congrArg Subtype.val h)

/-- The deck group as a closed subgroup of the auxiliary topological group. -/
def discDeckClosedSubgroup [T2Space M] (p : DiscCover M) : ClosedSubgroup DiscAut where
  toSubgroup := discDeckGroup p
  isClosed' := isClosed_discDeckGroup p

end MCWDClassification

