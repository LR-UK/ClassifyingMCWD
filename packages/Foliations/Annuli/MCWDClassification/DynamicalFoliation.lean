module
public import MCWDClassification.FoliationDynamicsPredicates

@[expose] public section
open Set Function
namespace MCWDClassification.HyperbolicSystem

/-- Analytic construction data for the dynamical property in source/MCWD.pdf:
a compatible sequence of analytic singular foliations. The public predicate
uses topological singular foliations. Leaf images are contained in target
leaves; different source leaves may merge. -/
def IsDynamicalFoliation (F : HyperbolicSystem)
    (C : SingularAnalyticFoliation (F.U 0)) : Prop :=
  ∃ D : ∀ n, SingularAnalyticFoliation (F.U n),
    (∀ a, (D 0).leaf a = C.leaf a) ∧
    ∀ n a, MapsTo (F.map n) ((D n).leaf a) ((D (n + 1)).leaf (F.map n a))

/-- A compatible sequence of analytic singular foliations is dynamical.
The given sequence itself witnesses the dynamical property. -/
theorem isDynamicalFoliation_of_sequence
    (F : HyperbolicSystem) (D : ∀ n, SingularAnalyticFoliation (F.U n))
    (hstep : ∀ n a, MapsTo (F.map n) ((D n).leaf a)
      ((D (n + 1)).leaf (F.map n a))) : F.IsDynamicalFoliation (D 0) :=
  ⟨D, fun _ => rfl, hstep⟩

end MCWDClassification.HyperbolicSystem
