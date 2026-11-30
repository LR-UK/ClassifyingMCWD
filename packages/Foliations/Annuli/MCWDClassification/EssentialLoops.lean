module
public import Mathlib.Topology.Homotopy.Path

@[expose] public section
open Set
namespace MCWDClassification

/-- A subset is homotopically nontrivial in its ambient space if it contains
a based loop that is not homotopic, with its base point fixed, to the constant
loop. This is the ambient nontriviality required of the annuli in Theorem 1.9. -/
def ContainsEssentialLoop {M : Type*} [TopologicalSpace M] (S : Set M) : Prop :=
  ∃ x ∈ S, ∃ γ : Path x x, range γ ⊆ S ∧ ¬ γ.Homotopic (Path.refl x)


end MCWDClassification
