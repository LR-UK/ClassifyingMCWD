module
public import Mathlib
public import DefinitionSections.Section06

@[expose] public section
noncomputable section
open Set Function Filter Metric Topology TopologicalSpace
open scoped Manifold ContDiff ENNReal BigOperators OnePoint unitInterval

/-! Statement data for External. Source: source/MCWD.pdf. -/

section
namespace MCWDClassification
open Set Function Filter

open scoped Topology BigOperators

def localMultiplicity (f : ℂ → ℂ) (z : ℂ) : ℕ∞ :=
  analyticOrderAt (fun w => f w - f z) z
end MCWDClassification
end

section
namespace MCWDClassification
open Set Function Filter

open scoped Topology BigOperators

def ramificationMultiplicity (f : ℂ → ℂ) (z : ℂ) : ℕ∞ :=
  analyticOrderAt (deriv f) z
end MCWDClassification
end

section
namespace MCWDClassification
open Set Function Filter

open scoped Topology BigOperators

def totalRamification (f : ℂ → ℂ) (U : Set ℂ) : ℕ∞ :=
  ⨆ s : Finset U, ∑ z ∈ s, ramificationMultiplicity f z
end MCWDClassification
end

section
namespace MCWDClassification
open Set Function Filter

open scoped BigOperators Topology

def fibreMultiplicity (f : ℂ → ℂ) (U : Set ℂ) (y : ℂ) : ℕ∞ :=
  ⨆ s : Finset ↥(U ∩ f ⁻¹' {y}), ∑ z ∈ s, localMultiplicity f z
end MCWDClassification
end

section
namespace DifferentialGeometry.Homology
open CategoryTheory CategoryTheory.Limits AlgebraicTopology

open scoped ContinuousMap

universe u
variable (k : Type u) [Field k]
def finiteHomologyType (X : TopCat.{u}) : Prop :=
  (∀ n : ℕ, FiniteDimensional k
    (((singularHomologyFunctor (ModuleCat.{u} k) n).obj (ModuleCat.of k k)).obj X)) ∧
    ∃ N : ℕ, ∀ n : ℕ, N < n →
      IsZero (((singularHomologyFunctor (ModuleCat.{u} k) n).obj (ModuleCat.of k k)).obj X)
end DifferentialGeometry.Homology
end

section
namespace DifferentialGeometry.Homology
open CategoryTheory CategoryTheory.Limits AlgebraicTopology

open scoped ContinuousMap

universe u
variable (k : Type u) [Field k]
def eulerChar (X : TopCat.{u}) : ℤ :=
  GradedObject.eulerChar (ComplexShape.down ℕ)
    (fun n ↦ ((singularHomologyFunctor (ModuleCat.{u} k) n).obj (ModuleCat.of k k)).obj X)
end DifferentialGeometry.Homology
end
