module
public import Mathlib
public import DefinitionSections.Section03
public import DefinitionSections.Foliations

@[expose] public section
noncomputable section
open Set Function Filter Metric Topology TopologicalSpace
open scoped Manifold ContDiff ENNReal BigOperators OnePoint unitInterval
universe u v w

/-! Statement data for Section04. Source: source/MCWD.pdf. -/

section
namespace MCWDClassification
open Set Function

def levelComponent {X Y : Type*} [TopologicalSpace X] (u : X → Y) (x : X) : Set X :=
  connectedComponentIn {y | u y = u x} x
end MCWDClassification
end





section
namespace MCWDClassification.HyperbolicSystem
open Set Function Filter

open scoped Topology Manifold BigOperators

def shift (F : HyperbolicSystem) (k : ℕ) : HyperbolicSystem where
  U := fun n => F.U (k + n)
  topology := fun n => F.topology (k + n)
  charts := fun n => F.charts (k + n)
  analytic := fun n => F.analytic (k + n)
  hausdorff := fun n => F.hausdorff (k + n)
  secondCountable := fun n => F.secondCountable (k + n)
  connected := fun n => F.connected (k + n)
  hyperbolic := fun n => F.hyperbolic (k + n)
  map := fun n => F.map (k + n)
  holomorphic := fun n => F.holomorphic (k + n)
  nonconstant := fun n => F.nonconstant (k + n)
end MCWDClassification.HyperbolicSystem
end

section
namespace MCWDClassification
open Set

def HyperbolicSystem.grandOrbit (F : HyperbolicSystem) (z : F.U 0) : Set (F.U 0) :=
  {w | F.EventuallyCoincident z w}
end MCWDClassification
end

section
namespace MCWDClassification.HyperbolicSystem
open Set Function Filter AreaDeficit.Surfaces

open scoped Topology

def orbitDistanceLimit (F : HyperbolicSystem) (x a : F.U 0) : ℝ :=
  ⨅ n : ℕ, F.orbitDistance n x a
end MCWDClassification.HyperbolicSystem
end


/- Conformal models and modulus are shared with Section01. -/

/- Harmonicity used already in the annuli statement of Section 4. -/

section
namespace RiemannDynamics
open Metric InnerProductSpace Topology Filter TopologicalSpace

open scoped Manifold ContDiff
variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
def MHarmonicAt (u : M → ℝ) (x : M) : Prop :=
  HarmonicAt (u ∘ (chartAt ℂ x).symm) (chartAt ℂ x x)
end RiemannDynamics
end

section
namespace RiemannDynamics
open Metric InnerProductSpace Topology Filter TopologicalSpace

open scoped Manifold ContDiff
variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
def MHarmonicOn (u : M → ℝ) (s : Set M) : Prop := ∀ x ∈ s, MHarmonicAt u x
end RiemannDynamics
end
