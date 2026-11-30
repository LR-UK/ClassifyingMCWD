module
public import Mathlib
public import DefinitionSections.Section03

@[expose] public section
noncomputable section
open Set Function Filter Metric Topology TopologicalSpace
open scoped Manifold ContDiff ENNReal BigOperators OnePoint unitInterval
universe u v w

/-! Statement data for Section06. Source: source/MCWD.pdf. -/

section
namespace MCWDClassification.HyperbolicSystem
open Filter

open scoped Topology

def Bimodal (F : HyperbolicSystem) : Prop :=
  (∃ z w : F.U 0, Tendsto (fun n => F.orbitDistance n z w) atTop (𝓝 0) ∧
    (∀ n, 0 < F.orbitDistance n z w)) ∧
  (∃ z w : F.U 0, ∃ c : ℝ, 0 < c ∧
    Tendsto (fun n => F.orbitDistance n z w) atTop (𝓝 c) ∧
      ∀ n, c < F.orbitDistance n z w) ∧
  (∀ z w : F.U 0, ¬ ∃ c : ℝ, 0 < c ∧
    ∀ᶠ n in atTop, F.orbitDistance n z w = c)

end MCWDClassification.HyperbolicSystem
end

section
namespace MCWDClassification.HyperbolicSystem
open Filter

open scoped Topology

def Trimodal (F : HyperbolicSystem) : Prop :=
  (∃ z w : F.U 0, Tendsto (fun n => F.orbitDistance n z w) atTop (𝓝 0) ∧
    (∀ n, 0 < F.orbitDistance n z w)) ∧
  (∃ z w : F.U 0, ∃ c : ℝ, 0 < c ∧
    Tendsto (fun n => F.orbitDistance n z w) atTop (𝓝 c) ∧
      ∀ n, c < F.orbitDistance n z w) ∧
  (∃ z w : F.U 0, ∃ c : ℝ, 0 < c ∧
    ∀ᶠ n in atTop, F.orbitDistance n z w = c)

end MCWDClassification.HyperbolicSystem
end

section
namespace MCWDClassification
open Set Function

open scoped OnePoint

def sphereComplement (U : Set ℂ) : Set (OnePoint ℂ) :=
  (((↑) : ℂ → OnePoint ℂ) '' U)ᶜ
end MCWDClassification
end

section
namespace MCWDClassification
open Set Function

open scoped OnePoint

def sphereConnectivity (U : Set ℂ) : ℕ∞ :=
  ENat.card (ConnectedComponents (sphereComplement U))
end MCWDClassification
end
