module
public import Mathlib

@[expose] public section
noncomputable section
open Set Function Filter Metric Topology TopologicalSpace
open scoped Manifold ContDiff ENNReal BigOperators OnePoint unitInterval
universe u v w

/-! Statement data for Section07. Source: source/MCWD.pdf. -/

section
namespace FunctionTheory
open Set Metric Filter

open scoped Topology ComplexConjugate BigOperators

structure FiniteBlaschkeProduct where
  degreePred : ℕ
  zero : Fin (degreePred + 1) → ℂ
  zero_lt_one : ∀ i, ‖zero i‖ < 1
  phase : ℂ
  norm_phase : ‖phase‖ = 1
end FunctionTheory
end

section
namespace FunctionTheory
open Set Metric Filter

open scoped Topology ComplexConjugate BigOperators

noncomputable def blaschkeFactor (a z : ℂ) : ℂ :=
  (z - a) / (1 - conj a * z)
end FunctionTheory
end

section
namespace FunctionTheory.FiniteBlaschkeProduct
open Set Metric Filter

open scoped Topology ComplexConjugate BigOperators

noncomputable def eval (B : FiniteBlaschkeProduct) (z : ℂ) : ℂ :=
  B.phase * ∏ i, blaschkeFactor (B.zero i) z
end FunctionTheory.FiniteBlaschkeProduct
end
