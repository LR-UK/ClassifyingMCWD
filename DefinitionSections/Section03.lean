module
public import Mathlib
public import DefinitionSections.Section02

@[expose] public section
noncomputable section
open Set Function Filter Metric Topology TopologicalSpace
open scoped Manifold ContDiff ENNReal BigOperators OnePoint unitInterval
universe u v w

/-! Statement data for Section03. Source: source/MCWD.pdf. -/

section
namespace MCWDClassification.HyperbolicSystem
open Set Filter

open scoped Topology BigOperators

def InfinitesimallyContracting (F : HyperbolicSystem) : Prop :=
  ∀ z : F.U 0, Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, (1 - F.distortion n z))
    atTop atTop
end MCWDClassification.HyperbolicSystem
end

section
namespace MCWDClassification.HyperbolicSystem
open Set Filter

open scoped Topology BigOperators

def InfinitesimallySemiContracting (F : HyperbolicSystem) : Prop :=
  ∀ z : F.U 0, Summable (fun n => 1 - F.distortion n z) ∧
    Set.Infinite {n | F.distortion n z < 1}
end MCWDClassification.HyperbolicSystem
end

section
namespace MCWDClassification.HyperbolicSystem
open Set Filter

open scoped Topology BigOperators

def InfinitesimallyEventuallyIsometric (F : HyperbolicSystem) : Prop :=
  ∃ N : ℕ, ∀ n ≥ N, ∀ z : F.U 0, F.distortion n z = 1
end MCWDClassification.HyperbolicSystem
end

section
namespace MCWDClassification.HyperbolicSystem
open Set Filter

open scoped Topology ENNReal

def EventuallyCoincident (F : HyperbolicSystem) (z w : F.U 0) : Prop :=
  ∃ n : ℕ, F.orbit z n = F.orbit w n
end MCWDClassification.HyperbolicSystem
end

section
namespace MCWDClassification.HyperbolicSystem
open Set Filter

open scoped Topology ENNReal

def GloballyContracting (F : HyperbolicSystem) : Prop :=
  ∀ z w : F.U 0, Tendsto (fun n => F.orbitDistance n z w) atTop (𝓝 0)
end MCWDClassification.HyperbolicSystem
end

section
namespace MCWDClassification.HyperbolicSystem
open Set Filter

open scoped Topology ENNReal

def GloballySemiContracting (F : HyperbolicSystem) : Prop :=
  ∀ z w : F.U 0, ¬ F.EventuallyCoincident z w →
    ∃ c : ℝ, 0 < c ∧ Tendsto (fun n => F.orbitDistance n z w) atTop (𝓝 c) ∧
      ∀ n : ℕ, F.orbitDistance n z w ≠ c
end MCWDClassification.HyperbolicSystem
end

section
namespace MCWDClassification.HyperbolicSystem
open Set Filter

open scoped Topology ENNReal

def LocallyEventuallyIsometric (F : HyperbolicSystem) : Prop :=
  ∀ K : Set (F.U 0), IsCompact K → ∃ N : ℕ,
    ∀ z ∈ K, ∀ w ∈ K, ¬ F.EventuallyCoincident z w →
      ∃ c : ℝ, 0 < c ∧ ∀ n ≥ N, F.orbitDistance n z w = c
end MCWDClassification.HyperbolicSystem
end

section
namespace MCWDClassification.HyperbolicSystem
open Set Filter

open scoped Topology ENNReal

def orbitInjectivityRadius (F : HyperbolicSystem) (n : ℕ) (z : F.U 0) : ℝ≥0∞ :=
  injectivityRadius (F.discCover n) (F.orbit z n)
end MCWDClassification.HyperbolicSystem
end

section
namespace MCWDClassification.HyperbolicSystem
open Set Filter

open scoped Topology ENNReal

def EssentiallyThin (F : HyperbolicSystem) : Prop :=
  ∃ z : F.U 0, ∃ k : ℕ → ℕ, StrictMono k ∧
    Tendsto (fun n => F.orbitInjectivityRadius (k n) z) atTop (𝓝 0)
end MCWDClassification.HyperbolicSystem
end

section
namespace MCWDClassification.HyperbolicSystem
open Set Filter

open scoped Topology ENNReal

def EssentiallyThick (F : HyperbolicSystem) : Prop := ¬ F.EssentiallyThin
end MCWDClassification.HyperbolicSystem
end
