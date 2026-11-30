module
public import Mathlib

@[expose] public section
noncomputable section
open Set Function Filter Metric Topology TopologicalSpace
open scoped Manifold ContDiff ENNReal BigOperators OnePoint unitInterval
universe u v w

/-! Statement data for Geometry. Source: source/MCWD.pdf. -/

section
namespace AreaDeficit.Surfaces
open Set Metric Function

open scoped Manifold Topology

def unitDisc : TopologicalSpace.Opens ℂ := ⟨ball 0 1, isOpen_ball⟩
end AreaDeficit.Surfaces
end

section
namespace AreaDeficit.Surfaces
open Set Metric Function

open scoped Manifold Topology

/-- A surjective holomorphic covering of the surface M by the unit disc. The structure
supplies its projection, holomorphicity, covering property and surjectivity. -/
structure DiscCover (M : Type*) [TopologicalSpace M] [ChartedSpace ℂ M]
    [IsManifold 𝓘(ℂ) 1 M] where
  projection : unitDisc → M
  holomorphic : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) projection
  covering : IsCoveringMap projection
  surjective : Surjective projection
end AreaDeficit.Surfaces
end

section
namespace AreaDeficit.Surfaces
open Set Function Filter Topology

open scoped Manifold Topology
variable {M N : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
  [IsManifold 𝓘(ℂ) 1 M] [TopologicalSpace N] [ChartedSpace ℂ N]
  [IsManifold 𝓘(ℂ) 1 N]
noncomputable def planeExtension {U : TopologicalSpace.Opens ℂ} (g : U → ℂ) (z : ℂ) : ℂ := by
  classical
  exact if hz : z ∈ U then g ⟨z,hz⟩ else 0
end AreaDeficit.Surfaces
end

section
namespace AreaDeficit.Surfaces
open Set Function Filter Metric

open scoped Manifold Topology

noncomputable def discZero : unitDisc := ⟨0,by simp [unitDisc]⟩
end AreaDeficit.Surfaces
end

section
namespace AreaDeficit
open Set Filter InnerProductSpace Laplacian

open scoped Topology ContDiff

noncomputable def discDenom (z : ℂ) : ℝ := 1 - Complex.normSq z
end AreaDeficit
end

section
namespace AreaDeficit
open Set Filter InnerProductSpace Laplacian

open scoped Topology ContDiff

noncomputable def discDensity (z : ℂ) : ℝ := 2 / discDenom z
end AreaDeficit
end

section
namespace AreaDeficit.Surfaces.DiscCover
open Set Function Filter Metric

open scoped Manifold Topology
variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
  [IsManifold 𝓘(ℂ) 1 M]
noncomputable def fibreDensity (p : DiscCover M) (c : OpenPartialHomeomorph M ℂ)
    (w : unitDisc) : ℝ :=
  discDensity w / ‖deriv (planeExtension (c ∘ p.projection)) w‖
end AreaDeficit.Surfaces.DiscCover
end

section
namespace AreaDeficit.Surfaces.DiscCover
open Set Function Filter Metric

open scoped Manifold Topology
variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
  [IsManifold 𝓘(ℂ) 1 M]
noncomputable def density (p : DiscCover M) (c : OpenPartialHomeomorph M ℂ) (x : M) : ℝ :=
  p.fibreDensity c (Classical.choose (p.surjective x))
end AreaDeficit.Surfaces.DiscCover
end

section
namespace RiemannDynamics
open Complex Real Metric

noncomputable def hyperbolicDistDisk (z w : ℂ) : ℝ :=
  2 * Real.arsinh (‖z - w‖ / Real.sqrt ((1 - ‖z‖^2) * (1 - ‖w‖^2)))
end RiemannDynamics
end

section
namespace MCWDClassification
open Set Function Metric

open scoped Manifold

open AreaDeficit.Surfaces
variable {M N : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
  [IsManifold 𝓘(ℂ) 1 M] [TopologicalSpace N] [ChartedSpace ℂ N]
  [IsManifold 𝓘(ℂ) 1 N]
def coverDistance (p : DiscCover M) (x y : M) : ℝ :=
  sInf {r : ℝ | ∃ u v : unitDisc,
    p.projection u = x ∧ p.projection v = y ∧
      r = RiemannDynamics.hyperbolicDistDisk (u : ℂ) (v : ℂ)}
end MCWDClassification
end

section
namespace MCWDClassification
open Set Function Metric

open scoped Manifold

open AreaDeficit.Surfaces
variable {M N : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
  [IsManifold 𝓘(ℂ) 1 M] [TopologicalSpace N] [ChartedSpace ℂ N]
  [IsManifold 𝓘(ℂ) 1 N]
def hyperbolicDistortion (p : DiscCover M) (q : DiscCover N)
    (f : M → N) (x : M) : ℝ :=
  q.density (chartAt ℂ (f x)) (f x) *
      ‖deriv ((chartAt ℂ (f x)) ∘ f ∘ (chartAt ℂ x).symm) ((chartAt ℂ x) x)‖ /
    p.density (chartAt ℂ x) x
end MCWDClassification
end

namespace AreaDeficit.Surfaces
theorem unitDisc_simplyConnected : SimplyConnectedSpace unitDisc := by
  let : ContractibleSpace (ball (0 : ℂ) 1) :=
    (convex_ball (0 : ℂ) 1).contractibleSpace (nonempty_ball.mpr (by norm_num))
  change SimplyConnectedSpace (ball (0 : ℂ) 1)
  infer_instance
end AreaDeficit.Surfaces
namespace MCWDClassification
open AreaDeficit.Surfaces
variable {M : Type*} [TopologicalSpace M] [T1Space M] [ChartedSpace ℂ M]
  [IsManifold 𝓘(ℂ) 1 M]
/-- Length is the supremum of polygonal distance sums along the path. -/
def hyperbolicPathLength (p : DiscCover M) {x y : M} (γ : Path x y) : ℝ≥0∞ :=
  ⨆ q : ℕ × {a : ℕ → unitInterval // Monotone a ∧ ∀ i, a i ∈ (univ : Set unitInterval)},
    ∑ i ∈ Finset.range q.1,
      ENNReal.ofReal (coverDistance p (γ (q.2.val (i+1))) (γ (q.2.val i)))
end MCWDClassification

section
namespace MCWDClassification
open Set Function

open scoped Manifold ENNReal

open AreaDeficit.Surfaces
variable {M : Type*} [TopologicalSpace M] [T1Space M] [ChartedSpace ℂ M]
  [IsManifold 𝓘(ℂ) 1 M]
def injectivityRadius (p : DiscCover M) (x : M) : ℝ≥0∞ :=
  ⨅ γ : {γ : Path x x // ¬ γ.Homotopic (Path.refl x)}, hyperbolicPathLength p γ.val / 2
end MCWDClassification
end
