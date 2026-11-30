module
public import BoundedWanderingDomains.Surfaces.UniformizationBridge

@[expose] public section
open Set Function
open scoped Manifold ContDiff
noncomputable section
namespace MCWDClassification

/-- Definition 1.10 (lines 336–338): a non-autonomous system of
nonconstant holomorphic maps between hyperbolic Riemann surfaces.
Hyperbolicity is the existing RiemannDynamics universal-cover property.
The standard Hausdorff and second-countability conditions are included in
the meaning of Riemann surface. No dynamical conclusion is a field. -/
structure HyperbolicSystem where
  U : ℕ → Type
  [topology : ∀ n, TopologicalSpace (U n)]
  [charts : ∀ n, ChartedSpace ℂ (U n)]
  [analytic : ∀ n, IsManifold 𝓘(ℂ) ω (U n)]
  [hausdorff : ∀ n, T2Space (U n)]
  [secondCountable : ∀ n, SecondCountableTopology (U n)]
  [connected : ∀ n, ConnectedSpace (U n)]
  hyperbolic : ∀ n, RiemannDynamics.IsHyperbolic (U n)
  map : ∀ n, U n → U (n + 1)
  holomorphic : ∀ n, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (map n)
  nonconstant : ∀ n, ¬ ∃ c : U (n + 1), ∀ z, map n z = c

attribute [instance] HyperbolicSystem.topology HyperbolicSystem.charts
  HyperbolicSystem.analytic HyperbolicSystem.hausdorff
  HyperbolicSystem.secondCountable HyperbolicSystem.connected

namespace HyperbolicSystem

/-- Definition 2.5: the orbit from time zero. -/
def orbit (F : HyperbolicSystem) (z : F.U 0) : (n : ℕ) → F.U n
  | 0 => z
  | n + 1 => F.map n (F.orbit z n)

/-- Definition 2.5: n is the starting time and k the number of iterates. -/
def iterate (F : HyperbolicSystem) (n : ℕ) : (k : ℕ) → F.U n → F.U (n + k)
  | 0 => id
  | k + 1 => F.map (n + k) ∘ F.iterate n k

@[simp] theorem orbit_zero (F : HyperbolicSystem) (z : F.U 0) :
    F.orbit z 0 = z := rfl

@[simp] theorem orbit_succ (F : HyperbolicSystem) (z : F.U 0) (n : ℕ) :
    F.orbit z (n + 1) = F.map n (F.orbit z n) := rfl

@[simp] theorem iterate_zero (F : HyperbolicSystem) (n : ℕ) :
    F.iterate n 0 = id := rfl

@[simp] theorem iterate_succ (F : HyperbolicSystem) (n k : ℕ) :
    F.iterate n (k + 1) = F.map (n + k) ∘ F.iterate n k := rfl

/-- Disc coverings are obtained from uniformisation, not assumed as
extra dynamical hypotheses. This is not the preferred-lift Lemma 2.6. -/
def discCover (F : HyperbolicSystem) (n : ℕ) : AreaDeficit.Surfaces.DiscCover (F.U n) :=
  Classical.choice (AreaDeficit.Surfaces.nonempty_discCover_of_isHyperbolic (F.hyperbolic n))

end HyperbolicSystem
end MCWDClassification
