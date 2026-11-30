module
public import MCWDClassification.Dynamics
public import MCWDClassification.DiscRotations

@[expose] public section
open Set Function
open scoped Manifold
noncomputable section
namespace MCWDClassification
open AreaDeficit.Surfaces

/-- The preferred-lift data of Lemma 2.6, including its displayed derivative
 identity. Existence is proved separately from the already checked recursive
 construction; no limit-function or limit-group assertion is a field. -/
structure PreferredDiscLift (F : HyperbolicSystem) (z : F.U 0) where
  cover : ∀ n, DiscCover (F.U n)
  map : ℕ → unitDisc → unitDisc
  cover_zero : ∀ n, (cover n).projection discZero = F.orbit z n
  holomorphic : ∀ n, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (map n)
  nonconstant : ∀ n, ¬ ∃ c : unitDisc, ∀ u, map n u = c
  map_zero : ∀ n, map n discZero = discZero
  intertwines : ∀ n, F.map n ∘ (cover n).projection = (cover (n + 1)).projection ∘ map n
  derivative_eq : ∀ n, deriv (planeExtension (fun u => (map n u : ℂ))) 0 =
    (F.distortion n z : ℂ)
  derivative_norm : ∀ n, ‖deriv (planeExtension (fun u => (map n u : ℂ))) 0‖ =
    F.distortion n z
  positive_at_regular : ∀ n,
    deriv ((chartAt ℂ (F.map n (F.orbit z n))) ∘ F.map n ∘
      (chartAt ℂ (F.orbit z n)).symm) ((chartAt ℂ (F.orbit z n)) (F.orbit z n)) ≠ 0 →
        0 < (deriv (planeExtension (fun u => (map n u : ℂ))) 0).re

end MCWDClassification
