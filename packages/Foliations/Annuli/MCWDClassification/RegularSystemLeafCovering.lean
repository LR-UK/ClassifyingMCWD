module
public import MCWDClassification.ProperSystemLeaves
public import MCWDClassification.SurfaceRegularLeafMap

@[expose] public section
open Set Function
open scoped Manifold
noncomputable section
namespace MCWDClassification.HyperbolicSystem

/--Source: source/MCWD.pdf.                 
                                                          -/
theorem iterate_mdifferentiable (F : HyperbolicSystem) (n k : ℕ) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (F.iterate n k) := by
  induction k with
  | zero => exact mdifferentiable_id
  | succ k ih => exact (F.holomorphic (n + k)).comp ih

/-- The system iterate is a local homeomorphism on a regular connected
harmonic leaf. The recurrence is derived for the full iterate. -/
theorem iterate_isLocalHomeomorph_regular_leaf
    (F : HyperbolicSystem) (u : ∀ n, C(F.U n, ℝ))
    (hrec : ∀ n x, u n x = u (n + 1) (F.map n x))
    (hh : ∀ n x, RiemannDynamics.MHarmonicAt (u n) x)
    (n k : ℕ) (a : F.U n)
    (hr : ∀ x ∈ levelComponent (u n) a,
      fderiv ℝ ((u n) ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) ≠ 0) :
    IsLocalHomeomorph (levelLeafMap (F.iterate n k) (u n) (u (n + k))
      (F.iterate_mdifferentiable n k).continuous
      (F.coordinate_eq_after_iterate (fun j => u j) hrec n k) a) := by
  exact isLocalHomeomorph_surface_regular_levelLeafMap (F.iterate n k)
    (F.iterate_mdifferentiable n k) (u n) (u (n + k))
    (F.coordinate_eq_after_iterate (fun j => u j) hrec n k) a
    (fun x _ => hh (n + k) (F.iterate n k x)) hr

/-- Under properness, the regular leaf maps as a covering to the compact
iterated leaf. The annulus theorem must still supply that compact leaf. -/
theorem iterate_isCoveringMap_regular_leaf
    (F : HyperbolicSystem) (hp : ∀ n, IsProperMap (F.map n))
    (u : ∀ n, C(F.U n, ℝ))
    (hrec : ∀ n x, u n x = u (n + 1) (F.map n x))
    (hh : ∀ n x, RiemannDynamics.MHarmonicAt (u n) x)
    (n k : ℕ) (a : F.U n)
    (hr : ∀ x ∈ levelComponent (u n) a,
      fderiv ℝ ((u n) ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) ≠ 0)
    (ht : IsCompact (levelComponent (u (n + k)) (F.iterate n k a))) :
    IsCoveringMap (levelLeafMap (F.iterate n k) (u n) (u (n + k))
      (F.iterate_mdifferentiable n k).continuous
      (F.coordinate_eq_after_iterate (fun j => u j) hrec n k) a) := by
  exact isCoveringMap_surface_regular_levelLeafMap (F.iterate n k)
    (F.iterate_mdifferentiable n k) (F.iterate_isProperMap hp n k)
    (u n) (u (n + k)) (u n).continuous
    (F.coordinate_eq_after_iterate (fun j => u j) hrec n k) a
    (fun x _ => hh (n + k) (F.iterate n k x)) hr ht

end MCWDClassification.HyperbolicSystem
