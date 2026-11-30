module
public import MCWDClassification.ProperHarmonicLeafCompactness
public import MCWDClassification.RegularSystemLeafCovering
public import MCWDClassification.ProperLeafCoveringFibres

@[expose] public section
open Set Function Filter AreaDeficit.Surfaces
open scoped Topology Manifold
noncomputable section
namespace MCWDClassification.HyperbolicSystem

/--Source: source/MCWD.pdf.                     
                                                                         
                                                                      
                                                                              -/
theorem regular_leaf_finite_covering
    (F : HyperbolicSystem) (hF : ¬ F.InfinitesimallyContracting)
    (hthin : F.EssentiallyThin) (hp : ∀ n, IsProperMap (F.map n))
    (u : ∀ n, C(F.U n, ℝ))
    (hrec : ∀ n x, u n x = u (n + 1) (F.map n x))
    (hh : ∀ n x, RiemannDynamics.MHarmonicAt (u n) x)
    (hu : ∀ k x y, u k x = u k y ↔
      Tendsto (fun n => (F.shift k).orbitDistance n x y) atTop (𝓝 0))
    (n k : ℕ) (a : F.U n)
    (hr : ∀ x ∈ levelComponent (u n) a,
      fderiv ℝ ((u n) ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) ≠ 0) :
    let p := levelLeafMap (F.iterate n k) (u n) (u (n + k))
      (F.iterate_mdifferentiable n k).continuous
      (F.coordinate_eq_after_iterate (fun j => u j) hrec n k) a
    IsCoveringMap p ∧ IsProperMap p ∧ Surjective p ∧ ∀ y, (p ⁻¹' {y}).Finite := by
  dsimp only
  have ht := isCompact_harmonic_levelComponent_at_every_time F hF hthin hp
    (fun j => u j) hu (n + k) (F.iterate n k a)
  have hfinite := regular_levelLeafMap_surjective_finite (F.iterate n k)
    (F.iterate_mdifferentiable n k) (F.iterate_isProperMap hp n k)
    (u n) (u (n + k)) (u n).continuous
    (F.coordinate_eq_after_iterate (fun j => u j) hrec n k) a
    (fun x _ => hh (n + k) (F.iterate n k x)) hr
  exact ⟨F.iterate_isCoveringMap_regular_leaf hp u hrec hh n k a hr ht,
    isProperMap_levelLeafMap (F.iterate n k) (u n) (u (n + k))
      (F.iterate_isProperMap hp n k) (u n).continuous
      (F.coordinate_eq_after_iterate (fun j => u j) hrec n k) a,
    hfinite⟩

end MCWDClassification.HyperbolicSystem
