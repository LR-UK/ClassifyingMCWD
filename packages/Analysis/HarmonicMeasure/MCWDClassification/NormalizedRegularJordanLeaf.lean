module
public import MCWDClassification.NormalizedJordanLeafTail
public import MCWDClassification.RegularLeafJordanCovering

@[expose] public section
open Set Function Filter AreaDeficit.Surfaces
open scoped Topology Manifold
noncomputable section
namespace MCWDClassification.PreferredDiscLift

/-- The regular initial normalized harmonic leaf is a simple closed curve.
The late target curve is obtained from the established Jordan-leaf
construction, and the source curve follows by the author's proper-covering
argument. No Jordan target-leaf hypothesis is retained. -/
theorem isJordanCurve_initial_regular_normalized_leaf
    {F : HyperbolicSystem} {z : F.U 0} (P : PreferredDiscLift F z)
    (hF : ¬ F.InfinitesimallyContracting) (hthin : F.EssentiallyThin)
    (hp : ∀ n, IsProperMap (F.map n))
    (J : ℕ → unitDisc → unitDisc) (B : ClosedSubgroup DiscAut)
    (hJ : ∀ n, TendstoLocallyUniformly (fun k => liftedDiscIterate P.map n k) (J n) atTop)
    (hB : EventuallyGeometricallyConverges
      (fun n => (discDeckGroup (P.cover n) : Set DiscAut)) (B : Set DiscAut))
    (u : ∀ n, C(F.U n, ℝ))
    (hrec : ∀ n x, u n x = u (n + 1) (F.map n x))
    (hu : ∀ n a b, u n ((P.cover n).projection a) = u n ((P.cover n).projection b) ↔
      ∃ γ : B, γ.val.val (J n a) = J n b)
    (hh : ∀ n x, RiemannDynamics.MHarmonicAt (u n) x)
    (a : F.U 0)
    (hr : ∀ x ∈ levelComponent (u 0) a,
      fderiv ℝ ((u 0) ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) ≠ 0) :
    TauCeti.IsJordanCurve (levelComponent (u 0) a) := by
  obtain ⟨n, hn⟩ := (P.eventually_isJordanCurve_normalized_orbit_leaf hF hthin
    J B hJ hB u hu {a} isCompact_singleton).exists
  have ht := hn a (mem_singleton a)
  have hpO : ∀ k, IsProperMap (fun x => F.orbit x k) := by
    intro k
    induction k with
    | zero => exact isProperMap_id
    | succ k ih => exact (hp k).comp ih
  have hrecO : ∀ k x, u 0 x = u k (F.orbit x k) := by
    intro k
    induction k with
    | zero => intro x; rfl
    | succ k ih => intro x; exact (ih x).trans (hrec k (F.orbit x k))
  have hhol : ∀ k, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (fun x => F.orbit x k) := by
    intro k
    induction k with
    | zero => exact mdifferentiable_id
    | succ k ih => exact (F.holomorphic k).comp ih
  have hc := isCoveringMap_surface_regular_levelLeafMap (fun x => F.orbit x n)
    (hhol n) (hpO n) (u 0) (u n) (u 0).continuous (hrecO n) a
    (fun x _ => hh n (F.orbit x n)) hr ht.isCompact
  exact isJordanCurve_of_proper_covering (isConnected_levelComponent (u 0) a)
    _ hc (isProperMap_levelLeafMap (fun x => F.orbit x n)
      (u 0) (u n) (hpO n) (u 0).continuous (hrecO n) a) ht

end MCWDClassification.PreferredDiscLift
