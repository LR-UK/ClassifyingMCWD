module
public import MCWDClassification.FiniteDiscCoshCentre

@[expose] public section
open Set AreaDeficit.Surfaces
noncomputable section
namespace MCWDClassification

/-- A periodic automorphism cyclically permutes the terms of its orbit energy. -/
theorem discFiniteCoshEnergy_orbit_invariant (e : DiscAut) (n : ℕ)
    (hn : e ^ n = 1) (x : unitDisc) :
    discFiniteCoshEnergy (fun j => (e ^ j).val discZero) n (e.val x) =
      discFiniteCoshEnergy (fun j => (e ^ j).val discZero) n x := by
  let f : ℕ → ℝ := fun j =>
    Real.cosh (RiemannDynamics.hyperbolicDistDisk (e.val x : ℂ)
      ((e ^ j).val discZero : ℂ))
  have hperiod : f n = f 0 := by simp only [f, hn, pow_zero]
  have hstep (j : ℕ) : f (j + 1) =
      Real.cosh (RiemannDynamics.hyperbolicDistDisk (x : ℂ)
        ((e ^ j).val discZero : ℂ)) := by
    dsimp only [f]
    rw [pow_succ' e j]
    change Real.cosh (RiemannDynamics.hyperbolicDistDisk (e.val x : ℂ)
      (e.val ((e ^ j).val discZero) : ℂ)) = _
    rw [holomorphic_disc_homeomorph_distance e.val e.property.1 e.property.2]
  have hshift : (∑ j ∈ Finset.range n, f (j + 1)) =
      ∑ j ∈ Finset.range n, f j := by
    have hlast := Finset.sum_range_succ f n
    have hfirst := Finset.sum_range_succ' f n
    rw [hperiod] at hlast
    linarith
  change (∑ j ∈ Finset.range n, f j) = _
  rw [← hshift]
  exact Finset.sum_congr rfl (fun j _ => hstep j)

/-- A holomorphic disc automorphism of positive finite period has a fixed
point: its unique finite-orbit centre is invariant. -/
theorem discAut_fixed_point_of_pow_eq_one (e : DiscAut) (n : ℕ)
    (hn : 0 < n) (hp : e ^ n = 1) : ∃ a : unitDisc, e.val a = a := by
  let p : ℕ → unitDisc := fun j => (e ^ j).val discZero
  obtain ⟨a, ha⟩ := exists_minimizer_discFiniteCoshEnergy p n hn
  refine ⟨a, discFiniteCoshEnergy_unique_minimizer p n hn (e.val a) a ?_ ha⟩
  intro z
  have he : discFiniteCoshEnergy p n (e.val a) = discFiniteCoshEnergy p n a :=
    discFiniteCoshEnergy_orbit_invariant e n hp a
  rw [he]
  exact ha z

end MCWDClassification
