module
public import MCWDClassification.DiscreteGroupPowers
public import MCWDClassification.DiscAutomorphismActionCompactness

@[expose] public section
open Set AreaDeficit.Surfaces
noncomputable section
namespace MCWDClassification

/-- Every nonidentity element of a torsion-free Fuchsian group acts
without interior fixed points. A fixed point would bound all powers in
one compact displacement set, contrary to discreteness and torsion-freeness. -/
theorem fuchsian_fixed_point_free (H : ClosedSubgroup DiscAut)
    (hH : IsTorsionFreeFuchsian H) (g : H) (hg : g ≠ 1)
    (a : unitDisc) : g.val.val a ≠ a := by
  intro ha
  have hpow : ∀ n : ℕ, ((g ^ n : H) : DiscAut).val a = a := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ']
      change g.val.val (((g ^ n : H) : DiscAut).val a) = a
      rw [ih, ha]
  let R := 2 * RiemannDynamics.hyperbolicDistDisk (discZero : ℂ) (a : ℂ)
  obtain ⟨n, hn⟩ := fuchsian_exists_pow_outside H hH g hg
    (isCompact_discAut_zero_displacement R)
  apply hn
  change RiemannDynamics.hyperbolicDistDisk (discZero : ℂ)
    (((g ^ n : H) : DiscAut).val discZero : ℂ) ≤ R
  let e : DiscAut := (g ^ n : H)
  have he : e.val a = a := hpow n
  have hi := holomorphic_disc_homeomorph_distance e.val e.property.1 e.property.2 a discZero
  rw [he] at hi
  have ht := RiemannDynamics.hyperbolicDistDisk_triangle discZero.property a.property
    (e.val discZero).property
  rw [hi, RiemannDynamics.hyperbolicDistDisk_comm (a : ℂ) (discZero : ℂ)] at ht
  dsimp only [R]
  change RiemannDynamics.hyperbolicDistDisk (discZero : ℂ) (e.val discZero : ℂ) ≤ _
  linarith

end MCWDClassification
