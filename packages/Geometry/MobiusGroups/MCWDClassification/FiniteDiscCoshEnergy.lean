module
public import MCWDClassification.DiscCentreEnergy
public import MCWDClassification.DiscCoshDistance

@[expose] public section
open Set AreaDeficit.Surfaces
noncomputable section
namespace MCWDClassification

/-- The hyperbolic-cosine energy of a finite collection of disc points. -/
def discFiniteCoshEnergy (p : ℕ → unitDisc) (n : ℕ) (z : unitDisc) : ℝ :=
  ∑ j ∈ Finset.range n,
    Real.cosh (RiemannDynamics.hyperbolicDistDisk (z : ℂ) (p j : ℂ))

theorem discCentreEnergy_add (A C D A' C' D' : ℝ) (z : unitDisc) :
    discCentreEnergy (A + A') (C + C') (D + D') z =
      discCentreEnergy A C D z + discCentreEnergy A' C' D' z := by
  unfold discCentreEnergy discCentreQuadratic
  ring

/-- A single cosine-distance term has a positive radial coefficient. -/
theorem cosh_disc_distance_centre_energy (w : unitDisc) :
    ∃ A C D : ℝ, 0 < A ∧ ∀ z : unitDisc,
      Real.cosh (RiemannDynamics.hyperbolicDistDisk (z : ℂ) (w : ℂ)) =
        discCentreEnergy A C D z := by
  let q := 1 - ‖(w : ℂ)‖ ^ 2
  have hw : ‖(w : ℂ)‖ < 1 := by simpa [unitDisc, Metric.mem_ball] using w.property
  have hq : 0 < q := by dsimp [q]; nlinarith [norm_nonneg (w : ℂ)]
  refine ⟨(1 + ‖(w : ℂ)‖ ^ 2) / q, -4 * (w : ℂ).re / q,
    -4 * (w : ℂ).im / q, div_pos (by positivity) hq, ?_⟩
  intro z
  rw [cosh_disc_distance_coordinates]
  unfold discCentreEnergy discCentreQuadratic
  dsimp [q]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

/-- The finite sum has the same rational form, with positive radial
coefficient whenever the collection is nonempty. -/
theorem discFiniteCoshEnergy_representation (p : ℕ → unitDisc) (n : ℕ) :
    ∃ A C D : ℝ, 0 ≤ A ∧ (0 < n → 0 < A) ∧
      ∀ z, discFiniteCoshEnergy p n z = discCentreEnergy A C D z := by
  induction n with
  | zero =>
    refine ⟨0, 0, 0, le_rfl, by omega, ?_⟩
    intro z
    simp [discFiniteCoshEnergy, discCentreEnergy, discCentreQuadratic]
  | succ n ih =>
    obtain ⟨A, C, D, hA, _, hrep⟩ := ih
    obtain ⟨A', C', D', hA', hterm⟩ := cosh_disc_distance_centre_energy (p n)
    refine ⟨A + A', C + C', D + D', by linarith, by intro _; linarith, ?_⟩
    intro z
    rw [discCentreEnergy_add]
    change (∑ j ∈ Finset.range (n + 1), _) = _
    rw [Finset.sum_range_succ]
    exact congrArg₂ (· + ·) (hrep z) (hterm z)

/-- Two minimizers of a nonempty finite cosine-distance energy coincide. -/
theorem discFiniteCoshEnergy_unique_minimizer (p : ℕ → unitDisc) (n : ℕ) (hn : 0 < n)
    (a b : unitDisc)
    (ha : ∀ z, discFiniteCoshEnergy p n a ≤ discFiniteCoshEnergy p n z)
    (hb : ∀ z, discFiniteCoshEnergy p n b ≤ discFiniteCoshEnergy p n z) : a = b := by
  obtain ⟨A, C, D, _, hA, hrep⟩ := discFiniteCoshEnergy_representation p n
  apply discCentreEnergy_unique_minimizer A C D (hA hn)
  · intro z
    rw [← hrep z]
    exact Finset.sum_nonneg (fun j _ => (Real.cosh_pos _).le)
  · intro z
    simpa only [hrep] using ha z
  · intro z
    simpa only [hrep] using hb z

end MCWDClassification
