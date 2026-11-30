module
public import MCWDClassification.SmallCommutatorContraction
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section
open Filter
open scoped Topology
namespace MCWDClassification

/-- Geometric decay along any chain of commutators with small left inputs. -/
theorem small_commutator_chain_bound {R : Type*} [NormedRing R] [NormOneClass R]
    (a c : ℕ → Rˣ) (ha : ∀ n, ‖(a n : R) - 1‖ ≤ 1 / 16)
    (hc : ‖(c 0 : R) - 1‖ ≤ 1 / 16)
    (hstep : ∀ n, c (n + 1) = a n * c n * (a n)⁻¹ * (c n)⁻¹) :
    ∀ n, ‖(c n : R) - 1‖ ≤ (1 / 2 : ℝ) ^ n * ‖(c 0 : R) - 1‖ := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    have hsmall : ‖(c n : R) - 1‖ ≤ 1 / 16 := by
      calc
        _ ≤ _ := ih
        _ ≤ 1 * ‖(c 0 : R) - 1‖ := mul_le_mul_of_nonneg_right
          (pow_le_one₀ (by norm_num) (by norm_num)) (norm_nonneg _)
        _ ≤ _ := by simpa using hc
    have h := norm_units_commutator_contracts (a n) (c n) (ha n) hsmall
    calc
      ‖(c (n + 1) : R) - 1‖ ≤ (1 / 2) * min ‖(a n : R) - 1‖ ‖(c n : R) - 1‖ := by
        simpa only [hstep n, Units.val_mul] using h
      _ ≤ (1 / 2) * ‖(c n : R) - 1‖ :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)
      _ ≤ (1 / 2) * ((1 / 2) ^ n * ‖(c 0 : R) - 1‖) :=
        mul_le_mul_of_nonneg_left ih (by norm_num)
      _ = _ := by rw [pow_succ]; ring

/-- The numerical distances in a small commutator chain tend to zero. -/
theorem small_commutator_chain_norm_tendsto_zero {R : Type*} [NormedRing R] [NormOneClass R]
    (a c : ℕ → Rˣ) (ha : ∀ n, ‖(a n : R) - 1‖ ≤ 1 / 16)
    (hc : ‖(c 0 : R) - 1‖ ≤ 1 / 16)
    (hstep : ∀ n, c (n + 1) = a n * c n * (a n)⁻¹ * (c n)⁻¹) :
    Tendsto (fun n => ‖(c n : R) - 1‖) atTop (𝓝 0) := by
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1)).mul_const ‖(c 0 : R) - 1‖
  simp only [zero_mul] at ht
  exact squeeze_zero (fun n => norm_nonneg _) (small_commutator_chain_bound a c ha hc hstep) ht

/-- An isolated identity forces a small commutator chain eventually to terminate.
The separation premise will be supplied by the discrete matrix subgroup. -/
theorem small_commutator_chain_eventually_one {R : Type*} [NormedRing R] [NormOneClass R]
    (a c : ℕ → Rˣ) (ha : ∀ n, ‖(a n : R) - 1‖ ≤ 1 / 16)
    (hc : ‖(c 0 : R) - 1‖ ≤ 1 / 16)
    (hstep : ∀ n, c (n + 1) = a n * c n * (a n)⁻¹ * (c n)⁻¹)
    (ε : ℝ) (hε : 0 < ε) (hsep : ∀ n, ‖(c n : R) - 1‖ < ε → c n = 1) :
    ∀ᶠ n in atTop, c n = 1 := by
  have ht := small_commutator_chain_norm_tendsto_zero a c ha hc hstep
  exact (ht.eventually (gt_mem_nhds hε)).mono (fun n hn => hsep n hn)

/-- A discrete set containing all commutators supplies the isolation used above.
Discreteness here is for the set of matrix values in the norm topology. -/
theorem small_commutator_chain_eventually_one_of_discrete
    {R : Type*} [NormedRing R] [NormOneClass R]
    (K : Set R) [DiscreteTopology K] (h1 : (1 : R) ∈ K)
    (a c : ℕ → Rˣ) (hcK : ∀ n, (c n : R) ∈ K)
    (ha : ∀ n, ‖(a n : R) - 1‖ ≤ 1 / 16)
    (hc : ‖(c 0 : R) - 1‖ ≤ 1 / 16)
    (hstep : ∀ n, c (n + 1) = a n * c n * (a n)⁻¹ * (c n)⁻¹) :
    ∀ᶠ n in atTop, c n = 1 := by
  let p : K := ⟨1, h1⟩
  obtain ⟨U, hU, heq⟩ := isOpen_induced_iff.mp (isOpen_discrete ({p} : Set K))
  have hp : (1 : R) ∈ U := by
    have h : p ∈ (Subtype.val ⁻¹' U : Set K) := by
      rw [heq]
      exact Set.mem_singleton p
    exact h
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU 1 hp
  apply small_commutator_chain_eventually_one a c ha hc hstep ε hε
  intro n hn
  have hmem : (⟨(c n : R), hcK n⟩ : K) ∈ (Subtype.val ⁻¹' U : Set K) :=
    hball (by simpa only [Metric.mem_ball, dist_eq_norm] using hn)
  rw [heq] at hmem
  apply Units.ext
  exact congrArg Subtype.val (Set.mem_singleton_iff.mp hmem)

end MCWDClassification
