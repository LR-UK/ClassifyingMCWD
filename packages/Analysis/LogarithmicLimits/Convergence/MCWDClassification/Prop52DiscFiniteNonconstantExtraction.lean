module
public import MCWDClassification.Prop52DiscSphericalAnchorNonconstancy
public import MCWDClassification.Prop52FiniteDiscSphericalLimit
public import MCWDClassification.Prop52FullDiscFiniteLimit

@[expose] public section
open Set Filter Metric Function
open scoped Topology
noncomputable section
namespace MCWDClassification

/-- Actual holomorphic disc maps with eventual compact univalence and a
two-sided shrinking anchor have a finite, nonconstant FULL-disc complex
locally uniform subsequential limit, fixing zero. -/
theorem prop52_exists_finite_nonconstant_disc_limit_with_anchor
    (f : ℕ → ℂ → ℂ) (a : ℕ → ℂ) (t : ℕ → ℝ)
    (A B : ℝ) (hA : 0 < A) (hB : 0 < B)
    (hf : ∀ n, DifferentiableOn ℂ (f n) (ball 0 1)) (h0 : ∀ n, f n 0 = 0)
    (hi : ∀ r : ℝ, 0 < r → r < 1 → ∀ᶠ n in atTop, InjOn (f n) (ball 0 r))
    (ha : Tendsto a atTop (𝓝 0))
    (hanchor : ∀ᶠ n in atTop, 0 < t n ∧ A*t n ≤ ‖a n‖ ∧ ‖a n‖ ≤ B*t n ∧ ‖f n (a n)‖ = t n) :
    ∃ (φ : ℕ → ℕ) (q : ℂ → ℂ), StrictMono φ ∧
      DifferentiableOn ℂ q (ball 0 1) ∧ q 0 = 0 ∧
      (∀ b : ℂ, ¬ ∀ z ∈ ball (0 : ℂ) 1, q z = b) ∧
      TendstoLocallyUniformlyOn (fun n => f (φ n)) q atTop (ball 0 1) := by
  obtain ⟨φ,g,hφ,hconv⟩ := prop52_exists_spherical_limit_eventually_univalent_disc f hf h0 hi
  have hff (n : ℕ) := hf (φ n)
  have h00 (n : ℕ) := h0 (φ n)
  have hii (r : ℝ) (hr : 0 < r) (hr1 : r < 1) :
      ∀ᶠ n in atTop, InjOn (f (φ n)) (ball 0 r) := hφ.tendsto_atTop.eventually (hi r hr hr1)
  have hnc := prop52_nonconstant_disc_spherical_limit_with_anchor
    (fun n => f (φ n)) (fun n => a (φ n)) (fun n => t (φ n)) A B hA hB hff h00 hii
    (ha.comp hφ.tendsto_atTop) (hφ.tendsto_atTop.eventually hanchor) g hconv
  have hfin := prop52_finite_disc_spherical_limit (fun n => f (φ n)) hff g hconv hnc
  obtain ⟨q,hq,hq0,hqc,hmatch⟩ := prop52_full_disc_limit_of_finite_spherical_limit
    (fun n => f (φ n)) hff h00 g hconv hfin
  refine ⟨φ,q,hφ,hq,hq0,?_,hqc⟩
  intro b hb
  apply hnc (b : OnePoint ℂ)
  intro z
  rw [←hmatch z,hb z z.2.1]

/-- Finite initial segments need no holomorphy or normalization. The
extraction is of the ORIGINAL maps and remains strictly increasing. -/
theorem prop52_exists_finite_nonconstant_disc_limit_with_eventual_anchor
    (f : ℕ → ℂ → ℂ) (a : ℕ → ℂ) (t : ℕ → ℝ)
    (A B : ℝ) (hA : 0 < A) (hB : 0 < B)
    (hf : ∀ᶠ n in atTop, DifferentiableOn ℂ (f n) (ball 0 1))
    (h0 : ∀ᶠ n in atTop, f n 0 = 0)
    (hi : ∀ r : ℝ, 0 < r → r < 1 → ∀ᶠ n in atTop, InjOn (f n) (ball 0 r))
    (ha : Tendsto a atTop (𝓝 0))
    (hanchor : ∀ᶠ n in atTop, 0 < t n ∧ A*t n ≤ ‖a n‖ ∧ ‖a n‖ ≤ B*t n ∧ ‖f n (a n)‖ = t n) :
    ∃ (φ : ℕ → ℕ) (q : ℂ → ℂ), StrictMono φ ∧
      DifferentiableOn ℂ q (ball 0 1) ∧ q 0 = 0 ∧
      (∀ b : ℂ, ¬ ∀ z ∈ ball (0 : ℂ) 1, q z = b) ∧
      TendstoLocallyUniformlyOn (fun n => f (φ n)) q atTop (ball 0 1) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hf.and h0)
  have htail : Tendsto (fun n : ℕ => n+N) atTop atTop := tendsto_add_atTop_nat N
  obtain ⟨φ,q,hφ,hq,hq0,hnc,hqc⟩ := prop52_exists_finite_nonconstant_disc_limit_with_anchor
    (fun n => f (n+N)) (fun n => a (n+N)) (fun n => t (n+N)) A B hA hB
    (fun n => (hN (n+N) (by omega)).1) (fun n => (hN (n+N) (by omega)).2)
    (fun r hr hr1 => htail.eventually (hi r hr hr1)) (ha.comp htail) (htail.eventually hanchor)
  exact ⟨fun n => φ n+N,q,(fun _ _ hij => Nat.add_lt_add_right (hφ hij) N),hq,hq0,hnc,hqc⟩
end MCWDClassification
