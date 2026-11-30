module
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Tactic

@[expose] public section
open Set Filter
namespace MCWDClassification

/-- The nondecreasing choice of exhaustion indices in revised lines 949-950.
No monotonicity of the individual starting times is assumed. -/
theorem exists_monotone_admissible_stage (t : ℕ → ℕ) :
    ∃ j : ℕ → ℕ, Monotone j ∧ Tendsto j atTop atTop ∧
      ∀ n ≥ t 0, t (j n) ≤ n := by
  let S (n : ℕ) := (Finset.range (n + 1)).filter (fun k => t k ≤ n)
  let j (n : ℕ) := (S n).sup id
  have hm : Monotone j := by
    intro n m hnm
    apply Finset.sup_mono
    intro k hk
    simp only [S, Finset.mem_filter, Finset.mem_range] at hk ⊢
    exact ⟨by omega, hk.2.trans hnm⟩
  refine ⟨j, hm, ?_, ?_⟩
  · apply hm.tendsto_atTop_atTop_iff.mpr
    intro k
    refine ⟨max k (t k), ?_⟩
    apply Finset.le_sup (f := id)
    simp only [S, Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, le_max_right _ _⟩
  · intro n hn
    have hzero : 0 ∈ S n := by simp [S, hn]
    have hj : j n ∈ S n := by
      have h := Finset.sup_mem_of_nonempty (f := id) ⟨0, hzero⟩
      simpa only [j, Set.image_id, Finset.mem_coe] using h
    exact (Finset.mem_filter.mp hj).2

/-- Diagonal absorption once every compact set is contained in an exhaustion
stage and each stage has its own valid-time threshold. This is the compact
quantifier in the author's annulus construction, not an annulus-existence
or modulus theorem. -/
theorem diagonal_eventually_mapsTo
    {X : Type*} [TopologicalSpace X] {Y : ℕ → Type*}
    (K : ℕ → Set X) (hK : Monotone K)
    (hexhaust : ∀ Q : Set X, IsCompact Q → ∃ k, Q ⊆ K k)
    (p : ∀ n, X → Y n) (A : ∀ n, ℕ → Set (Y n))
    (t j : ℕ → ℕ) (hj : Tendsto j atTop atTop)
    (hadmiss : ∀ᶠ n in atTop, t (j n) ≤ n)
    (hcontains : ∀ k n, t k ≤ n → MapsTo (p n) (K k) (A n k)) :
    ∀ Q : Set X, IsCompact Q →
      ∀ᶠ n in atTop, MapsTo (p n) Q (A n (j n)) := by
  intro Q hQ
  obtain ⟨k, hk⟩ := hexhaust Q hQ
  have hlarge : ∀ᶠ n in atTop, k ≤ j n := hj.eventually (eventually_ge_atTop k)
  filter_upwards [hadmiss, hlarge] with n hn hkn
  intro x hx
  exact hcontains (j n) n hn (hK hkn (hk hx))

end MCWDClassification
