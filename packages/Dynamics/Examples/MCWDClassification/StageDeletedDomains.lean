module
public import MCWDClassification.DeletedStageStability

@[expose] public section
open Set Metric
open scoped Topology
namespace MCWDClassification

/-- The union of all stage-m holes in row n, starting with m=n. -/
def stageDeletedUnion (A : ℕ → ℕ → Set ℂ) (n : ℕ) : Set ℂ := ⋃ m ≥ n, A n m

/-- The actual complement used to define U_n at the end of Proposition 7.1. -/
def stageDeletedDomain (A : ℕ → ℕ → Set ℂ) (n : ℕ) : Set ℂ :=
  ball 0 1 \ stageDeletedUnion A n

@[simp] theorem mem_stageDeletedDomain_iff (A : ℕ → ℕ → Set ℂ) (n : ℕ) (z : ℂ) :
    z ∈ stageDeletedDomain A n ↔ ‖z‖ < 1 ∧ ∀ m ≥ n, z ∉ A n m := by
  simp [stageDeletedDomain, stageDeletedUnion]

theorem zero_mem_stageDeletedDomain
    (A : ℕ → ℕ → Set ℂ) (hz : ∀ n m, n ≤ m → (0 : ℂ) ∉ A n m) (n : ℕ) :
    (0 : ℂ) ∈ stageDeletedDomain A n := by
  rw [mem_stageDeletedDomain_iff]
  exact ⟨by simp, fun m hm => hz n m hm⟩

theorem marked_point_notMem_stageDeletedDomain
    (A : ℕ → ℕ → Set ℂ) (c : ℕ → ℂ) (hc : ∀ n, c n ∈ A n n) (n : ℕ) :
    c n ∉ stageDeletedDomain A n := by
  intro h
  exact (mem_stageDeletedDomain_iff A n (c n)).mp h |>.2 n le_rfl (hc n)

/-- Finite-stage preimage identities give the exact final preimage identity.
The first stage is retained by row monotonicity; no deleted hole is dropped
when the next row starts at n+1. -/
theorem stageDeletedDomain_preimage
    (A : ℕ → ℕ → Set ℂ) (b : ℕ → ℂ → ℂ)
    (hrow : ∀ n m l, n ≤ m → m ≤ l → A n m ⊆ A n l)
    (hb : ∀ n, MapsTo (b n) (ball 0 1) (ball 0 1))
    (hpre : ∀ n m, n + 1 ≤ m → ∀ z ∈ ball (0 : ℂ) 1,
      b n z ∈ A (n + 1) m ↔ z ∈ A n m) (n : ℕ) :
    ball (0 : ℂ) 1 ∩ (b n) ⁻¹' stageDeletedDomain A (n + 1) =
      stageDeletedDomain A n := by
  ext z
  constructor
  · rintro ⟨hz, hnext⟩
    change b n z ∈ stageDeletedDomain A (n + 1) at hnext
    rw [mem_stageDeletedDomain_iff] at hnext ⊢
    refine ⟨mem_ball_zero_iff.mp hz, ?_⟩
    intro m hnm hzm
    let l := max m (n + 1)
    have hl : n + 1 ≤ l := le_max_right _ _
    have hzl : z ∈ A n l := hrow n m l hnm (le_max_left _ _) hzm
    exact hnext.2 l hl ((hpre n l hl z hz).mpr hzl)
  · intro hz
    have hcur := (mem_stageDeletedDomain_iff A n z).mp hz
    have hzD : z ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr hcur.1
    refine ⟨hzD, ?_⟩
    change b n z ∈ stageDeletedDomain A (n + 1)
    rw [mem_stageDeletedDomain_iff]
    refine ⟨mem_ball_zero_iff.mp (hb n hzD), ?_⟩
    intro m hnm hm
    exact hcur.2 m (by omega) ((hpre n m hnm z hzD).mp hm)

/-- Apply finite-stage stabilisation to the actual triangular rows A_n^m
used in the source construction. Connectedness is a separate obligation. -/
theorem isOpen_stageDeletedDomain
    (A : ℕ → ℕ → Set ℂ) (r : ℕ → ℝ)
    (hrow : ∀ n m l, n ≤ m → m ≤ l → A n m ⊆ A n l)
    (hr : Monotone r) (hr1 : ∀ m, r m < 1)
    (ht : Filter.Tendsto r Filter.atTop (𝓝 1))
    (hclosed : ∀ n m, n ≤ m → IsClosed (A n m))
    (hnew : ∀ n m, n ≤ m → Disjoint (A n (m + 1) \ A n m)
      (ball (0 : ℂ) (r (m + 1)))) (n : ℕ) :
    IsOpen (stageDeletedDomain A n) := by
  have htail : (⋃ j, A n (n + j)) = stageDeletedUnion A n := by
    ext z
    constructor
    · intro hz
      obtain ⟨j, hj⟩ := mem_iUnion.mp hz
      exact mem_iUnion.mpr ⟨n + j, mem_iUnion.mpr ⟨by omega, hj⟩⟩
    · intro hz
      obtain ⟨m, hm⟩ := mem_iUnion.mp hz
      obtain ⟨hnm, hzm⟩ := mem_iUnion.mp hm
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hnm
      exact mem_iUnion.mpr ⟨j, hzm⟩
  have ht' : Filter.Tendsto (fun j => r (n + j)) Filter.atTop (𝓝 1) := by
    simpa only [Function.comp_def, Nat.add_comm] using ht.comp (Filter.tendsto_add_atTop_nat n)
  change IsOpen (ball (0 : ℂ) 1 \ stageDeletedUnion A n)
  rw [← htail]
  apply isOpen_deleted_domain (fun j => A n (n + j)) (fun j => r (n + j))
    (fun i j hij => hrow n (n + i) (n + j) (by omega) (by omega))
    (fun i j hij => hr (by omega)) (fun j => hr1 (n + j)) ht'
    (fun j => hclosed n (n + j) (by omega))
  intro j
  simpa only [Nat.add_assoc] using hnew n (n + j) (by omega)

end MCWDClassification
