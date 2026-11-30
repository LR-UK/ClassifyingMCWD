module
public import MCWDClassification.HarmonicSequenceLevels
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Tactic

@[expose] public section
open Set Function Filter
open scoped Topology
noncomputable section
namespace MCWDClassification

/-- The union-range step in the author's revised Theorem 5.1 proof.
Pointwise convergence and connectedness suffice; individual stages need not
have the full range. -/
theorem iUnion_range_eq_of_pointwise_limit_open_range
    {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    (u : ℕ → X → ℝ) (v : X → ℝ) (hu : ∀ n, Continuous (u n))
    (hv : IsOpen (range v))
    (ht : ∀ x, Tendsto (fun n => u n x) atTop (𝓝 (v x)))
    (hsub : ∀ n, range (u n) ⊆ range v) :
    (⋃ n, range (u n)) = range v := by
  apply Subset.antisymm
  · exact iUnion_subset hsub
  · intro y hy
    obtain ⟨a, b, hab, hI⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hv.mem_nhds hy)
    have hleft : (a + y) / 2 ∈ range v := hI ⟨by linarith [hab.1], by linarith [hab.1, hab.2]⟩
    have hright : (y + b) / 2 ∈ range v := hI ⟨by linarith [hab.1, hab.2], by linarith [hab.2]⟩
    obtain ⟨x, hx⟩ := hleft
    obtain ⟨z, hz⟩ := hright
    have he1 : ∀ᶠ n in atTop, u n x < y := (tendsto_order.mp (ht x)).2 y (by rw [hx]; linarith [hab.1])
    have he2 : ∀ᶠ n in atTop, y < u n z := (tendsto_order.mp (ht z)).1 y (by rw [hz]; linarith [hab.2])
    obtain ⟨n, hn1, hn2⟩ := (he1.and he2).exists
    exact mem_iUnion.mpr ⟨n, intermediate_value_univ x z (hu n) ⟨hn1.le, hn2.le⟩⟩

/--Source: source/MCWD.pdf.                     
                                                            -/
theorem iUnion_range_eq_of_surjective_descent
    (X : ℕ → Type*) (Y : Type*) (p : ∀ n, Y → X n)
    (hp : ∀ n, Surjective (p n)) (u : ∀ n, X n → ℝ) (v : ℕ → Y → ℝ)
    (h : ∀ n x, u n (p n x) = v n x) :
    (⋃ n, range (u n)) = ⋃ n, range (v n) := by
  congr 1
  funext n
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    obtain ⟨a, rfl⟩ := hp n x
    exact ⟨a, (h n a).symm⟩
  · rintro ⟨a, rfl⟩
    exact ⟨p n a, h n a⟩

end MCWDClassification
