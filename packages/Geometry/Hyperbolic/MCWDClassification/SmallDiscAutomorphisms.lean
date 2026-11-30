module
public import MCWDClassification.DiscAutomorphismHurwitz

@[expose] public section
open Set Function Filter Topology
noncomputable section
namespace MCWDClassification
open AreaDeficit.Surfaces

/-- The compactness/Hurwitz argument of Proposition 3.4: fixed-point-free
automorphisms whose values at zero approach zero converge to the identity. -/
theorem discAut_tendsto_one_of_fixedPointFree_and_zero
    (e : ℕ → DiscAut) (hfree : ∀ n a, (e n).val a ≠ a)
    (hzero : Tendsto (fun n => (e n).val discZero) atTop (𝓝 discZero)) :
    Tendsto e atTop (𝓝 1) := by
  rw [Filter.tendsto_def]
  intro S hS
  by_contra hnot
  have hfreq : ∃ᶠ n in atTop, e n ∉ S := by
    exact not_eventually.mp hnot
  obtain ⟨k, hk, hkS⟩ := extraction_of_frequently_atTop hfreq
  obtain ⟨g, j, hj, ht⟩ := discAut_tendsto_subseq_of_moving_point_images
    (e ∘ k) (fun _ => discZero) discZero discZero tendsto_const_nhds
    (hzero.comp hk.tendsto_atTop)
  have hval := ((continuous_discAut_eval discZero).tendsto g).comp ht
  have hzero' := (hzero.comp hk.tendsto_atTop).comp hj.tendsto_atTop
  have hg0 : g.val discZero = discZero := tendsto_nhds_unique hval hzero'
  have hg1 : g = 1 := discAut_limit_eq_one_of_fixed_point ((e ∘ k) ∘ j) g ht
    (fun n a => hfree (k (j n)) a) discZero hg0
  rw [hg1] at ht
  obtain ⟨n, hn⟩ := (ht.eventually hS).exists
  exact hkS (j n) hn

/-- The Euclidean uniform convergence asserted in the same paragraph. -/
theorem discAut_tendstoUniformly_id_of_fixedPointFree_and_zero
    (e : ℕ → DiscAut) (hfree : ∀ n a, (e n).val a ≠ a)
    (hzero : Tendsto (fun n => (e n).val discZero) atTop (𝓝 discZero)) :
    TendstoUniformly (fun n (z : unitDisc) => ((e n).val z : ℂ))
      (fun z : unitDisc => (z : ℂ)) atTop := by
  exact discAut_tendstoUniformly (discAut_tendsto_one_of_fixedPointFree_and_zero e hfree hzero)

end MCWDClassification
