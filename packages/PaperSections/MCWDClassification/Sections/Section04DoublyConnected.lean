module
public import MCWDClassification.Sections.Section04Homomorphisms
public import MCWDClassification.Corollary44Reduction

@[expose] public section
open Set Function Filter
open scoped Topology ENNReal
noncomputable section
namespace MCWDClassification

/--Source: source/MCWD.pdf.                  
                                                               -/
theorem corollary_4_4 (F : HyperbolicSystem)
    (hF : F.InfinitesimallyEventuallyIsometric) (hthin : F.EssentiallyThin) :
    ∃ N : ℕ, ∀ n ≥ N, IsDoublyConnected (F.U n) ∧
      IsCoveringMap (F.map n) ∧ Surjective (F.map n) ∧
      ∀ y : F.U (n + 1), Finite {x : F.U n // F.map n x = y} := by
  obtain ⟨z, s, hs, hz⟩ := hthin
  obtain ⟨L⟩ := nonempty_preferredDiscLift F z
  have hnc : ¬ F.InfinitesimallyContracting := by
    intro hc
    obtain ⟨N, hN⟩ := hF
    have hsum : Summable (fun n => 1 - F.distortion n z) := by
      apply summable_of_ne_finset_zero (s := Finset.range N)
      intro n hn
      rw [hN n (by simpa only [Finset.mem_range, not_lt] using hn) z, sub_self]
    exact ((not_summable_iff_tendsto_nat_atTop_of_nonneg
      (fun n => F.distortion_defect_nonneg n z)).mpr (hc z)) hsum
  obtain ⟨G, H, ψ, Ψ, hG, ht, hg, hfree, hψ, hΨ, hradius, hthick, hzero, hmodels, hevent⟩ :=
    lemma_4_3 F z L hnc
  have hn : ¬ DiscreteTopology H := fun hd => (hthick.mp hd) ⟨z, s, hs, hz⟩
  have hr : Tendsto (fun n => F.orbitInjectivityRadius n z) atTop (𝓝 0) := by
    by_contra h
    exact hn (hzero.mpr h)
  obtain ⟨N, hN⟩ := hevent hF
  exact corollary_4_4_of_limit_group F z L hF H hfree (hmodels hn) Ψ
    ⟨N, fun n hn => (hN n hn).2⟩ hr

end MCWDClassification
