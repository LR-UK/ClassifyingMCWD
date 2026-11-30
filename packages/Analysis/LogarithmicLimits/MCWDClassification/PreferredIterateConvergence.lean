module
public import MCWDClassification.PreferredLimitUniqueness

@[expose] public section
open Set Function Filter Metric AreaDeficit.Surfaces
open scoped Topology Manifold
noncomputable section
namespace MCWDClassification

/-- Once all subsequential limits agree, Montel compactness gives convergence
of the whole preferred iterate sequence, as in the next sentence of Lemma 4.1. -/
theorem PreferredDiscLift.iterates_tendsto_of_summable_limit
    {F : HyperbolicSystem} {z : F.U 0} (L : PreferredDiscLift F z)
    (hs : Summable (fun i => 1 - F.distortion i z))
    (k : ℕ) (s : ℕ → ℕ) (hsmono : StrictMono s) (G : ℂ → ℂ)
    (hG : TendstoLocallyUniformlyOn
      (fun n => planeExtension (fun u => (liftedDiscIterate L.map k (s n) u : ℂ)))
      G atTop (ball (0 : ℂ) 1)) :
    TendstoLocallyUniformlyOn
      (fun n => planeExtension (fun u => (liftedDiscIterate L.map k n u : ℂ)))
      G atTop (ball (0 : ℂ) 1) := by
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball]
  intro K hKsub hK
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  by_contra hn
  obtain ⟨t, ht, hbad⟩ := extraction_of_frequently_atTop (not_eventually.mp hn)
  obtain ⟨r, H, hr, hH, _, _, _⟩ := pointed_discMaps_subsequence
    (fun n => liftedDiscIterate L.map k (t n))
    (fun n => (L.pointed_lifted_iterate k (t n)).1)
    (fun n => (L.pointed_lifted_iterate k (t n)).2)
  have he := L.iterate_limit_unique_of_summable hs k s (t ∘ r) hsmono (ht.comp hr) G H hG hH
  have hu := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK).mp
    (hH.mono hKsub)
  obtain ⟨n, hn⟩ := (Metric.tendstoUniformlyOn_iff.mp hu ε hε).exists
  apply hbad (r n)
  intro x hx
  rw [he (hKsub hx)]
  exact hn x hx

/-- Existence and convergence of the preferred iterates at every starting
time in the summable-defect case, with holomorphic pointed disc-valued limit. -/
theorem PreferredDiscLift.exists_iterate_limit_of_summable
    {F : HyperbolicSystem} {z : F.U 0} (L : PreferredDiscLift F z)
    (hs : Summable (fun i => 1 - F.distortion i z)) (k : ℕ) :
    ∃ G : ℂ → ℂ,
      TendstoLocallyUniformlyOn
        (fun n => planeExtension (fun u => (liftedDiscIterate L.map k n u : ℂ)))
        G atTop (ball (0 : ℂ) 1) ∧
      DifferentiableOn ℂ G (ball (0 : ℂ) 1) ∧
      MapsTo G (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) ∧ G 0 = 0 := by
  obtain ⟨s, G, hsmono, hG, hhol, hmap, hzero⟩ := L.exists_lifted_iterate_limit k
  exact ⟨G, L.iterates_tendsto_of_summable_limit hs k s hsmono G hG, hhol, hmap, hzero⟩

end MCWDClassification
