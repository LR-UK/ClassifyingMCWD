module
public import MCWDClassification.VanishingRegionPeriods
public import MCWDClassification.AnnularNontriviality
public import MCWDClassification.CyclicTranslationOrbits

@[expose] public section
open Set Function Filter Topology AreaDeficit.Surfaces
open scoped Manifold
noncomputable section
namespace MCWDClassification

/-- Return of one deck iterate to a lifted leaf implies return of every
integer power, by the already constructed leaf stabilizer subgroup. -/
theorem deck_zpow_mem_lifted_leaf_of_return
    {M Z : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ) 1 M]
    (p : DiscCover M) (u : M → Z) (a : unitDisc) (γ : discDeckGroup p)
    (hret : γ.val.val a ∈ levelComponent (u ∘ p.projection) a) (k : ℤ) :
    (γ ^ k).val.val a ∈ levelComponent (u ∘ p.projection) a := by
  have hm := (mem_lifted_leaf_stabilizer_iff p u a γ).mpr hret
  exact (mem_lifted_leaf_stabilizer_iff p u a (γ ^ k)).mp
    ((discRegionStabilizer p (levelComponent (u ∘ p.projection) a)).zpow_mem hm k)

/-- The actual translation parameter of a deck element approaching the
identity tends to zero in the intertwined near-identity limit coordinate. -/
theorem intertwined_deck_translationParameter_tendsto_zero
    {M : ℕ → Type*} [∀ n, TopologicalSpace (M n)]
    [∀ n, ChartedSpace ℂ (M n)] [∀ n, IsManifold 𝓘(ℂ) 1 (M n)]
    (p : ∀ n, DiscCover (M n)) (G : ℕ → unitDisc → unitDisc)
    (hlim : TendstoLocallyUniformly G id atTop)
    (H : ClosedSubgroup DiscAut) (φ : ℂ → ℂ)
    (hφ : ContinuousOn φ (Metric.ball (0 : ℂ) 1))
    (htrans : ∀ δ ∈ H, ∃ t : ℝ, ∀ x : unitDisc,
      φ (δ.val x : ℂ) = φ (x : ℂ) + (t : ℂ))
    (Ψ : ∀ n, discDeckGroup (p n) →* H)
    (hΨ : ∀ n δ x, G n (δ.val.val x) = (Ψ n δ).val.val (G n x))
    (e : ∀ n, discDeckGroup (p n))
    (he : Tendsto (fun n => (e n).val) atTop (𝓝 1)) :
    Tendsto (fun n => translationParameter φ (Ψ n (e n)).val) atTop (𝓝 0) := by
  have hea : Tendsto (fun n => (e n).val.val discZero) atTop (𝓝 discZero) :=
    (continuous_discAut_eval discZero).continuousAt.tendsto.comp he
  have hm := locallyUniform_tendsto_moving_point G id hlim _ discZero hea continuousAt_id
  have hb := locallyUniform_tendsto_moving_point G id hlim (fun _ => discZero)
    discZero tendsto_const_nhds continuousAt_id
  have hφD : Continuous (fun x : unitDisc => φ (x : ℂ)) :=
    hφ.comp_continuous continuous_subtype_val (fun x => x.property)
  have hd : Tendsto (fun n => φ (G n ((e n).val.val discZero) : ℂ) -
      φ (G n discZero : ℂ)) atTop (𝓝 (0 : ℂ)) := by
    simpa only [sub_self, Function.comp_def, id_eq] using
      ((hφD.tendsto discZero).comp hm).sub ((hφD.tendsto discZero).comp hb)
  have hp (n : ℕ) :
      (φ (G n ((e n).val.val discZero) : ℂ) - φ (G n discZero : ℂ)).re =
        translationParameter φ (Ψ n (e n)).val := by
    rw [hΨ, translationParameter_spec φ (Ψ n (e n)).val
      (htrans (Ψ n (e n)).val (Ψ n (e n)).property)]
    simp
  simpa only [Function.comp_def, hp, Complex.zero_re] using
    (Complex.continuous_re.tendsto (0 : ℂ)).comp hd

end MCWDClassification
