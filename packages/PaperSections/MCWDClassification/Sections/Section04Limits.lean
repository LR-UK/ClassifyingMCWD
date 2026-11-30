module
public import MCWDClassification.PreferredLimitClassification
public import MCWDClassification.ContractingSystems

@[expose] public section
open Set Function Filter AreaDeficit.Surfaces
open scoped Topology Manifold
noncomputable section
namespace MCWDClassification

/--Source: source/MCWD.pdf.                   
                                                                         -/
theorem lemma_4_1 (F : HyperbolicSystem) (z : F.U 0) (L : PreferredDiscLift F z) :
    ∃ G : ℕ → unitDisc → unitDisc,
      (∀ k, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (G k) ∧ G k discZero = discZero ∧
        TendstoLocallyUniformly (fun n => liftedDiscIterate L.map k n) (G k) atTop ∧
        G k = G (k + 1) ∘ L.map k) ∧
      (F.InfinitesimallyEventuallyIsometric ↔ ∀ᶠ k in atTop, G k = id) ∧
      (L.toSystem.InfinitesimallyEventuallyIsometric ↔ ∀ᶠ k in atTop, G k = id) ∧
      (F.InfinitesimallySemiContracting ↔
        TendstoLocallyUniformly G id atTop ∧ ∀ k, G k ≠ id) ∧
      (L.toSystem.InfinitesimallySemiContracting ↔
        TendstoLocallyUniformly G id atTop ∧ ∀ k, G k ≠ id) ∧
      (F.InfinitesimallyContracting ↔ ∀ k u, G k u = discZero) ∧
      (L.toSystem.InfinitesimallyContracting ↔ ∀ k u, G k u = discZero) ∧
      (F.InfinitesimallyContracting → F.GloballyContracting ∧ L.toSystem.GloballyContracting) := by
  obtain ⟨G, hG⟩ := L.exists_disc_limit_sequence
  have hlim := fun k => (hG k).2.2.1
  have hcompat := fun k => (hG k).2.2.2
  have hi := L.infinitesimallyEventuallyIsometric_iff_eventually_limit_id G hlim hcompat
  have hs := L.infinitesimallySemiContracting_iff_limits G hlim hcompat
  have hc := L.infinitesimallyContracting_iff_limits_zero G hlim
  exact ⟨G, hG, hi, L.infinitesimallyEventuallyIsometric_iff.trans hi,
    hs, L.infinitesimallySemiContracting_iff.trans hs,
    hc, L.infinitesimallyContracting_iff.trans hc,
    L.globallyContracting_pair⟩

end MCWDClassification

