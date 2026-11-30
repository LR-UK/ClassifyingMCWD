module
public import MCWDClassification.TopologicalContractingLevelData
/-! # Unique contracting foliations among all topological competitors

Source: source/MCWD.pdf, the contracting-foliation construction and the
remark after its dynamical characterisation. The existing limit group,
covering potentials and orbit-distance criterion construct the same level
leaves. Harmonicity is a separate property; uniqueness uses only the
competitor's topological foliation structure and contracting behaviour.
-/
@[expose] public section
open Set Function Filter AreaDeficit.Surfaces
open scoped Topology Manifold
noncomputable section
namespace MCWDClassification

theorem unique_topological_contracting_foliations_of_limit_data
    (F : HyperbolicSystem) (z : F.U 0) (L : PreferredDiscLift F z)
    (H : ClosedSubgroup DiscAut) (Ω : Set ℂ)
    (hconj : ConformallyConjugateToTranslations H Ω)
    (hgroups : EventuallyGeometricallyConverges
      (fun n => (discDeckGroup (L.cover n) : Set DiscAut)) H)
    (G : ℕ → unitDisc → unitDisc)
    (hGhol : ∀ n, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (G n))
    (hGn : ∀ n, ¬ ∃ a : unitDisc, ∀ x, G n x = a)
    (hlim : ∀ k, TendstoLocallyUniformly (fun n => liftedDiscIterate L.map k n) (G k) atTop)
    (Ψ : ∀ n, discDeckGroup (L.cover n) →* H)
    (hG : ∀ n γ x, G n (γ.val.val x) = (Ψ n γ).val.val (G n x))
    (hrec : ∀ n x, G n x = G (n + 1) (L.map n x)) :
    ∃ C : (k : ℕ) → TopologicalSingularFoliation (F.U k),
      (∀ k, (C k).IsHarmonic) ∧
      (∀ k a, MapsTo (F.map k) ((C k).leaf a)
        ((C (k + 1)).leaf (F.map k a))) ∧
      ∀ k,
        (∀ a x y, x ∈ (C k).leaf a → y ∈ (C k).leaf a →
          Tendsto (fun n => (F.shift k).orbitDistance n x y) atTop (𝓝 0)) ∧
        ∀ D : TopologicalSingularFoliation (F.U k),
          (∀ a x y, x ∈ D.leaf a → y ∈ D.leaf a →
            Tendsto (fun n => (F.shift k).orbitDistance n x y) atTop (𝓝 0)) →
          ∀ a, D.leaf a = (C k).leaf a := by

  obtain ⟨_u, C, _hleaf, _hlevels, hH, hstep, hu⟩ :=
    topological_contracting_foliations_with_level_data_of_limit_data
      F z L H Ω hconj hgroups G hGhol hGn hlim Ψ hG hrec
  exact ⟨C, hH, hstep, hu⟩

theorem exists_unique_topological_contracting_foliations
    (F : HyperbolicSystem) (hnc : ¬ F.InfinitesimallyContracting)
    (hthin : F.EssentiallyThin) :
    ∃ C : (k : ℕ) → TopologicalSingularFoliation (F.U k),
      (∀ k, (C k).IsHarmonic) ∧
      (∀ k a, MapsTo (F.map k) ((C k).leaf a)
        ((C (k + 1)).leaf (F.map k a))) ∧
      ∀ k,
        (∀ a x y, x ∈ (C k).leaf a → y ∈ (C k).leaf a →
          Tendsto (fun n => (F.shift k).orbitDistance n x y) atTop (𝓝 0)) ∧
        ∀ D : TopologicalSingularFoliation (F.U k),
          (∀ a x y, x ∈ D.leaf a → y ∈ D.leaf a →
            Tendsto (fun n => (F.shift k).orbitDistance n x y) atTop (𝓝 0)) →
          ∀ a, D.leaf a = (C k).leaf a := by

  obtain ⟨_u, C, _hleaf, _hlevels, hH, hstep, hu⟩ :=
    exists_topological_contracting_foliations_with_level_data F hnc hthin
  exact ⟨C, hH, hstep, hu⟩

end MCWDClassification
