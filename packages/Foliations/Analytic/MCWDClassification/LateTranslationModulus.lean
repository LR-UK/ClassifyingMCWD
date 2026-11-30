module
public import MCWDClassification.EventualConformalAnnuli
public import MCWDClassification.CyclicStripModulusDivergence
public import MCWDClassification.VanishingRadiusSmallDeckTail

@[expose] public section
open Set Function Filter
open scoped Topology ENNReal
noncomputable section
namespace MCWDClassification

/-- Actual late surfaces in the strip alternative admit conformal annulus
coordinates with round moduli tending to infinity. Near-identity deck maps
are obtained from the vanishing injectivity radii, not assumed. -/
theorem late_strip_annuli_moduli_tendsto_atTop
    (F : HyperbolicSystem) (z : F.U 0) (L : PreferredDiscLift F z)
    (H : ClosedSubgroup DiscAut) (height : ℝ) (hh : 0 < height)
    (hH : ConformallyConjugateToTranslations H (translationStrip height))
    (Ψ : ∀ n, discDeckGroup (L.cover n) →* H)
    (hΨ : ∃ N : ℕ, ∀ n ≥ N, ∀ γ : discDeckGroup (L.cover n), (Ψ n γ).val = γ.val)
    (hr : Tendsto (fun n => F.orbitInjectivityRadius n z) atTop (𝓝 0)) :
    ∃ (N : ℕ) (r : ℕ → ℝ),
      (∀ n, 0 < r n ∧ r n < 1 ∧ HasConformalRoundAnnulusModel (F.U (n + N)) (r n)) ∧
      Tendsto (fun n => roundAnnulusModulus (r n) 1) atTop atTop := by
  obtain ⟨A, hA⟩ := hΨ
  obtain ⟨S, γ, hne, hγ⟩ := L.exists_small_deck_tail_of_radius_tendsto_zero hr
  let p (n : ℕ) := L.cover ((n + A) + S)
  have hsub (n : ℕ) : discDeckGroup (p n) ≤ H.toSubgroup :=
    subgroup_le_of_identity_hom (discDeckGroup (p n)) H (Ψ ((n + A) + S))
      (hA _ (by omega))
  let : ∀ n, IsCyclic (discDeckGroup (p n)) := fun n =>
    discDeckGroup_isCyclic_of_le_translation_group (p n) H (translationStrip height) hH (hsub n)
  let : ∀ n, Nontrivial (discDeckGroup (p n)) := fun n => ⟨⟨γ (n + A), 1, hne (n + A)⟩⟩
  have hγtail : Tendsto (fun n => (γ (n + A)).val) atTop (𝓝 1) :=
    hγ.comp (tendsto_add_atTop_nat A)
  obtain ⟨r, e, he, hmod⟩ := cyclic_strip_annuli_moduli_tendsto_atTop
    p H height hh hH hsub (fun n => γ (n + A)) hγtail (Eventually.of_forall (fun n => hne (n + A)))
  refine ⟨A + S, r, ?_, hmod⟩
  intro n
  obtain ⟨hr0, hr1, hes, het, hehol, heinv⟩ := he n
  have hm : HasConformalRoundAnnulusModel (F.U ((n + A) + S)) (r n) :=
    ⟨e n, hes, het, hehol, heinv⟩
  exact ⟨hr0, hr1, (Nat.add_assoc n A S) ▸ hm⟩

/-- The half-plane alternative gives punctured discs at every late time. -/
theorem late_halfPlane_conformal_puncturedDiscs
    (F : HyperbolicSystem) (z : F.U 0) (L : PreferredDiscLift F z)
    (H : ClosedSubgroup DiscAut)
    (hH : ConformallyConjugateToTranslations H translationHalfPlane)
    (Ψ : ∀ n, discDeckGroup (L.cover n) →* H)
    (hΨ : ∃ N : ℕ, ∀ n ≥ N, ∀ γ : discDeckGroup (L.cover n), (Ψ n γ).val = γ.val)
    (hr : Tendsto (fun n => F.orbitInjectivityRadius n z) atTop (𝓝 0)) :
    ∃ N : ℕ, ∀ n, HasConformalRoundAnnulusModel (F.U (n + N)) 0 := by
  obtain ⟨A, hA⟩ := hΨ
  obtain ⟨B, hB⟩ := eventually_atTop.mp
    (F.eventually_not_simplyConnected_of_radius_tendsto_zero z hr)
  refine ⟨max A B, fun n => ?_⟩
  let p := L.cover (n + max A B)
  have hsub : discDeckGroup p ≤ H.toSubgroup :=
    subgroup_le_of_identity_hom (discDeckGroup p) H (Ψ (n + max A B)) (hA _ (by omega))
  let : IsCyclic (discDeckGroup p) :=
    discDeckGroup_isCyclic_of_le_translation_group p H translationHalfPlane hH hsub
  let : Nontrivial (discDeckGroup p) :=
    discDeckGroup_nontrivial_of_not_simplyConnected p (hB _ (by omega))
  exact cyclic_halfPlane_conformal_puncturedDisc p H hH hsub
end MCWDClassification
