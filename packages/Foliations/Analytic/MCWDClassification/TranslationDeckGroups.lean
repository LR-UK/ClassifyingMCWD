module
public import MCWDClassification.TranslationSubgroups
public import MCWDClassification.DeckTopology
public import MCWDClassification.PreferredLiftData

@[expose] public section
open Set Function Topology
open scoped Manifold
noncomputable section
namespace MCWDClassification
open AreaDeficit.Surfaces

/-- The ambient-subgroup version of the discrete translation argument. -/
theorem discrete_subgroup_isCyclic_of_le_translation_group
    (H : ClosedSubgroup DiscAut) (Ω : Set ℂ)
    (hH : ConformallyConjugateToTranslations H Ω)
    (K : Subgroup DiscAut) [DiscreteTopology K] (hKH : K ≤ H.toSubgroup) :
    IsCyclic K := by
  let e : K.subgroupOf H.toSubgroup ≃* K := Subgroup.subgroupOfEquivOfLe hKH
  have hc : Continuous e :=
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  let : DiscreteTopology (K.subgroupOf H.toSubgroup) :=
    DiscreteTopology.of_continuous_injective hc e.injective
  let : IsCyclic (K.subgroupOf H.toSubgroup) :=
    discrete_translation_subgroup_isCyclic H Ω hH (K.subgroupOf H.toSubgroup)
  exact isCyclic_of_surjective e.toMonoidHom e.surjective

/-- Applied to the actual deck group: discreteness is proved from the covering,
not supplied as an extra assumption. This is the group step at line 796. -/
theorem discDeckGroup_isCyclic_of_le_translation_group
    {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    [IsManifold 𝓘(ℂ) 1 M] (p : DiscCover M)
    (H : ClosedSubgroup DiscAut) (Ω : Set ℂ)
    (hH : ConformallyConjugateToTranslations H Ω)
    (hKH : discDeckGroup p ≤ H.toSubgroup) : IsCyclic (discDeckGroup p) := by
  let : DiscreteTopology (discDeckGroup p) := discDeckGroup_discrete p
  exact discrete_subgroup_isCyclic_of_le_translation_group H Ω hH (discDeckGroup p) hKH

/-- A homomorphism equal to inclusion on underlying automorphisms supplies
precisely the subgroup inclusion used in the preceding argument. -/
theorem subgroup_le_of_identity_hom (K : Subgroup DiscAut) (H : ClosedSubgroup DiscAut)
    (Ψ : K →* H) (hΨ : ∀ γ : K, (Ψ γ).val = γ.val) : K ≤ H.toSubgroup := by
  intro γ hγ
  have h := (Ψ ⟨γ, hγ⟩).property
  rw [hΨ ⟨γ, hγ⟩] at h
  exact h

/-- Apply the eventual identity conclusion of Lemma 4.3 to the preferred
lift. The limit-group and identity hypotheses are explicit intermediate inputs;
this does not assert or bypass the unfinished Lemma 4.3. -/
theorem eventually_discDeckGroup_isCyclic_of_identity_homs
    (F : HyperbolicSystem) (z : F.U 0) (L : PreferredDiscLift F z)
    (H : ClosedSubgroup DiscAut) (Ω : Set ℂ)
    (hH : ConformallyConjugateToTranslations H Ω)
    (Ψ : ∀ n, discDeckGroup (L.cover n) →* H)
    (hΨ : ∃ N : ℕ, ∀ n ≥ N, ∀ γ : discDeckGroup (L.cover n), (Ψ n γ).val = γ.val) :
    ∃ N : ℕ, ∀ n ≥ N, IsCyclic (discDeckGroup (L.cover n)) := by
  obtain ⟨N, hN⟩ := hΨ
  refine ⟨N, fun n hn => ?_⟩
  exact discDeckGroup_isCyclic_of_le_translation_group (L.cover n) H Ω hH
    (subgroup_le_of_identity_hom (discDeckGroup (L.cover n)) H (Ψ n) (hN n hn))

end MCWDClassification
