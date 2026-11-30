module
public import MCWDClassification.AnalyticFoliationRefinementRigidity
public import MCWDClassification.ContractingLeafMaximality

@[expose] public section
open Set Function Filter AreaDeficit.Surfaces
open scoped Topology Manifold
noncomputable section
namespace MCWDClassification

/-- The actual covering potentials give uniqueness among all analytic
contracting foliations, at every time, for the same dynamical sequence. -/
theorem unique_contracting_foliations_of_limit_data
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
    ∃ C : ∀ k, SingularAnalyticFoliation (F.U k),
      (∀ k a, MapsTo (F.map k) ((C k).leaf a)
        ((C (k + 1)).leaf (F.map k a))) ∧
      ∀ k, (F.shift k).IsContractingFoliation (C k) ∧
        ∀ D : SingularAnalyticFoliation (F.U k),
          (F.shift k).IsContractingFoliation D → ∀ a, D.leaf a = (C k).leaf a := by
  obtain ⟨φ, hφhol, hφinj, hφmap, hφtrans, hφfull⟩ :=
    exists_full_holomorphic_translation_coordinate H Ω hconj
  let cG (n : ℕ) : C(unitDisc, unitDisc) := ⟨G n, (hGhol n).continuous⟩
  have hex (n : ℕ) : ∃ (u : C(F.U n, ℝ)) (C : SingularAnalyticFoliation (F.U n)),
      (∀ x, u ((L.cover n).projection x) = (φ (G n x)).im) ∧
      RiemannDynamics.MHarmonicOn u univ ∧
      ∀ x, C.leaf x = levelComponent (u : F.U n → ℝ) x :=
    exists_harmonic_translation_coordinate_foliation (L.cover n) H φ (cG n)
      hφhol hφinj (hGhol n) (hGn n) (Ψ n) (hG n) hφtrans
  choose u C hu hh hC using hex
  have hr := descended_coordinate_recursion F z L φ G (fun n => u n) hu hrec
  have hl (n : ℕ) (a b : unitDisc) :
      u n ((L.cover n).projection a) = u n ((L.cover n).projection b) ↔
        ∃ γ : H, γ.val.val (G n a) = G n b := by
    rw [hu, hu]
    exact imaginary_eq_iff_translation_orbit H φ hφinj hφtrans hφfull (G n a) (G n b)
  have hcontract := L.level_foliations_contract_at_every_time G hlim H hgroups
    (fun n => u n) hl C hC
  refine ⟨C, ?_, fun k => ⟨hcontract k, ?_⟩⟩
  · intro k a
    rw [hC k a, hC (k + 1) (F.map k a)]
    exact system_mapsTo_levelComponent F (fun n => u n) hr k a
  · intro D hD a
    rw [hC k a]
    apply analytic_foliation_eq_levelComponents D (u k)
      (exists_local_holomorphic_level_model_germs (L.cover k) (φ ∘ G k)
        (hφhol.comp (hGhol k)) (coordinate_comp_nonconstant φ hφinj (G k) (hGn k))
        (u k) (hu k))
    exact contracting_foliation_leaf_subset_levelComponent (F.shift k) (u k)
      (L.level_eq_iff_shifted_orbitDistance_tendsto_zero G hlim H hgroups
        (fun n => u n) hl k) D hD

/-- In the essentially thin, infinitesimally noncontracting case, the
contracting analytic foliation is unique and each map preserves its leaves
in the inclusion sense.
All covering, limit-group and local-potential data are constructed. -/
theorem exists_unique_contracting_foliations
    (F : HyperbolicSystem) (hnc : ¬ F.InfinitesimallyContracting)
    (hthin : F.EssentiallyThin) :
    ∃ C : ∀ k, SingularAnalyticFoliation (F.U k),
      (∀ k a, MapsTo (F.map k) ((C k).leaf a)
        ((C (k + 1)).leaf (F.map k a))) ∧
      ∀ k, (F.shift k).IsContractingFoliation (C k) ∧
        ∀ D : SingularAnalyticFoliation (F.U k),
          (F.shift k).IsContractingFoliation D → ∀ a, D.leaf a = (C k).leaf a := by
  obtain ⟨z, s, hs, hz⟩ := hthin
  obtain ⟨L⟩ := nonempty_preferredDiscLift F z
  obtain ⟨G, H, ψ, Ψ, hG, ht, hg, hfree, hψ, hΨ, hradius, hthick, hrest⟩ :=
    L.exists_limit_group_geometry hnc
  have hthin : F.EssentiallyThin := ⟨z, s, hs, hz⟩
  have hn : ¬ DiscreteTopology H := fun hd => (hthick.mp hd) hthin
  have hmodels := commuting_nondiscrete_free_group_translation_classification H
    (fun e he a => L.limit_deck_fixed_point_free H hg e.val e.property
      (fun h => he (Subtype.ext h)) a)
    (L.limit_commute_of_essentiallyThin hnc hthin H hg) hn
  obtain ⟨Ω, hconj⟩ : ∃ Ω, ConformallyConjugateToTranslations H Ω := by
    rcases hmodels with h | ⟨height, _, h⟩
    · exact ⟨translationHalfPlane, h⟩
    · exact ⟨translationStrip height, h⟩
  exact unique_contracting_foliations_of_limit_data F z L H Ω hconj hg G
    (fun n => (hG n).1) (fun n => (hG n).2.2.1)
    (fun n => (hG n).2.2.2.1) Ψ hΨ
    (fun n x => congrFun (hG n).2.2.2.2 x)

end MCWDClassification
