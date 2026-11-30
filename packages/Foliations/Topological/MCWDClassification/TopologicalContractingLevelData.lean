module
public import MCWDClassification.ContractingLeafMaximality
public import MCWDClassification.HarmonicProngedFoliations
public import MCWDClassification.TopologicalFoliationRefinement
public import MCWDClassification.NormalizedContractingFoliations
/-! # Canonical harmonic leaves and their contracting distance classes

Source: source/MCWD.pdf, Sections 4 and 5. The existing covering-potential
construction is recorded together with its level coordinate and exact
distance equivalence. Uniqueness uses the same topological refinement proof.
The coordinate data identifies the unchanged leaves in later statements;
it is not an additional hypothesis on the system.
-/
@[expose] public section
open Set Function Filter AreaDeficit.Surfaces
open scoped Topology Manifold
noncomputable section
namespace MCWDClassification
theorem topological_contracting_foliations_with_level_data_of_limit_data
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
    ∃ (u : (k : ℕ) → C(F.U k, ℝ)) (C : (k : ℕ) → TopologicalSingularFoliation (F.U k)),
      (∀ k a, (C k).leaf a = levelComponent (u k : F.U k → ℝ) a) ∧
      (∀ k x y, u k x = u k y ↔
        Tendsto (fun n => (F.shift k).orbitDistance n x y) atTop (𝓝 0)) ∧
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
  obtain ⟨φ, hφhol, hφinj, hφmap, hφtrans, hφfull⟩ :=
    exists_full_holomorphic_translation_coordinate H Ω hconj
  let cG (n : ℕ) : C(unitDisc, unitDisc) := ⟨G n, (hGhol n).continuous⟩
  have hex (n : ℕ) : ∃ u : C(F.U n, ℝ),
      (∀ x, u ((L.cover n).projection x) = (φ (G n x)).im) ∧
      RiemannDynamics.MHarmonicOn u univ :=
    exists_harmonic_translation_coordinate (L.cover n) H φ (cG n)
      hφhol (hGhol n) (Ψ n) (hG n) hφtrans
  choose u hu hh using hex
  let hmodels (n : ℕ) :=
    exists_local_holomorphic_level_model_germs (L.cover n) (φ ∘ G n)
      (hφhol.comp (hGhol n)) (coordinate_comp_nonconstant φ hφinj (G n) (hGn n))
      (u n) (hu n)
  let C : (k : ℕ) → TopologicalSingularFoliation (F.U k) := fun k =>
    topologicalLevelComponentFoliation (u k) (hmodels k)
  have hr := descended_coordinate_recursion F z L φ G (fun n => u n) hu hrec
  have hl (n : ℕ) (a b : unitDisc) :
      u n ((L.cover n).projection a) = u n ((L.cover n).projection b) ↔
        ∃ γ : H, γ.val.val (G n a) = G n b := by
    rw [hu, hu]
    exact imaginary_eq_iff_translation_orbit H φ hφinj hφtrans hφfull (G n a) (G n b)
  have hlevels (k : ℕ) := L.level_eq_iff_shifted_orbitDistance_tendsto_zero
    G hlim H hgroups (fun n => u n) hl k
  refine ⟨u, C, (fun _ _ => rfl), hlevels,
    fun k => topologicalLevelComponentFoliation_isHarmonic (u k) (hmodels k),
    ?_, ?_⟩
  · intro k a
    change MapsTo (F.map k) (levelComponent (u k : F.U k → ℝ) a)
      (levelComponent (u (k + 1) : F.U (k + 1) → ℝ) (F.map k a))
    exact system_mapsTo_levelComponent F (fun n => u n) hr k a
  · intro k
    refine ⟨?_, ?_⟩
    · intro a x y hx hy
      apply (hlevels k x y).mp
      exact (levelComponent_subset (u k : F.U k → ℝ) a hx).trans
        (levelComponent_subset (u k : F.U k → ℝ) a hy).symm
    · intro D hD
      let : LocallyPathConnectedSpace (F.U k) := ChartedSpace.locallyPathConnectedSpace ℂ (F.U k)
      apply D.leaf_eq_of_refinement (C k)
      intro a
      change D.leaf a ⊆ levelComponent (u k : F.U k → ℝ) a
      exact (connected_contracting_iff_subset_levelComponent (F.shift k) (u k)
        (hlevels k) (D.leaf a) (D.path_connected a).isConnected.isPreconnected
        (D.point_mem a)).mp (fun x hx y hy => hD a x y hx hy)

theorem exists_topological_contracting_foliations_with_level_data
    (F : HyperbolicSystem) (hnc : ¬ F.InfinitesimallyContracting)
    (hthin : F.EssentiallyThin) :
    ∃ (u : (k : ℕ) → C(F.U k, ℝ)) (C : (k : ℕ) → TopologicalSingularFoliation (F.U k)),
      (∀ k a, (C k).leaf a = levelComponent (u k : F.U k → ℝ) a) ∧
      (∀ k x y, u k x = u k y ↔
        Tendsto (fun n => (F.shift k).orbitDistance n x y) atTop (𝓝 0)) ∧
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
  exact topological_contracting_foliations_with_level_data_of_limit_data F z L H Ω hconj hg G
    (fun n => (hG n).1) (fun n => (hG n).2.2.1)
    (fun n => (hG n).2.2.2.1) Ψ hΨ
    (fun n x => congrFun (hG n).2.2.2.2 x)


/-- The canonical contracting foliation can be identified with any coordinate
family having exactly the same contracting equivalence classes. -/
theorem exists_topological_contracting_foliations_for_distance_levels
    (F : HyperbolicSystem) (hnc : ¬ F.InfinitesimallyContracting)
    (hthin : F.EssentiallyThin) (u : (k : ℕ) → F.U k → ℝ)
    (hdist : ∀ k x y, u k x = u k y ↔
      Tendsto (fun n => (F.shift k).orbitDistance n x y) atTop (𝓝 0)) :
    ∃ C : (k : ℕ) → TopologicalSingularFoliation (F.U k),
      (∀ k a, (C k).leaf a = levelComponent (u k) a) ∧
      (∀ k, (C k).IsHarmonic) ∧
      ∀ k a, MapsTo (F.map k) ((C k).leaf a)
        ((C (k + 1)).leaf (F.map k a)) := by
  obtain ⟨v, C, hleaf, hdv, hH, hmap, _hu⟩ :=
    exists_topological_contracting_foliations_with_level_data F hnc hthin
  refine ⟨C, ?_, hH, hmap⟩
  intro k a
  exact (hleaf k a).trans
    (levelComponent_eq_of_same_levels (v k) (u k)
      (fun x y => (hdv k x y).trans (hdist k x y).symm) a)

end MCWDClassification
