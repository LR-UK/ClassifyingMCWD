module
public import MCWDClassification.EventuallyIsometricPhaseUniqueness
public import MCWDClassification.ThinEventuallyIsometricDynamics
public import MCWDClassification.ConformalAnnulusModels

@[expose] public section
open Set Function Filter AreaDeficit.Surfaces
open scoped Topology Manifold ENNReal
noncomputable section
namespace MCWDClassification.HyperbolicSystem

/-- The unique eventually-isometric dynamical foliation of Theorem 1.8.
The late preferred lifts are the identity, giving local injectivity on the
late orbit leaves as specified by the author. Their cyclic covering period
records those leaves by a transverse phase. Theorem 4.6's distance criterion
and analytic plaque uniqueness identify every competing analytic foliation. -/
theorem exists_unique_dynamical_eventuallyIsometricFoliation_of_thin
    (F : HyperbolicSystem) (hthin : F.EssentiallyThin)
    (hF : F.InfinitesimallyEventuallyIsometric) :
    ∃ K : ∀ n, SingularAnalyticFoliation (F.U n),
      F.IsEventuallyIsometricFoliation (K 0) ∧
      (∀ n a, MapsTo (F.map n) ((K n).leaf a) ((K (n + 1)).leaf (F.map n a))) ∧
      F.IsDynamicalFoliation (K 0) ∧
      ∀ E : SingularAnalyticFoliation (F.U 0), F.IsEventuallyIsometricFoliation E →
        ∀ a, E.leaf a = (K 0).leaf a := by
  classical
  let z : F.U 0 := Classical.choice inferInstance
  obtain ⟨P⟩ := nonempty_preferredDiscLift F z
  have hnc : ¬ F.InfinitesimallyContracting := by
    intro hc
    obtain ⟨N, hN⟩ := hF
    have hs : Summable (fun n => 1 - F.distortion n z) := by
      apply summable_of_ne_finset_zero (s := Finset.range N)
      intro n hn
      rw [hN n (by simpa only [Finset.mem_range, not_lt] using hn) z, sub_self]
    exact ((not_summable_iff_tendsto_nat_atTop_of_nonneg
      (fun n => F.distortion_defect_nonneg n z)).mpr (hc z)) hs
  obtain ⟨G, H, ψ, Ψ, hG, ht, hg, hfree, hψ, hΨ, hradius, hthick, hrest⟩ :=
    P.exists_limit_group_geometry hnc
  have hnd : ¬ DiscreteTopology H := fun hd => (hthick.mp hd) hthin
  have hcomm := P.limit_commute_of_essentiallyThin hnc hthin H hg
  have hfix : ∀ e : H, e ≠ 1 → ∀ a : unitDisc, e.val.val a ≠ a :=
    fun e he a => P.limit_deck_fixed_point_free H hg e.val e.property
      (fun h => he (Subtype.ext h)) a
  have hconj := commuting_nondiscrete_free_group_translation_classification H hfix hcomm hnd
  obtain ⟨Ω, hΩ⟩ : ∃ Ω, ConformallyConjugateToTranslations H Ω := by
    rcases hconj with hh | ⟨height, _, hh⟩
    · exact ⟨translationHalfPlane, hh⟩
    · exact ⟨translationStrip height, hh⟩
  obtain ⟨φ, C, L, hφ, hi, htrans, hfull, hC, hL, hclass⟩ :=
    P.exists_identified_leaf_distance_classification_of_commute G
      (fun n => (hG n).1) ht (fun n => (hG n).2.2.2.1)
      (fun n a => congrFun (hG n).2.2.2.2 a) H hg Ψ hΨ
      (fun n => (hG n).2.2.1) hfix hcomm hnd
  have hid := (P.infinitesimallyEventuallyIsometric_iff_eventually_limit_id G
    (fun n => (hG n).2.2.2.1) (fun n => (hG n).2.2.2.2)).mp hF
  have hsub := P.eventually_deckGroup_le_of_eventuallyIsometric G
    (fun n => (hG n).2.2.2.1) (fun n => (hG n).2.2.2.2) H Ψ hΨ hF
  have hr := F.radius_tendsto_zero_of_thin_noncontracting hthin hnc z
  have hnot := F.eventually_not_simplyConnected_of_radius_tendsto_zero z hr
  obtain ⟨N, hidN, hsubN, hnotN⟩ := (hid.and (hsub.and hnot)).exists
  let : IsCyclic (discDeckGroup (P.cover N)) :=
    discDeckGroup_isCyclic_of_le_translation_group (P.cover N) H Ω hΩ hsubN
  let : Nontrivial (discDeckGroup (P.cover N)) :=
    discDeckGroup_nontrivial_of_not_simplyConnected (P.cover N) hnotN
  have hproj (a : unitDisc) :
      (P.cover N).projection (G 0 a) = F.orbit ((P.cover 0).projection a) N := by
    have hi := limit_map_lifted_iterate_identity P.map G
      (fun n b => congrFun (hG n).2.2.2.2 b) 0 N a
    have heq : G 0 a = liftedDiscIterate P.map 0 N a := by
      simpa only [Nat.zero_add, hidN, id_eq] using hi.symm
    rw [heq]
    exact P.lifted_orbit_projects N a
  have htransN (γ : discDeckGroup (P.cover N)) : ∃ r : ℝ, ∀ a,
      φ (γ.val.val a) = φ a + (r : ℂ) :=
    htrans ⟨γ.val, hsubN γ.property⟩
  obtain ⟨t, v, htpos, hv, hmodels⟩ := P.exists_phase_of_stabilised_lift N φ (G 0) hi
    (hφ.comp (hG 0).1) (coordinate_comp_nonconstant φ hi (G 0) (hG 0).2.2.1)
    htransN hproj
  have hreal (n : ℕ) (γ : discDeckGroup (P.cover n)) :
      ∃ r : ℝ, ∀ a, (φ (G n (γ.val.val a))).re = (φ (G n a)).re + r := by
    obtain ⟨r, hr⟩ := htrans (Ψ n γ)
    refine ⟨r, fun a => ?_⟩
    rw [hΨ n γ a, hr]
    simp
  have hiso : ∀ x y : F.U 0, ¬ F.EventuallyCoincident x y →
      (∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, F.orbitDistance n x y = c) →
      ∀ᶠ n in atTop, F.orbit y n ∈ (L n).leaf (F.orbit x n) := by
    intro x y hne hc
    exact ((hclass x y (fun n he => hne ⟨n, he⟩)).2.1 hF).mp hc
  have huniq := P.eventuallyIsometric_foliation_eq_of_phase G φ
    (fun n a => congrFun (hG n).2.2.2.2 a) hreal L hL hiso t v hv hmodels
  obtain ⟨K, hK, hstepK, hdynK⟩ := F.exists_dynamical_eventuallyIsometricFoliation_of_thin hthin hF
  refine ⟨K, hK, hstepK, hdynK, ?_⟩
  intro E hE a
  exact (huniq E hE a).trans (huniq (K 0) hK a).symm

end MCWDClassification.HyperbolicSystem
