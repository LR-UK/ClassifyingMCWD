module
public import MCWDClassification.EventuallyIsometricPhaseUniqueness
public import MCWDClassification.PhaseProngedFoliations
public import MCWDClassification.TopologicalFoliationRefinement
/-! # Topological uniqueness of the transverse phase foliation

Source: source/MCWD.pdf, singular-foliation preliminaries and the uniqueness
argument after the dynamical properties theorem. The existing constructed
leaves and distance classification are retained; competing foliations
need not have harmonic local potentials.
-/
@[expose] public section
open Set Function Filter AreaDeficit.Surfaces
open scoped Topology Manifold
noncomputable section
namespace MCWDClassification.PreferredDiscLift

theorem eventuallyIsometric_topological_foliation_eq_of_phase
    {F : HyperbolicSystem} {z : F.U 0} (P : PreferredDiscLift F z)
    (G : ℕ → unitDisc → unitDisc) (φ : unitDisc → ℂ)
    (hrec : ∀ n a, G n a = G (n + 1) (P.map n a))
    (htrans : ∀ n, ∀ γ : discDeckGroup (P.cover n), ∃ r : ℝ, ∀ a,
      (φ (G n (γ.val.val a))).re = (φ (G n a)).re + r)
    (L : ∀ n, SingularAnalyticFoliation (F.U n))
    (hL : ∀ n a, (L n).leaf ((P.cover n).projection a) =
      (P.cover n).projection '' levelComponent (fun b => (φ (G n b)).re) a)
    (hiso : ∀ x y : F.U 0, ¬ F.EventuallyCoincident x y →
      (∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, F.orbitDistance n x y = c) →
      ∀ᶠ n in atTop, F.orbit y n ∈ (L n).leaf (F.orbit x n))
    (t : ℝ) (v : C(F.U 0, ℂ))
    (hv : ∀ a, v ((P.cover 0).projection a) = translationExp t ((φ (G 0 a)).re : ℂ))
    (hmodels : ∀ a, ∃ (V : Set (F.U 0)) (r : F.U 0 → ℂ), IsOpen V ∧ a ∈ V ∧
      MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) r V ∧
      (∀ x ∈ V, ¬ ∃ c : ℂ, r =ᶠ[𝓝 x] (fun _ => c)) ∧
      ∀ x ∈ V, ∀ y ∈ V, v x = v y ↔ (r x).im = (r y).im) :
    ∀ E : TopologicalSingularFoliation (F.U 0),
      (∃ cutoff : ℕ, ∀ a x, x ∈ E.leaf a → ∀ y, y ∈ E.leaf a →
        F.orbit x cutoff ≠ F.orbit y cutoff →
        ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ n ≥ N, F.orbitDistance n x y = c) →
      ∀ a, E.leaf a = (L 0).leaf a := by
  have hLconst : ∀ a y, y ∈ (L 0).leaf a → v y = v a := by
    intro a y hy
    obtain ⟨b, rfl⟩ := (P.cover 0).surjective a
    rw [hL 0 b] at hy
    obtain ⟨c, hc, rfl⟩ := hy
    rw [hv c, hv b]
    exact congrArg (fun r : ℝ => translationExp t (r : ℂ))
      (levelComponent_subset (fun b => (φ (G 0 b)).re) b hc)
  have hLcomp := analytic_foliation_eq_fibre_components_of_constancy (L 0) v hmodels hLconst
  intro E hE
  obtain ⟨cutoff, hcut⟩ := hE
  have hEconst : ∀ a y, y ∈ E.leaf a → v y = v a := by
    intro a y hy
    obtain ⟨S, hS, hlevels⟩ :=
      P.countable_levels_of_eventually_same_transverse_leaf G φ hrec htrans L hL a
    have hmem : ∀ b ∈ E.leaf a,
        v b ∈ (fun r : ℝ => translationExp t (r : ℂ)) '' S := by
      intro b hb
      obtain ⟨c, rfl⟩ := (P.cover 0).surjective b
      have hmeet : ∃ n, F.orbit ((P.cover 0).projection c) n ∈ (L n).leaf (F.orbit a n) := by
        by_cases hco : F.EventuallyCoincident a ((P.cover 0).projection c)
        · obtain ⟨n, heq⟩ := hco
          refine ⟨n, ?_⟩
          rw [← heq]
          exact (L n).point_mem _
        · have hcutne : F.orbit a cutoff ≠ F.orbit ((P.cover 0).projection c) cutoff :=
            fun heq => hco ⟨cutoff, heq⟩
          obtain ⟨d, hd, N, hN⟩ := hcut a a (E.point_mem a) _ hb hcutne
          exact (hiso _ _ hco ⟨d, hd, eventually_atTop.mpr ⟨N, hN⟩⟩).exists
      obtain ⟨n, hn⟩ := hmeet
      exact ⟨(φ (G 0 c)).re, hlevels n c hn, (hv c).symm⟩
    have hcount : (v '' E.leaf a).Countable :=
      (hS.image (fun r : ℝ => translationExp t (r : ℂ))).mono (by
        rintro w ⟨b, hb, rfl⟩
        exact hmem b hb)
    exact metric_eq_on_preconnected_of_countable_image v (E.leaf a)
      (E.path_connected a).isConnected.isPreconnected v.continuous.continuousOn hcount hy (E.point_mem a)
  have hsub (a : F.U 0) : E.leaf a ⊆ levelComponent (v : F.U 0 → ℂ) a :=
    (E.path_connected a).isConnected.isPreconnected.subset_connectedComponentIn
      (E.point_mem a) (fun y hy => hEconst a y hy)
  let : LocallyPathConnectedSpace (F.U 0) := ChartedSpace.locallyPathConnectedSpace ℂ (F.U 0)
  have hEcomp := E.leaf_eq_of_refinement
    (topologicalFibreComponentFoliation (v : F.U 0 → ℂ) hmodels) hsub
  intro a
  exact (hEcomp a).trans (hLcomp a).symm

end MCWDClassification.PreferredDiscLift
