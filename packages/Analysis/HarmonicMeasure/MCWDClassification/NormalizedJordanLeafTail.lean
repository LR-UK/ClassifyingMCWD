module
public import MCWDClassification.NormalizedLeafCompactness

@[expose] public section
open Set Function Filter AreaDeficit.Surfaces
open scoped Topology Manifold
noncomputable section
namespace MCWDClassification.PreferredDiscLift

/-- The Jordan target leaves from the annulus construction agree with
those of the normalized harmonic sequence. The agreement is uniform over
the forward images of a fixed compact set; properness is not needed for
this target-leaf statement. -/
theorem eventually_isJordanCurve_normalized_orbit_leaf
    {F : HyperbolicSystem} {z : F.U 0} (P : PreferredDiscLift F z)
    (hF : ¬ F.InfinitesimallyContracting) (hthin : F.EssentiallyThin)
    (J : ℕ → unitDisc → unitDisc) (B : ClosedSubgroup DiscAut)
    (hJ : ∀ n, TendstoLocallyUniformly (fun k => liftedDiscIterate P.map n k) (J n) atTop)
    (hB : EventuallyGeometricallyConverges
      (fun n => (discDeckGroup (P.cover n) : Set DiscAut)) (B : Set DiscAut))
    (u : ∀ n, C(F.U n, ℝ))
    (hu : ∀ n a b, u n ((P.cover n).projection a) = u n ((P.cover n).projection b) ↔
      ∃ γ : B, γ.val.val (J n a) = J n b)

    (K : Set (F.U 0)) (hK : IsCompact K) :
    ∀ᶠ n in atTop, ∀ x ∈ K,
      TauCeti.IsJordanCurve (levelComponent (u n) (F.orbit x n)) := by
  obtain ⟨G, A, φ, D, v, hG, hA, _, hφi, hφt, hφf, _, _, _, hv, hj⟩ :=
    P.exists_eventually_jordan_orbit_coordinates hF hthin
  obtain ⟨e, E, he, hmaps, hgroups⟩ :=
    P.exists_limit_maps_and_groups_comparison P G J
      (fun k b => (hG k).tendstoLocallyUniformlyOn.tendsto_at (mem_univ b))
      (fun k b => (hJ k).tendstoLocallyUniformlyOn.tendsto_at (mem_univ b)) A B hA hB
  have hlevels (n : ℕ) (x y : F.U n) : v n x = v n y ↔ u n x = u n y := by
    obtain ⟨b, rfl⟩ := (P.cover n).surjective x
    obtain ⟨c, rfl⟩ := (P.cover n).surjective y
    have hpb : (P.cover n).projection ((e n).val b) = (P.cover n).projection b :=
      congrFun (he n) b
    have hpc : (P.cover n).projection ((e n).val c) = (P.cover n).projection c :=
      congrFun (he n) c
    have horb := disc_orbit_relation_conjugacy A B E hgroups (G n b) (G n c)
    simp only [hmaps n] at horb
    have hnorm := hu n ((e n).val b) ((e n).val c)
    rw [hpb, hpc] at hnorm
    rw [hv n b, hv n c]
    exact (imaginary_eq_iff_translation_orbit A φ hφi hφt hφf (G n b) (G n c)).trans
      (horb.trans hnorm.symm)
  filter_upwards [hj K hK] with n hn
  intro x hx
  obtain ⟨hl, hJordan, _⟩ := hn x hx
  rw [← levelComponent_eq_of_same_levels (v n) (u n) (hlevels n), ← hl]
  exact hJordan

end MCWDClassification.PreferredDiscLift
