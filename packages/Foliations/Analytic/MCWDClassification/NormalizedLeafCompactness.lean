module
public import MCWDClassification.ThinSystemJordanOrbitCoordinates
public import MCWDClassification.FoliationChoiceIndependence
public import MCWDClassification.NormalizedCoordinateLeafComparison
public import MCWDClassification.ProperSystemLeaves

@[expose] public section
open Set Function Filter AreaDeficit.Surfaces
open scoped Topology Manifold
noncomputable section
namespace MCWDClassification.PreferredDiscLift

/-- Compactness for the normalized harmonic sequence, using only the
orbit-level criterion retained by its construction. The Jordan target leaf
and comparison of the chosen limit data are supplied by proved results. -/
theorem isCompact_initial_normalized_level_leaf
    {F : HyperbolicSystem} {z : F.U 0} (P : PreferredDiscLift F z)
    (hF : ¬ F.InfinitesimallyContracting) (hthin : F.EssentiallyThin)
    (hp : ∀ n, IsProperMap (F.map n))
    (J : ℕ → unitDisc → unitDisc) (B : ClosedSubgroup DiscAut)
    (hJ : ∀ n, TendstoLocallyUniformly (fun k => liftedDiscIterate P.map n k) (J n) atTop)
    (hB : EventuallyGeometricallyConverges
      (fun n => (discDeckGroup (P.cover n) : Set DiscAut)) (B : Set DiscAut))
    (u : ∀ n, C(F.U n, ℝ))
    (hrec : ∀ n x, u n x = u (n + 1) (F.map n x))
    (hu : ∀ n a b, u n ((P.cover n).projection a) = u n ((P.cover n).projection b) ↔
      ∃ γ : B, γ.val.val (J n a) = J n b)
    (a : F.U 0) : IsCompact (levelComponent (u 0) a) := by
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
  obtain ⟨n, hn⟩ := (hj {a} isCompact_singleton).exists
  obtain ⟨hl, _, b, γ, β, _, _, _, _, hb⟩ := hn a (mem_singleton a)
  have ht : IsCompact (levelComponent (u n) (F.orbit a n)) := by
    rw [← levelComponent_eq_of_same_levels (v n) (u n) (hlevels n), ← hl, ← hb]
    exact (isCompact_range β.continuous).image (P.cover n).holomorphic.continuous
  have hpO : ∀ k, IsProperMap (fun x => F.orbit x k) := by
    intro k
    induction k with
    | zero => exact isProperMap_id
    | succ k ih => exact (hp k).comp ih
  have hrecO : ∀ k x, u 0 x = u k (F.orbit x k) := by
    intro k
    induction k with
    | zero => intro x; rfl
    | succ k ih => intro x; exact (ih x).trans (hrec k (F.orbit x k))
  exact isCompact_levelComponent_of_proper (fun x => F.orbit x n)
    (u 0) (u n) (hpO n) (u 0).continuous (hrecO n) a ht

end MCWDClassification.PreferredDiscLift
