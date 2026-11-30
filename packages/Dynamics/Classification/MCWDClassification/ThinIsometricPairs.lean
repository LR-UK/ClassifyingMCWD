module
public import MCWDClassification.ProjectedRegularLeafWitnesses
public import MCWDClassification.Sections.Section04DynamicalFoliations

@[expose] public section
open Set Function Filter AreaDeficit.Surfaces
open scoped Topology Manifold
noncomputable section
namespace MCWDClassification.HyperbolicSystem

/-- The eventually-isometric mode in the thin case is realised by a
nonexceptional pair on a transverse leaf. Forward leaf preservation and
Theorem 4.6 give eventual positive constancy of its distance. -/
theorem exists_eventually_isometric_pair_of_thin
    (F : HyperbolicSystem) (hthin : F.EssentiallyThin)
    (hF : F.InfinitesimallyEventuallyIsometric) :
    ∃ x y : F.U 0, ¬ F.EventuallyCoincident x y ∧
      ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, F.orbitDistance n x y = c := by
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
  obtain ⟨G, H, hG, ht, hg, φ, C, L, hφ, hi, htrans, hfull, hC, hL, hclass⟩ :=
    theorem_4_6 F z P hnc hthin
  obtain ⟨a, y, hy, hne⟩ := F.exists_noncoincident_projected_re_leaf (P.cover 0)
    (φ ∘ G 0) (hφ.comp (hG 0).1)
    (coordinate_comp_nonconstant φ hi (G 0) (hG 0).2.2.1)
  have hyL : y ∈ (L 0).leaf ((P.cover 0).projection a) := by
    rw [hL 0 a]
    exact hy
  have hmaps (n : ℕ) (x : F.U n) :
      MapsTo (F.map n) ((L n).leaf x) ((L (n + 1)).leaf (F.map n x)) := by
    apply mapsTo_projected_coordinate_leaf (P.cover n) (P.cover (n + 1))
      (fun b => (φ (G n b)).re) (fun b => (φ (G (n + 1) b)).re)
      (P.map n) (F.map n) (P.holomorphic n).continuous
      (fun b => congrArg (fun v => (φ v).re) (congrFun (hG n).2.2.2.2 b))
      (fun b => congrFun (P.intertwines n) b) (L n) (L (n + 1)) (hL n) (hL (n + 1)) x
  have hp (n : ℕ) : F.orbit y n ∈ (L n).leaf (F.orbit ((P.cover 0).projection a) n) := by
    induction n with
    | zero => exact hyL
    | succ n ih => exact hmaps n _ ih
  refine ⟨(P.cover 0).projection a, y, hne, ?_⟩
  exact ((hclass _ y (fun n he => hne ⟨n, he⟩)).2.1 hF).mpr
    (Eventually.of_forall hp)

end MCWDClassification.HyperbolicSystem
