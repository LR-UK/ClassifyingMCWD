module
public import MCWDClassification.ThinEventuallyIsometricFoliation
public import MCWDClassification.DynamicalFoliation

@[expose] public section
open Set Function Filter AreaDeficit.Surfaces
open scoped Topology Manifold
noncomputable section
namespace MCWDClassification.HyperbolicSystem

/--Source: source/MCWD.pdf.                      
                                                                          
                                                                      -/
theorem exists_dynamical_eventuallyIsometricFoliation_of_thin
    (F : HyperbolicSystem) (hthin : F.EssentiallyThin)
    (hF : F.InfinitesimallyEventuallyIsometric) :
    ∃ L : ∀ n, SingularAnalyticFoliation (F.U n),
      F.IsEventuallyIsometricFoliation (L 0) ∧
      (∀ n a, MapsTo (F.map n) ((L n).leaf a) ((L (n + 1)).leaf (F.map n a))) ∧
      F.IsDynamicalFoliation (L 0) := by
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
  obtain ⟨φ, C, L, hφ, hi, htrans, hfull, hC, hL, hclass⟩ :=
    P.exists_identified_leaf_distance_classification_of_commute G
      (fun n => (hG n).1) ht (fun n => (hG n).2.2.2.1)
      (fun n a => congrFun (hG n).2.2.2.2 a) H hg Ψ hΨ
      (fun n => (hG n).2.2.1)
      (fun e he a => P.limit_deck_fixed_point_free H hg e.val e.property
        (fun h => he (Subtype.ext h)) a)
      (P.limit_commute_of_essentiallyThin hnc hthin H hg)
      (fun hd => (hthick.mp hd) hthin)
  obtain ⟨N, hN⟩ := P.exists_initial_leaf_noncoincidence_cutoff G
    (fun n => (hG n).2.2.2.1) (fun n => (hG n).2.2.2.2)
    H Ψ hΨ φ hi htrans (L 0) (hL 0) hF
  have hmaps (n : ℕ) (b : F.U n) :
      MapsTo (F.map n) ((L n).leaf b) ((L (n + 1)).leaf (F.map n b)) := by
    apply mapsTo_projected_coordinate_leaf (P.cover n) (P.cover (n + 1))
      (fun b => (φ (G n b)).re) (fun b => (φ (G (n + 1) b)).re)
      (P.map n) (F.map n) (P.holomorphic n).continuous
      (fun b => congrArg (fun v => (φ v).re) (congrFun (hG n).2.2.2.2 b))
      (fun b => congrFun (P.intertwines n) b) (L n) (L (n + 1)) (hL n) (hL (n + 1)) b
  refine ⟨L, ⟨N, ?_⟩, hmaps, F.isDynamicalFoliation_of_sequence L hmaps⟩
  intro a x hx y hy _hne hcut
  have hne := hN a x hx y hy hcut
  have hyx : y ∈ (L 0).leaf x := by
    rw [← (L 0).leaf_eq a x hx]
    exact hy
  have hp (n : ℕ) : F.orbit y n ∈ (L n).leaf (F.orbit x n) := by
    induction n with
    | zero => exact hyx
    | succ n ih => exact hmaps n _ ih
  obtain ⟨c, hc, he⟩ := ((hclass x y (fun n he => hne ⟨n, he⟩)).2.1 hF).mpr
    (Eventually.of_forall hp)
  exact ⟨c, hc, eventually_atTop.mp he⟩


end MCWDClassification.HyperbolicSystem
