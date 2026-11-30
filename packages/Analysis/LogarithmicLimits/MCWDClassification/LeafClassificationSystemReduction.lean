module
public import MCWDClassification.ConstructedLeafClassification
public import MCWDClassification.LimitGroupGeometry

@[expose] public section
open Set Function Filter AreaDeficit.Surfaces
open scoped Topology Manifold
namespace MCWDClassification

/-- System-level leaf-distance classification reduced to commutativity of
the geometric limit deck group. All limit maps, coordinates and foliations
are constructed. This is not the unconditional numbered theorem. -/
theorem exists_leaf_distance_classification_of_limit_commute
    (F : HyperbolicSystem) (z : F.U 0) (P : PreferredDiscLift F z)
    (hF : ¬ F.InfinitesimallyContracting) (hthin : F.EssentiallyThin)
    (hc : ∀ H : ClosedSubgroup DiscAut,
      EventuallyGeometricallyConverges
        (fun n => (discDeckGroup (P.cover n) : Set DiscAut)) H →
      ∀ e f : H, Commute e.val f.val) :
    ∃ C L : ∀ n, SingularAnalyticFoliation (F.U n),
    ∀ x y : F.U 0, (∀ n, F.orbit x n ≠ F.orbit y n) →
    (Tendsto (fun n => F.orbitDistance n x y) atTop (𝓝 0) ↔
      ∀ᶠ n in atTop, F.orbit y n ∈ (C n).leaf (F.orbit x n)) ∧
    (F.InfinitesimallyEventuallyIsometric →
      ((∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, F.orbitDistance n x y = c) ↔
        ∀ᶠ n in atTop, F.orbit y n ∈ (L n).leaf (F.orbit x n))) ∧
    ((¬ ∀ᶠ n in atTop, F.orbit y n ∈ (C n).leaf (F.orbit x n)) →
      0 < F.orbitDistanceLimit x y ∧
      Tendsto (fun n => F.orbitDistance n x y) atTop (𝓝 (F.orbitDistanceLimit x y))) := by
  obtain ⟨G, H, ψ, Ψ, hG, ht, hg, hfree, hψ, hΨ, hradius, hthick, hrest⟩ :=
    P.exists_limit_group_geometry hF
  have hn : ¬ DiscreteTopology H := by
    intro hd
    exact (hthick.mp hd) hthin
  exact P.exists_leaf_distance_classification_of_commute G
    (fun n => (hG n).1) ht (fun n => (hG n).2.2.2.1)
    (fun n a => congrFun (hG n).2.2.2.2 a) H hg Ψ hΨ
    (fun n => (hG n).2.2.1)
    (fun e he a => P.limit_deck_fixed_point_free H hg e.val e.property
      (fun h => he (Subtype.ext h)) a) (hc H hg) hn

end MCWDClassification
