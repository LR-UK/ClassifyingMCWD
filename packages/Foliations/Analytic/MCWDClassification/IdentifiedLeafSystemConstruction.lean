module
public import MCWDClassification.IdentifiedLeafClassification
public import MCWDClassification.LimitGroupGeometry
public import MCWDClassification.ThinLimitCommutation
public import MCWDClassification.ThinConstantDistanceRigidity

@[expose] public section
open Set Function Filter AreaDeficit.Surfaces
open scoped Topology Manifold
noncomputable section
namespace MCWDClassification

/-- The system-level distance classification retains the actual projected
coordinate-level foliations. All limit maps, groups and coordinates are
constructed from the essentially thin noncontracting system. -/
theorem exists_identified_leaf_distance_classification
    (F : HyperbolicSystem) (z : F.U 0) (P : PreferredDiscLift F z)
    (hF : ¬ F.InfinitesimallyContracting) (hthin : F.EssentiallyThin) :
    ∃ (G : ℕ → unitDisc → unitDisc) (H : ClosedSubgroup DiscAut),
      (∀ k, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (G k) ∧ G k discZero = discZero ∧
        (¬ ∃ c : unitDisc, ∀ x, G k x = c) ∧
        TendstoLocallyUniformly (fun n => liftedDiscIterate P.map k n) (G k) atTop ∧
        G k = G (k + 1) ∘ P.map k) ∧
      TendstoLocallyUniformly G id atTop ∧
      EventuallyGeometricallyConverges
        (fun n => (discDeckGroup (P.cover n) : Set DiscAut)) H ∧
    ∃ (φ : unitDisc → ℂ) (C L : ∀ n, SingularAnalyticFoliation (F.U n)),
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) φ ∧ Injective φ ∧
    (∀ γ : H, ∃ t : ℝ, ∀ a, φ (γ.val.val a) = φ a + (t : ℂ)) ∧
    (∀ t : ℝ, ∃ γ : H, ∀ a, φ (γ.val.val a) = φ a + (t : ℂ)) ∧
    (∀ n a, (C n).leaf ((P.cover n).projection a) =
      (P.cover n).projection '' levelComponent (fun b => (φ (G n b)).im) a) ∧
    (∀ n a, (L n).leaf ((P.cover n).projection a) =
      (P.cover n).projection '' levelComponent (fun b => (φ (G n b)).re) a) ∧
    ∀ x y : F.U 0, (∀ n, F.orbit x n ≠ F.orbit y n) →
    (Tendsto (fun n => F.orbitDistance n x y) atTop (𝓝 0) ↔
      ∀ᶠ n in atTop, F.orbit y n ∈ (C n).leaf (F.orbit x n)) ∧
    (F.InfinitesimallyEventuallyIsometric →
      ((∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, F.orbitDistance n x y = c) ↔
        ∀ᶠ n in atTop, F.orbit y n ∈ (L n).leaf (F.orbit x n))) ∧
    ((¬ ∀ᶠ n in atTop, F.orbit y n ∈ (C n).leaf (F.orbit x n)) →
      0 < F.orbitDistanceLimit x y ∧
      Tendsto (fun n => F.orbitDistance n x y) atTop (𝓝 (F.orbitDistanceLimit x y)) ∧
      ((¬ F.InfinitesimallyEventuallyIsometric ∨
          ¬ ∀ᶠ n in atTop, F.orbit y n ∈ (L n).leaf (F.orbit x n)) →
        ¬ ∃ c : ℝ, ∀ᶠ n in atTop, F.orbitDistance n x y = c)) := by
  obtain ⟨G, H, ψ, Ψ, hG, ht, hg, hfree, hψ, hΨ, hradius, hthick, hrest⟩ :=
    P.exists_limit_group_geometry hF
  have hn : ¬ DiscreteTopology H := fun hd => (hthick.mp hd) hthin
  refine ⟨G, H, hG, ht, hg, ?_⟩
  obtain ⟨φ, C, L, hφ, hinj, htrans, hfull, hC, hL, hclass⟩ :=
    P.exists_identified_leaf_distance_classification_of_commute G
    (fun n => (hG n).1) ht (fun n => (hG n).2.2.2.1)
    (fun n a => congrFun (hG n).2.2.2.2 a) H hg Ψ hΨ
    (fun n => (hG n).2.2.1)
    (fun e he a => P.limit_deck_fixed_point_free H hg e.val e.property
      (fun h => he (Subtype.ext h)) a)
    (P.limit_commute_of_essentiallyThin hF hthin H hg) hn

  refine ⟨φ, C, L, hφ, hinj, htrans, hfull, hC, hL, ?_⟩
  intro x y hne
  obtain ⟨hc, hi, hrest⟩ := hclass x y hne
  refine ⟨hc, hi, ?_⟩
  intro hnotC
  obtain ⟨hpos, hconv⟩ := hrest hnotC
  refine ⟨hpos, hconv, ?_⟩
  intro hother hconstant
  have hpositive := (F.eventually_constant_distance_iff_positive_constant x y hne).mp hconstant
  have hiso := F.eventual_isometry_of_thin_positive_constant_distance hF hthin x y hpositive
  rcases hother with hnotIso | hnotL
  · exact hnotIso hiso
  · exact hnotL ((hi hiso).mp hpositive)

end MCWDClassification
