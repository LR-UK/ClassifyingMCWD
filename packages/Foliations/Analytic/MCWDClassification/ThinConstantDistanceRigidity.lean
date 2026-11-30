module
public import MCWDClassification.PreferredConstantDistanceRigidity
public import MCWDClassification.LimitGroupGeometry
public import MCWDClassification.ThinLimitCommutation

@[expose] public section
open Set Filter AreaDeficit.Surfaces
open scoped Topology Manifold
noncomputable section
namespace MCWDClassification

/-- In an essentially thin noncontracting system, positive eventual
constancy for any pair forces infinitesimal eventual isometry. The proof
chooses the preferred lift based at the first point, as in the manuscript. -/
theorem HyperbolicSystem.eventual_isometry_of_thin_positive_constant_distance
    (F : HyperbolicSystem) (hF : ¬ F.InfinitesimallyContracting)
    (hthin : F.EssentiallyThin) (x y : F.U 0)
    (hc : ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, F.orbitDistance n x y = c) :
    F.InfinitesimallyEventuallyIsometric := by
  obtain ⟨P⟩ := nonempty_preferredDiscLift F x
  obtain ⟨G, H, ψ, Ψ, hG, ht, hg, hfree, hψ, hΨ, hradius, hthick, hrest⟩ :=
    P.exists_limit_group_geometry hF
  have hn : ¬ DiscreteTopology H := fun hd => (hthick.mp hd) hthin
  obtain ⟨D⟩ := nonempty_translationModelData_of_commute H
    (fun e he a => P.limit_deck_fixed_point_free H hg e.val e.property
      (fun h => he (Subtype.ext h)) a)
    (P.limit_commute_of_essentiallyThin hF hthin H hg) hn
  obtain ⟨w, hw⟩ := (P.cover 0).surjective y
  apply P.eventual_isometry_of_positive_constant_distance D G
    (fun n => (hG n).1) (fun n => (hG n).2.1) ht
    (fun n => (hG n).2.2.2.1) (fun n a => congrFun (hG n).2.2.2.2 a)
    Ψ hΨ hg w
  have hx : (P.cover 0).projection discZero = x := P.cover_zero 0
  simpa only [hx, hw] using hc

end MCWDClassification
