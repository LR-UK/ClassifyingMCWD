module
public import MCWDClassification.CommutingGroupClassification
public import MCWDClassification.FuchsianGeometricLimits
public import MCWDClassification.GeometricLimitNondiscrete

@[expose] public section
open Set Filter
open scoped Topology
noncomputable section
namespace MCWDClassification
open AreaDeficit.Surfaces

/-- Theorem 2.9 reduced to its cited commutativity input. All other hypotheses
and the full translation conclusion are those of the geometric-limit argument.
This is an intermediate reduction, not the unconditional public theorem. -/
theorem fuchsian_geometric_limit_translation_classification_of_commute
    (H : ℕ → ClosedSubgroup DiscAut) (Γ : ClosedSubgroup DiscAut)
    (hH : ∀ n, IsTorsionFreeFuchsian (H n))
    (hlim : EventuallyGeometricallyConverges (fun n => (H n : Set DiscAut)) (Γ : Set DiscAut))
    (g : ∀ n, H n) (hg : ∀ n, g n ≠ 1)
    (ht : Tendsto (fun n => (g n : DiscAut)) atTop (𝓝 1))
    (hc : ∀ e f : Γ, Commute e.val f.val) :
    ConformallyConjugateToTranslations Γ translationHalfPlane ∨
      ∃ height : ℝ, 0 < height ∧ ConformallyConjugateToTranslations Γ (translationStrip height) := by
  refine commuting_nondiscrete_free_group_translation_classification Γ ?_ hc ?_
  · intro e he z
    exact fuchsian_limit_fixed_point_free H hH Γ hlim e.val e.property
      (fun h => he (Subtype.ext h)) z
  · exact fuchsian_geometric_limit_not_discrete H Γ
      ((eventuallyGeometricallyConverges_subgroups_iff (fun n => (H n).toSubgroup) _).mp hlim)
      hH g hg ht

end MCWDClassification

