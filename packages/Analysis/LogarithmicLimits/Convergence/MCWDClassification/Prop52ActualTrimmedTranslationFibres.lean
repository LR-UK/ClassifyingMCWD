module
public import MCWDClassification.Prop52ActualTrimmedCoordinateFibres
public import MCWDClassification.Prop52CoordinateTranslationPowers

@[expose] public section
open Set Function Filter Metric AreaDeficit.Surfaces
open scoped Manifold Topology
noncomputable section
namespace MCWDClassification.PreferredDiscLift.Prop52FullCoordinateData

/-- Exact translation fibres of the actual cover on the uniformly trimmed
coordinate domain. The primitive minimizing period is retained exactly. -/
theorem exists_uniform_trimmed_coordinate_fibre_iff
    {F : HyperbolicSystem} {z : F.U 0} {P : PreferredDiscLift F z}
    {G : ℕ → unitDisc → unitDisc} {H : ClosedSubgroup DiscAut}
    {c : C(unitDisc, ℂ)} {A : AnnularCoordinateData P G H c}
    (C : Prop52FullCoordinateData A) :
    ∃ K : ℝ, 1 < K ∧ ∀ᶠ n in atTop, 0 < C.period n ∧
      ∀ a b : unitDisc,
      ball (C.coordinate n a) (K*C.period n) ⊆ (C.planeChart n).target →
      ball (C.coordinate n b) (K*C.period n) ⊆ (C.planeChart n).target →
      ((P.cover (n+A.cutoff)).projection a = (P.cover (n+A.cutoff)).projection b ↔
      ∃ k : ℤ, C.coordinate n b = C.coordinate n a+((k • C.period n : ℝ) : ℂ)) := by
  obtain ⟨K,hK,hfib⟩ := C.exists_uniform_trimmed_coordinate_fibre_powers
  refine ⟨K,hK,?_⟩
  filter_upwards [hfib,C.translation] with n hn ht
  refine ⟨hn.1,?_⟩
  intro a b hba hbb
  have hp (k : ℤ) (a : unitDisc) :
      C.coordinate n (((C.generator n)^k).val.val a) =
      C.coordinate n a+((k • C.period n : ℝ) : ℂ) :=
    prop52_coordinate_translation_zpow (C.coordinate n) (C.analytic n).continuousOn
      (C.generator n).val (C.period n) ht.2 k a
  constructor
  · intro h
    obtain ⟨k,hk⟩ := hn.2 a b hba hbb h
    exact ⟨k,by rw [hk]; exact hp k a⟩
  · rintro ⟨k,hk⟩
    have heq : b = ((C.generator n)^k).val.val a := by
      apply Subtype.ext
      exact C.injective n b.property (((C.generator n)^k).val.val a).property
        (hk.trans (hp k a).symm)
    rw [heq]
    exact (((C.generator n)^k).property a).symm
end MCWDClassification.PreferredDiscLift.Prop52FullCoordinateData
