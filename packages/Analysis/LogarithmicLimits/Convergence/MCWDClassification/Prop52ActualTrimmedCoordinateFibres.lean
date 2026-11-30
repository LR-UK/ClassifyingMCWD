module
public import MCWDClassification.Prop52LocalChartOverlapCommute
public import MCWDClassification.Prop52ActualPrimitiveCentralizer
public import MCWDClassification.Prop52ActualPlaneCoordinates

@[expose] public section
open Set Function Filter Metric AreaDeficit.Surfaces
open scoped Manifold Topology
noncomputable section
namespace MCWDClassification.PreferredDiscLift.Prop52FullCoordinateData

/-- A universal boundary margin K*t makes every overlap in the SAME actual
full coordinate a power of the SAME minimizing generator. This is precise
invariance, not an assumption that the full cyclic quotient embeds. -/
theorem exists_uniform_trimmed_coordinate_fibre_powers
    {F : HyperbolicSystem} {z : F.U 0} {P : PreferredDiscLift F z}
    {G : ℕ → unitDisc → unitDisc} {H : ClosedSubgroup DiscAut}
    {c : C(unitDisc, ℂ)} {A : AnnularCoordinateData P G H c}
    (C : Prop52FullCoordinateData A) :
    ∃ K : ℝ, 1 < K ∧ ∀ᶠ n in atTop, 0 < C.period n ∧
      ∀ a b : unitDisc,
      ball (C.coordinate n a) (K*C.period n) ⊆ (C.planeChart n).target →
      ball (C.coordinate n b) (K*C.period n) ⊆ (C.planeChart n).target →
      (P.cover (n+A.cutoff)).projection a = (P.cover (n+A.cutoff)).projection b →
      ∃ k : ℤ, b = ((C.generator n)^k).val.val a := by
  obtain ⟨ε,hε,hcomm⟩ := prop52_exists_local_chart_overlap_commutation
  let K : ℝ := 2+1/ε
  have hK : 1 < K := by have hp := one_div_pos.mpr hε; dsimp only [K]; linarith
  have hKpos : 0 < K := lt_trans zero_lt_one hK
  have hke : ε*K = 2*ε+1 := by dsimp only [K]; field_simp
  have hsmall : 1/K < ε := (div_lt_iff₀ hKpos).mpr (by nlinarith)
  refine ⟨K,hK,?_⟩
  filter_upwards [C.translation] with n hn
  refine ⟨hn.1,?_⟩
  intro a b hba hbb hfibre
  obtain ⟨δ,hδ⟩ := exists_discDeckGroup_element (P.cover (n+A.cutoff)) a b hfibre
  have hi : DifferentiableOn ℂ (C.planeChart n).symm (C.planeChart n).target := by
    simpa only [planeChart,DifferentiableOn.toOpenPartialHomeomorph_target] using
      (C.analytic n).differentiableOn.differentiableOn_toOpenPartialHomeomorph_symm
        isOpen_ball (C.injective n)
  have htρ : C.period n < K*C.period n := by nlinarith [hn.1]
  have hratio : C.period n/(K*C.period n) < ε := by
    have heq : C.period n/(K*C.period n) = 1/K := by field_simp [hn.1.ne']
    rw [heq]; exact hsmall
  have hc : Commute (C.generator n).val δ.val :=
    hcomm _ (P.cover (n+A.cutoff)) (C.planeChart n) (C.planeChart_source n) hi
      (C.generator n) δ (C.generator_ne n) a b hδ
      (K*C.period n) (C.period n) (mul_pos hKpos hn.1) hn.1 htρ hratio
      (by simpa only [planeChart_apply] using hba)
      (by simpa only [planeChart_apply] using hbb)
      (by simpa only [planeChart_apply] using hn.2 a)
      (by simpa only [planeChart_apply] using hn.2 b)
  obtain ⟨k,hk⟩ := C.commuting_deck_is_minimizing_generator_power n δ hc
  exact ⟨k,by rw [←hk]; exact hδ.symm⟩
end MCWDClassification.PreferredDiscLift.Prop52FullCoordinateData
