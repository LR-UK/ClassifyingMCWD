module
public import MCWDClassification.AhlforsLocalCurveArea
public import TauCeti.Topology.JordanCurve.Path
public import Mathlib.Analysis.Convex.PathConnected
public import ComplexApproximation.Topology.HorizontalEscape

@[expose] public section
noncomputable section
open Set Metric Bornology MeasureTheory
open scoped ENNReal
namespace MCWDClassification

/-- Reflection of an actual upper-half-plane crosscut, retaining its endpoints. -/
def realBoundaryReflection {p q : ℂ} (γ : Path p q)
    (hp : p.im = 0) (hq : q.im = 0) : Path p q where
  toFun t := star (γ t)
  continuous_toFun := Complex.continuous_conj.comp γ.continuous
  source' := by rw [γ.source]; apply Complex.ext <;> simp [hp]
  target' := by rw [γ.target]; apply Complex.ext <;> simp [hq]

theorem crosscut_im_nonneg {p q : ℂ} {γ : Path p q}
    (hp : p.im = 0) (hq : q.im = 0)
    (hupper : ∀ t : unitInterval, t ≠ 0 → t ≠ 1 → 0 < (γ t).im)
    (t : unitInterval) : 0 ≤ (γ t).im := by
  by_cases h0 : t = 0
  · subst t; simp [hp]
  by_cases h1 : t = 1
  · subst t; simp [hq]
  exact (hupper t h0 h1).le

/-- Reflection does not increase the actual path variation. -/
theorem realBoundaryReflection_variation_le {p q : ℂ} (γ : Path p q)
    (hp : p.im = 0) (hq : q.im = 0) :
    eVariationOn (realBoundaryReflection γ hp hq) univ ≤ eVariationOn γ univ := by
  have h := Complex.isometry_conj.lipschitzWith.lipschitzOnWith.comp_eVariationOn_le
    (g := γ) (s := univ) (t := univ) (fun _ _ => mem_univ _)
  change eVariationOn ((starRingEnd ℂ) ∘ γ) univ ≤ _
  simpa only [ENNReal.coe_one, one_mul] using h

/-- The two reflected arcs really meet only at their endpoints. -/
theorem crosscut_reflection_inter {p q : ℂ} {γ : Path p q}
    (hp : p.im = 0) (hq : q.im = 0)
    (hupper : ∀ t : unitInterval, t ≠ 0 → t ≠ 1 → 0 < (γ t).im) :
    range γ ∩ range (realBoundaryReflection γ hp hq) = {p,q} := by
  ext z
  constructor
  · rintro ⟨⟨s,rfl⟩,⟨t,ht⟩⟩
    have hi : (γ s).im ≤ 0 := by
      have hn := crosscut_im_nonneg hp hq hupper t
      have he := congrArg Complex.im ht
      change -(γ t).im = (γ s).im at he
      linarith
    by_cases h0 : s = 0
    · subst s; simp
    by_cases h1 : s = 1
    · subst s; simp
    exact False.elim (not_lt_of_ge hi (hupper s h0 h1))
  · intro hz
    rcases mem_insert_iff.mp hz with rfl | hz
    · exact ⟨⟨0,γ.source⟩,⟨0,(realBoundaryReflection γ hp hq).source⟩⟩
    · have hzq : z = q := mem_singleton_iff.mp hz
      subst z
      exact ⟨⟨1,γ.target⟩,⟨1,(realBoundaryReflection γ hp hq).target⟩⟩

/-- Ahlfors' straight-boundary doubling step produces a genuine Jordan curve. -/
theorem crosscut_reflection_isJordanCurve {p q : ℂ} {γ : Path p q}
    (hp : p.im = 0) (hq : q.im = 0) (hγ : Function.Injective γ)
    (hupper : ∀ t : unitInterval, t ≠ 0 → t ≠ 1 → 0 < (γ t).im) :
    TauCeti.IsJordanCurve (range γ ∪ range (realBoundaryReflection γ hp hq)) := by
  apply TauCeti.isJordanCurve_range_union_range_of_inter_eq_pair hγ
    (fun s t h => hγ (Complex.isometry_conj.injective h))
  exact crosscut_reflection_inter hp hq hupper

/-- General filled-set metric comparison; the ball exterior supplies the
unbounded complementary component, using existing filling theory. -/
theorem fill_subset_closedBall_of_subset {C : Set ℂ} {p : ℂ} {L : ℝ}
    (hC : C ⊆ closedBall p L) : ComplexApproximation.fill C ⊆ closedBall p L := by
  apply ComplexApproximation.fill_subset_of_unbounded_preconnected_complement hC
    (TauCeti.isPreconnected_compl_closedBall
      (by rw [Complex.rank_real_complex]; norm_num) _ _)
  intro hc
  have hb : IsBounded (univ : Set ℂ) := by
    simpa only [union_compl_self] using
      (isBounded_closedBall (x := p) (r := L)).union hc
  obtain ⟨R,hR,hbound⟩ := hb.exists_pos_norm_le
  have hbad := hbound ((R+1 : ℝ) : ℂ) (mem_univ _)
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)] at hbad
  linarith

/-- The actual crosscut and its straight closing chord. -/
def straightCrosscutBoundary {p q : ℂ} (γ : Path p q) : Set ℂ :=
  range γ ∪ range (Path.segment p q)

/-- No segment of the straight boundary contributes to the length input. -/
theorem straightCrosscut_fill_area_le {p q : ℂ} {γ : Path p q} {L : ℝ}
    (hL : 0 ≤ L) (hvar : eVariationOn γ univ ≤ ENNReal.ofReal L) :
    volume (ComplexApproximation.fill (straightCrosscutBoundary γ)) ≤
      ENNReal.ofReal L ^ 2 * NNReal.pi := by
  have hr : range γ ⊆ closedBall p L := by
    rintro z ⟨t,rfl⟩
    have he := (eVariationOn.edist_le γ (mem_univ t) (mem_univ 0)).trans hvar
    rw [γ.source, edist_dist] at he
    exact (ENNReal.ofReal_le_ofReal_iff hL).mp he
  have hs : range (Path.segment p q) ⊆ closedBall p L := by
    rw [Path.range_segment]
    exact (convex_closedBall p L).segment_subset
      (hr ⟨0,γ.source⟩) (hr ⟨1,γ.target⟩)
  exact (measure_mono (fill_subset_closedBall_of_subset
    (union_subset hr hs))).trans_eq (Complex.volume_closedBall p L)

/-- Fixed-scale local linear area control for the filled crosscut cap. -/
theorem straightCrosscut_fill_area_linear {p q : ℂ} {γ : Path p q} {L d : ℝ}
    (hL : 0 ≤ L) (hLd : L ≤ d)
    (hvar : eVariationOn γ univ ≤ ENNReal.ofReal L) :
    volume (ComplexApproximation.fill (straightCrosscutBoundary γ)) ≤
      ENNReal.ofReal (d * L) * NNReal.pi := by
  apply (straightCrosscut_fill_area_le hL hvar).trans
  rw [ENNReal.ofReal_mul (hL.trans hLd), pow_two]
  gcongr

theorem straightCrosscutBoundary_isJordanCurve {p q : ℂ} {γ : Path p q}
    (hp : p.im = 0) (hq : q.im = 0) (hγ : Function.Injective γ)
    (hupper : ∀ t : unitInterval, t ≠ 0 → t ≠ 1 → 0 < (γ t).im) :
    TauCeti.IsJordanCurve (straightCrosscutBoundary γ) := by
  have hpq : p ≠ q := by
    intro he
    have hh : (0 : unitInterval) = 1 := hγ (by simpa using he)
    exact zero_ne_one hh
  apply TauCeti.isJordanCurve_range_union_range_of_inter_eq_pair hγ
    (Path.segment_injective_of_ne hpq)
  ext z
  constructor
  · rintro ⟨⟨t,rfl⟩,⟨s,hs⟩⟩
    have hi : (γ t).im = 0 := by
      rw [← hs, Path.segment_apply, AffineMap.lineMap_apply_module]
      simp [hp,hq]
    by_cases h0 : t = 0
    · subst t; simp
    by_cases h1 : t = 1
    · subst t; simp
    exact False.elim (by have := hupper t h0 h1; linarith)
  · intro hz
    rcases mem_insert_iff.mp hz with rfl | hz
    · constructor <;> exact ⟨0, by simp⟩
    · have hzq : z = q := mem_singleton_iff.mp hz
      subst z
      exact ⟨⟨1,γ.target⟩,⟨1,(Path.segment p q).target⟩⟩

/-- The cap bounded by the actual crosscut and straight chord lies on the
correct side of the boundary line. The proof uses the existing escaping-ray
criterion for the unbounded complementary component. -/
theorem straightCrosscut_cap_im_pos {p q : ℂ} {γ : Path p q}
    (hp : p.im = 0) (hq : q.im = 0)
    (hupper : ∀ t : unitInterval, t ≠ 0 → t ≠ 1 → 0 < (γ t).im)
    {z : ℂ} (hz : z ∈ ComplexApproximation.fill (straightCrosscutBoundary γ) \ straightCrosscutBoundary γ) : 0 < z.im := by
  have hb : ∀ w ∈ straightCrosscutBoundary γ, 0 ≤ w.im := by
    intro w hw
    rcases hw with ⟨t,rfl⟩ | ⟨t,rfl⟩
    · exact crosscut_im_nonneg hp hq hupper t
    · rw [Path.segment_apply, AffineMap.lineMap_apply_module]
      simp [hp,hq]
  by_contra hn
  have hi : z.im ≤ 0 := le_of_not_gt hn
  apply ComplexApproximation.not_isBounded_component_of_affine_ray
    (E := (straightCrosscutBoundary γ)ᶜ) (z := z) (v := -Complex.I)
    (neg_ne_zero.mpr Complex.I_ne_zero) ?_ hz.1
  intro t ht
  by_cases ht0 : t = 0
  · simpa [ht0] using hz.2
  · intro hm
    have hh := hb _ hm
    have htpos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re,
      Complex.neg_im, Complex.I_im, Complex.ofReal_im, Complex.neg_re,
      Complex.I_re] at hh
    nlinarith

/-- A single actual straight-boundary crosscut supplies a Jordan cap in the
upper half-plane with a local relative area bound. Only the crosscut length
is charged. This does not assert a global separator theorem. -/
theorem straightCrosscut_local_relative_area {p q : ℂ} {γ : Path p q} {L d : ℝ}
    (hp : p.im = 0) (hq : q.im = 0) (hγ : Function.Injective γ)
    (hupper : ∀ t : unitInterval, t ≠ 0 → t ≠ 1 → 0 < (γ t).im)
    (hL : 0 ≤ L) (hLd : L ≤ d)
    (hvar : eVariationOn γ univ ≤ ENNReal.ofReal L) :
    TauCeti.IsJordanCurve (straightCrosscutBoundary γ) ∧
    ComplexApproximation.fill (straightCrosscutBoundary γ) \ straightCrosscutBoundary γ ⊆
      {z : ℂ | 0 < z.im} ∧
    volume (ComplexApproximation.fill (straightCrosscutBoundary γ) \ straightCrosscutBoundary γ) ≤
      ENNReal.ofReal (d * L) * NNReal.pi := by
  refine ⟨straightCrosscutBoundary_isJordanCurve hp hq hγ hupper,
    fun _ hz => straightCrosscut_cap_im_pos hp hq hupper hz, ?_⟩
  exact (measure_mono Set.sdiff_subset).trans (straightCrosscut_fill_area_linear hL hLd hvar)

end MCWDClassification
