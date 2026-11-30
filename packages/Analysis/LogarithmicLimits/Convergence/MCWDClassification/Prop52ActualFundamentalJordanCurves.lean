module
public import MCWDClassification.Prop52PrimitiveFundamentalCurve
public import MCWDClassification.AnnularEssentialLoops
public import TauCeti.Topology.JordanCurve.Path

@[expose] public section
open Set Function Filter Metric AreaDeficit.Surfaces
open scoped Topology Manifold unitInterval
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace MCWDClassification

/-- The existing Tau Ceti simple-loop criterion applied to any continuous
fundamental segment which closes and is injective before its endpoint. -/
theorem prop52_jordan_of_simple_fundamental_segment
    {X : Type*} [TopologicalSpace X] [T2Space X]
    (q : C(ℝ, X)) (t : ℝ) (ht : 0 < t) (hclose : q 0 = q t)
    (hi : InjOn q (Ico (0 : ℝ) t)) : TauCeti.IsJordanCurve (q '' Icc (0 : ℝ) t) := by
  let f : C(ℝ, X) := ⟨fun s => q (t * s), q.continuous.comp (continuous_const.mul continuous_id)⟩
  have hfc : f 0 = f 1 := by simpa only [f, ContinuousMap.coe_mk, mul_zero, mul_one] using hclose
  have hfi : InjOn f (Ico (0 : ℝ) 1) := by
    intro s hs r hr hsr
    apply mul_left_cancel₀ ht.ne'
    apply hi ⟨mul_nonneg ht.le hs.1, by simpa only [mul_one] using mul_lt_mul_of_pos_left hs.2 ht⟩
      ⟨mul_nonneg ht.le hr.1, by simpa only [mul_one] using mul_lt_mul_of_pos_left hr.2 ht⟩ hsr
  let γ : Path (f 0) (f 0) :=
    { toFun := fun s => f s
      continuous_toFun := f.continuous.comp continuous_subtype_val
      source' := rfl
      target' := hfc.symm }
  have hγ : ∀ ⦃s r : unitInterval⦄, γ s = γ r →
      s = r ∨ (s = 0 ∧ r = 1) ∨ (s = 1 ∧ r = 0) := by
    intro s r hsr
    change f s = f r at hsr
    by_cases hs : s = 1
    · subst s
      by_cases hr : r = 1
      · exact Or.inl hr.symm
      · right; right
        refine ⟨rfl, Subtype.ext ?_⟩
        have hr' : (r : ℝ) < 1 := lt_of_le_of_ne r.property.2 (fun h => hr (Subtype.ext h))
        exact (hfi (by simp) ⟨r.property.1, hr'⟩ (hfc.trans hsr)).symm
    · have hs' : (s : ℝ) < 1 := lt_of_le_of_ne s.property.2 (fun h => hs (Subtype.ext h))
      by_cases hr : r = 1
      · subst r
        right; left
        exact ⟨Subtype.ext (hfi ⟨s.property.1, hs'⟩ (by simp) (hsr.trans hfc.symm)), rfl⟩
      · left
        have hr' : (r : ℝ) < 1 := lt_of_le_of_ne r.property.2 (fun h => hr (Subtype.ext h))
        exact Subtype.ext (hfi ⟨s.property.1, hs'⟩ ⟨r.property.1, hr'⟩ hsr)
  have himage : range γ = q '' Icc (0 : ℝ) t := by
    ext x
    constructor
    · rintro ⟨s, rfl⟩
      exact ⟨t * (s : ℝ), ⟨mul_nonneg ht.le s.property.1,
        by simpa only [mul_one] using mul_le_mul_of_nonneg_left s.property.2 ht.le⟩, rfl⟩
    · rintro ⟨s, hs, rfl⟩
      let r : unitInterval := ⟨s / t, div_nonneg hs.1 ht.le, (div_le_one ht).mpr hs.2⟩
      refine ⟨r, ?_⟩
      change q (t * (s / t)) = q s
      rw [mul_div_cancel₀ _ ht.ne']
  rw [← himage]
  exact TauCeti.isJordanCurve_range_of_eq_or_eq_endpoints γ hγ

namespace PreferredDiscLift.Prop52FullCoordinateData

/-- The ACTUAL projected real axis is an essential simple closed curve in
U_n at every sufficiently late time. Both simplicity and homotopy
nontriviality are derived from the constructed minimizing generator. -/
theorem actual_fundamental_curve_jordan_and_essential
    {F : HyperbolicSystem} {z : F.U 0} {P : PreferredDiscLift F z}
    {G : ℕ → unitDisc → unitDisc} {H : ClosedSubgroup DiscAut}
    {c : C(unitDisc, ℂ)} {A : AnnularCoordinateData P G H c}
    (C : Prop52FullCoordinateData A) (hc : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) c) :
    ∀ᶠ n in atTop,
      TauCeti.IsJordanCurve (range (fun s : ℝ => (P.cover (n + A.cutoff)).projection (C.realLift n s))) ∧
      ContainsEssentialLoop (range (fun s : ℝ => (P.cover (n + A.cutoff)).projection (C.realLift n s))) := by
  filter_upwards [C.real_projection_injective_fundamental hc, C.realLift_translation] with n hi hn
  let q : C(ℝ, F.U (n + A.cutoff)) := ⟨fun s => (P.cover (n + A.cutoff)).projection (C.realLift n s),
    (P.cover (n + A.cutoff)).continuous.comp (C.realLift n).continuous⟩
  have hper : Periodic q (C.period n) := by
    intro s
    change (P.cover (n + A.cutoff)).projection (C.realLift n (s + C.period n)) = _
    rw [hn.2 s]
    exact (C.generator n).property (C.realLift n s)
  have hqr : q '' Icc (0 : ℝ) (C.period n) = range q := by
    simpa only [zero_add] using hper.image_Icc hn.1 0
  have hJordan : TauCeti.IsJordanCurve (range q) := by
    rw [← hqr]
    exact prop52_jordan_of_simple_fundamental_segment q (C.period n) hn.1
      (by simpa only [zero_add] using (hper 0).symm) hi
  refine ⟨hJordan, ?_⟩
  let β : C(Icc (0 : ℝ) 1, unitDisc) :=
    ⟨fun s => C.realLift n (C.period n * (s : ℝ)),
      (C.realLift n).continuous.comp (continuous_const.mul continuous_subtype_val)⟩
  have h0 : β 0 = discZero := by
    change C.realLift n (C.period n * 0) = discZero
    rw [mul_zero, realLift_zero]
  have h1 : β 1 = (C.generator n).val.val discZero := by
    change C.realLift n (C.period n * 1) = (C.generator n).val.val discZero
    rw [mul_one]
    simpa only [zero_add, realLift_zero] using hn.2 0
  apply containsEssentialLoop_of_projected_arc (P.cover (n + A.cutoff)) (range q) β h0 h1
    ((C.generator n).property discZero)
    (discDeckGroup_fixed_point_free (P.cover (n + A.cutoff)) (C.generator n) (C.generator_ne n) discZero)
  rintro x ⟨a, ⟨s, rfl⟩, rfl⟩
  exact ⟨C.period n * (s : ℝ), rfl⟩

/-- In the manuscript's SAME normalized plane embedding, the projected
real axis is a simple closed curve. Separating0/infinity and its negative
orientation remain the following planar-side step. -/
theorem actual_plane_fundamental_curve_jordan
    {F : HyperbolicSystem} {z : F.U 0} {P : PreferredDiscLift F z}
    {G : ℕ → unitDisc → unitDisc} {H : ClosedSubgroup DiscAut}
    {c : C(unitDisc, ℂ)} {A : AnnularCoordinateData P G H c}
    (C : Prop52FullCoordinateData A) (hc : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) c)
    {u : ∀ n, C(F.U n, ℝ)} {D : ∀ n, SingularAnalyticFoliation (F.U n)}
    (N : Prop52NormalizedPlaneData F z u D) :
    ∀ᶠ n in atTop, TauCeti.IsJordanCurve (range (fun s : ℝ => C.projectedCoordinate N n (s : ℂ))) := by
  filter_upwards [C.actual_fundamental_curve_jordan_and_essential hc] with n hn
  have heq : (fun s : ℝ => C.projectedCoordinate N n (s : ℂ)) =
      N.embedding (n + A.cutoff) ∘ (fun s : ℝ => (P.cover (n + A.cutoff)).projection (C.realLift n s)) := by
    funext s
    have h := C.projectedCoordinate_at_disc N n (C.realLift n s)
    rwa [realLift_coordinate] at h
  rw [heq, range_comp]
  exact hn.1.image (N.holomorphic _).continuous.continuousOn (N.open_embedding _).injective.injOn

end PreferredDiscLift.Prop52FullCoordinateData
end MCWDClassification

