module
public import MCWDClassification.MinimalRepeatPair
public import Mathlib.Topology.Subpath
public import TauCeti.Topology.JordanCurve.Path

@[expose] public section
open Set Function
noncomputable section
namespace MCWDClassification

/-- A locally injective interval curve with a repeated value contains a
Jordan curve, obtained by taking a least-length closed subpath. -/
theorem exists_jordan_subcurve_of_locallyInjective
    {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    (f : C(Icc (0 : ℝ) 1, Y)) (hi : IsLocallyInjective f)
    (hrepeat : ∃ x y, x ≠ y ∧ f x = f y) :
    ∃ J : Set Y, J ⊆ range f ∧ TauCeti.IsJordanCurve J := by
  obtain ⟨x, y, hxy, he, hs⟩ :=
    exists_simple_closed_subinterval f f.continuous hi hrepeat
  let γ : Path (f 0) (f 1) :=
    { toContinuousMap := f, source' := rfl, target' := rfl }
  let δ : Path (f x) (f x) := (γ.subpath x y).cast rfl he
  have hδ (t : unitInterval) : δ t = f (Icc.convexComb x y t) := rfl
  have hinj : Injective (Icc.convexComb x y) := by
    intro s t h
    have hh := congrArg (fun u : Icc (0 : ℝ) 1 => (u : ℝ)) h
    simp only [Icc.coe_convexComb] at hh
    have hp : ((s : ℝ) - (t : ℝ)) * ((y : ℝ) - (x : ℝ)) = 0 := by
      nlinarith
    have hn : (y : ℝ) - (x : ℝ) ≠ 0 := sub_ne_zero.mpr (ne_of_gt hxy)
    exact Subtype.ext (sub_eq_zero.mp ((mul_eq_zero.mp hp).resolve_right hn))
  have hm (t : unitInterval) : Icc.convexComb x y t ∈ Icc x y := by
    rw [← uIcc_of_le hxy.le, ← Path.range_subpathAux]
    exact mem_range_self t
  have hj := TauCeti.isJordanCurve_range_of_eq_or_eq_endpoints δ (by
    intro s t h
    rw [hδ, hδ] at h
    rcases hs _ _ (hm s).1 (hm s).2 (hm t).1 (hm t).2 h with h | h | h
    · exact Or.inl (hinj h)
    · exact Or.inr (Or.inl ⟨hinj (by simpa using h.1), hinj (by simpa using h.2)⟩)
    · exact Or.inr (Or.inr ⟨hinj (by simpa using h.1), hinj (by simpa using h.2)⟩))
  refine ⟨range δ, ?_, hj⟩
  rintro z ⟨t, rfl⟩
  exact ⟨Icc.convexComb x y t, (hδ t).symm⟩

open AreaDeficit.Surfaces
open scoped Manifold

/-- The projected joining arc used in Theorem 4.7 contains a Jordan curve. -/
theorem projected_closed_injective_arc_contains_jordan_curve
    {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ) 1 M]
    (p : DiscCover M) (β : C(Icc (0 : ℝ) 1, unitDisc))
    (hi : Injective β) (hclosed : p.projection (β 0) = p.projection (β 1)) :
    ∃ J : Set M, J ⊆ p.projection '' range β ∧ TauCeti.IsJordanCurve J := by
  let f : C(Icc (0 : ℝ) 1, M) :=
    ⟨p.projection ∘ β, p.holomorphic.continuous.comp β.continuous⟩
  have hf : IsLocallyInjective f :=
    p.covering.isLocalHomeomorph.isLocallyInjective.comp_right β.continuous hi
  obtain ⟨J, hJ, hj⟩ := exists_jordan_subcurve_of_locallyInjective f hf
    ⟨0, 1, by norm_num, hclosed⟩
  refine ⟨J, ?_, hj⟩
  intro z hz
  obtain ⟨t, ht⟩ := hJ hz
  exact ⟨β t, mem_range_self t, ht⟩
end MCWDClassification

