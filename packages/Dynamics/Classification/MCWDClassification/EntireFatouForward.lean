module
/- Retained WanderingDynamics proof: Section07FatouForward.lean, Apache-2.0.
The source transcendental hypothesis is replaced by exactly its used consequences:
entire differentiability and nonconstancy. No final wandering theorem assumes them beyond its actual map data.
See audit/references/TheoremAEntirePropagationReuse_2026-11-07.json. -/
public import MCWDClassification.External.WanderingDynamics.NormalityTransport
public import Mathlib.Analysis.Complex.OpenMapping
public import Mathlib.Tactic

@[expose] public section
set_option backward.isDefEq.respectTransparency false

/-! # Forward mapping of Fatou components

The normality of iterates passes from a compact neighbourhood to its
image. Openness of a nonconstant entire map then makes this image a
neighbourhood of the image point.
-/

open Set Metric WanderingDynamics
open scoped Topology

namespace MCWDClassification.EntireFatou

set_option autoImplicit false

/-- The actual component is open in the plane. -/
theorem fatou_component_isOpen (f : ℂ → ℂ) (U : Set ℂ)
    (hU : ComplexDynamics.IsFatouComponent f U) : IsOpen U := by
  obtain ⟨z, hz, rfl⟩ := hU
  exact (ComplexDynamics.isOpen_fatouSet f).connectedComponentIn

/-- A nonconstant entire function is an open map. -/
theorem entire_nonconstant_isOpenMap
    {f : ℂ → ℂ} (hf : Differentiable ℂ f) (hn : ¬ ∃ c, ∀ z, f z = c) :
    IsOpenMap f := by
  have ha : AnalyticOnNhd ℂ f univ :=
    Complex.analyticOnNhd_univ_iff_differentiable.mpr hf
  rcases ha.is_constant_or_isOpenMap with ⟨c, hc⟩ | hopen
  · exact False.elim (hn ⟨c, hc⟩)
  · exact hopen

/-- The Fatou set of a nonconstant entire map is forward invariant. -/
theorem entire_nonconstant_mapsTo_fatouSet
    {f : ℂ → ℂ} (hf : Differentiable ℂ f) (hn : ¬ ∃ c, ∀ z, f z = c) :
    MapsTo f (ComplexDynamics.fatouSet f) (ComplexDynamics.fatouSet f) := by
  intro z hz
  obtain ⟨V, hVopen, hzV, hVnormal⟩ := hz
  obtain ⟨R, hR, hball⟩ := Metric.isOpen_iff.mp hVopen z hzV
  let r : ℝ := R / 2
  have hrpos : 0 < r := by dsimp [r]; linarith
  have hrlt : r < R := by dsimp [r]; linarith
  let K := closedBall z r
  have hKsub : K ⊆ V := by
    intro w hw
    apply hball
    have hdist : dist w z ≤ r := by simpa only [K, mem_closedBall] using hw
    exact mem_ball.mpr (lt_of_le_of_lt hdist hrlt)
  have hKnormal : ComplexDynamics.IsNormalSequenceOn
      (ComplexDynamics.sphericalIterate f) K := hVnormal.mono hKsub
  have himage := isNormalSequenceOn_iterate_image_of_compact f
    (isCompact_closedBall z r) hKnormal 1
  have hsubset : f '' ball z r ⊆ (f^[1]) '' K := by
    rintro y ⟨w, hw, rfl⟩
    refine ⟨w, ball_subset_closedBall hw, ?_⟩
    simp
  refine ⟨f '' ball z r,
    (entire_nonconstant_isOpenMap hf hn) _ isOpen_ball,
    ⟨z, mem_ball_self hrpos, rfl⟩,
    himage.mono hsubset⟩

/-- If the forward orbits of an initial Fatou component lie in the
specified sequence of Fatou components, each whole component maps into
the next one. -/
theorem entire_nonconstant_mapsTo_fatou_component_sequence
    (f : ℂ → ℂ) (hf : Differentiable ℂ f) (hn : ¬ ∃ c, ∀ z, f z = c)
    (U : ℕ → Set ℂ)
    (hU : ∀ n, ComplexDynamics.IsFatouComponent f (U n))
    (hforward : ∀ n (z : U 0), f^[n] (z : ℂ) ∈ U n) :
    ∀ n, MapsTo f (U n) (U (n + 1)) := by
  obtain ⟨a, ha, hUzero⟩ := hU 0
  have haU : a ∈ U 0 := by
    rw [hUzero]
    exact mem_connectedComponentIn ha
  let a₀ : U 0 := ⟨a, haU⟩
  intro n x hx
  have hpre : IsPreconnected (U n) := by
    obtain ⟨b, _, hcomponent⟩ := hU n
    rw [hcomponent]
    exact isPreconnected_connectedComponentIn
  have himagepre : IsPreconnected (f '' U n) :=
    hpre.image f hf.continuous.continuousOn
  have hsubfatou : f '' U n ⊆ ComplexDynamics.fatouSet f := by
    rintro y ⟨w, hw, rfl⟩
    apply entire_nonconstant_mapsTo_fatouSet hf hn
    obtain ⟨b, _, hcomponent⟩ := hU n
    rw [hcomponent] at hw
    exact connectedComponentIn_subset _ _ hw
  have hbase : f^[n] a ∈ U n := hforward n a₀
  have hbaseNext : f (f^[n] a) ∈ U (n + 1) := by
    simpa only [Function.iterate_succ', Function.comp_apply] using
      hforward (n + 1) a₀
  have hbaseImage : f (f^[n] a) ∈ f '' U n := ⟨f^[n] a, hbase, rfl⟩
  have hnext : U (n + 1) =
      connectedComponentIn (ComplexDynamics.fatouSet f) (f (f^[n] a)) := by
    obtain ⟨b, _, hcomponent⟩ := hU (n + 1)
    rw [hcomponent] at hbaseNext ⊢
    exact connectedComponentIn_eq hbaseNext
  rw [hnext]
  exact himagepre.subset_connectedComponentIn hbaseImage hsubfatou
    ⟨x, hx, rfl⟩

end MCWDClassification.EntireFatou
