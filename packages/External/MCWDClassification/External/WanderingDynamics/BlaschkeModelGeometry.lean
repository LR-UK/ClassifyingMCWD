module
public import FunctionTheory.Conformal.FiniteBlaschke
public import MCWDClassification.External.WanderingDynamics.ForwardMarks
public import Mathlib.Analysis.Complex.OpenMapping

@[expose] public section

open Set Filter Metric Polynomial
open scoped Topology

namespace WanderingDynamics

set_option autoImplicit false

def discCentre (n : ℕ) : ℂ := 4 * n

def modelDisc (n : ℕ) : Set ℂ := ball (discCentre n) 1
def modelClosedDisc (n : ℕ) : Set ℂ := closedBall (discCentre n) 1

theorem norm_discCentre (n : ℕ) : ‖discCentre n‖ = 4 * (n : ℝ) := by
  simp [discCentre]

theorem modelClosedDisc_pairwise_disjoint :
    Pairwise (fun i j => Disjoint (modelClosedDisc i) (modelClosedDisc j)) := by
  have H : ∀ i j : ℕ, i < j → Disjoint (modelClosedDisc i) (modelClosedDisc j) := by
    intro i j hij
    apply closedBall_disjoint_closedBall
    have hc : (i : ℝ) + 1 ≤ j := by exact_mod_cast Nat.succ_le_of_lt hij
    have he : dist (discCentre i) (discCentre j) = 4 * ((j : ℝ) - i) := by
      rw [dist_eq_norm, norm_sub_rev]
      have heq : discCentre j - discCentre i = ((4 * ((j : ℝ) - i) : ℝ) : ℂ) := by
        simp [discCentre]
        ring
      rw [heq, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    rw [he]
    linarith
  intro i j hij
  rcases hij.lt_or_gt with h | h
  · exact H i j h
  · exact (H j i h).symm

theorem modelClosedDisc_escape :
    ∀ R : ℝ, ∀ᶠ n in atTop, ∀ z ∈ modelClosedDisc n, R < ‖z‖ := by
  intro R
  have hn : Tendsto (fun n : ℕ => 4 * (n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 4)
  filter_upwards [hn.eventually (eventually_gt_atTop (R+1))] with n hn z hz
  have hd : ‖z - discCentre n‖ ≤ 1 := by simpa [modelClosedDisc, dist_eq_norm] using hz
  have ht := norm_le_norm_sub_add (discCentre n) z
  rw [norm_sub_rev, norm_discCentre] at ht
  linarith

noncomputable def translatedBlaschke (B : ℕ → FunctionTheory.FiniteBlaschkeProduct)
    (n : ℕ) (z : ℂ) : ℂ :=
  (B n).eval (z - discCentre n) + discCentre (n+1)

/-- Translated positive-degree Blaschke products supply open holomorphic
models on actual neighbourhoods of the closed discs. -/
theorem exists_blaschke_model_domains (B : ℕ → FunctionTheory.FiniteBlaschkeProduct) :
    ∃ U : ℕ → Set ℂ,
      (∀ n, IsOpen (U n)) ∧
      (∀ n, modelClosedDisc n ⊆ U n) ∧
      (∀ n, FunctionTheory.IsHolomorphicFunctionOn (U n)
        (fun z => translatedBlaschke B n z)) ∧
      (∀ n, IsOpenMap (fun z : U n => translatedBlaschke B n z)) ∧
      (∀ n, MapsTo (translatedBlaschke B n) (modelClosedDisc n) (modelClosedDisc (n+1))) ∧
      ∀ n, MapsTo (translatedBlaschke B n)
        (frontier (modelClosedDisc n)) (frontier (modelClosedDisc (n+1))) := by
  choose r hr han hopen using fun n => (B n).exists_open_holomorphic_neighborhood
  let U : ℕ → Set ℂ := fun n => ball (discCentre n) (r n)
  have hU : ∀ n, IsOpen (U n) := fun n => isOpen_ball
  have hKU : ∀ n, modelClosedDisc n ⊆ U n := fun n =>
    closedBall_subset_ball (hr n)
  have hA : ∀ n, AnalyticOnNhd ℂ (translatedBlaschke B n) (U n) := by
    intro n z hz
    have hz' : z - discCentre n ∈ ball (0 : ℂ) (r n) := by
      simpa [U, mem_ball, dist_eq_norm] using hz
    have ht : AnalyticAt ℂ (fun w : ℂ => w-discCentre n) z :=
      analyticAt_id.sub analyticAt_const
    exact ((han n _ hz').comp (f := fun w : ℂ => w-discCentre n) (x := z) ht).add analyticAt_const
  refine ⟨U, hU, hKU, fun n => FunctionTheory.isHolomorphicFunctionOn_restrict
    (hU n) (hA n).differentiableOn, ?_, ?_, ?_⟩
  · intro n
    rcases (hA n).is_constant_or_isOpen (convex_ball (discCentre n) (r n)).isPreconnected
      with hc | ho
    · obtain ⟨c,hc⟩ := hc
      have h0 : (B n).zero 0 + discCentre n ∈ U n := by
        simpa [U, mem_ball, dist_eq_norm] using ((B n).zero_lt_one 0).trans (hr n)
      have h1 : (1 : ℂ) + discCentre n ∈ U n := by
        simpa [U, mem_ball, dist_eq_norm] using hr n
      have he := (hc _ h0).trans (hc _ h1).symm
      simp only [translatedBlaschke, add_sub_cancel_right, FunctionTheory.FiniteBlaschkeProduct.eval_zero,
        zero_add] at he
      have hzero : (B n).eval 1 = 0 := by linear_combination -he
      have hh := (B n).norm_eval_sphere (z := 1) (by simp)
      simp only [hzero, norm_zero, zero_ne_one] at hh
    · intro s hs
      have ht := (hU n).isOpenMap_subtype_val s hs
      have him := ho (Subtype.val '' s) (by rintro z ⟨z,hz,rfl⟩; exact z.property) ht
      simpa only [image_image, Function.comp_def] using him
  · intro n z hz
    have hz' : z-discCentre n ∈ closedBall (0 : ℂ) 1 := by
      simpa [modelClosedDisc, mem_closedBall, dist_eq_norm] using hz
    have H := (B n).mapsTo_closedBall hz'
    simpa [translatedBlaschke, modelClosedDisc, mem_closedBall, dist_eq_norm] using H
  · intro n z hz
    have hz' : ‖z-discCentre n‖ = 1 := by
      simpa [modelClosedDisc, frontier_closedBall, mem_sphere, dist_eq_norm] using hz
    have H := (B n).norm_eval_sphere hz'
    simpa [translatedBlaschke, modelClosedDisc, frontier_closedBall, mem_sphere,
      dist_eq_norm] using H

end WanderingDynamics
