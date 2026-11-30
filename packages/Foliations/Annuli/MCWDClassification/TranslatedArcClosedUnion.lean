module
public import MCWDClassification.TranslatedArcCoordinateRange
public import Mathlib.Topology.Order.AtTopBotIxx
public import Mathlib.Order.Filter.AtTopBot.Archimedean

@[expose] public section
open Set Function Filter
open scoped Topology
namespace MCWDClassification

/-- Translated joining arcs form a locally finite family: their normalized
coordinate values lie in the integer intervals [n,n+1]. -/
theorem locallyFinite_translated_arcs_of_affine_coordinate
    {X : Type*} [TopologicalSpace X]
    (P : ℤ → Icc (0 : ℝ) 1 → X)
    (q : X → ℝ) (hq : Continuous q) (c t : ℝ) (ht : t ≠ 0)
    (hcoord : ∀ n s, q (P n s) = c + ((n : ℝ) + (s : ℝ)) * t) :
    LocallyFinite (fun n => range (P n)) := by
  have hbot : Tendsto (fun n : ℤ => (n : ℝ)) atBot atBot :=
    tendsto_intCast_atBot_iff.mpr tendsto_id
  have hbot1 : Tendsto (fun n : ℤ => (n : ℝ) + 1) atBot atBot := by
    apply tendsto_atBot.mpr
    intro b
    filter_upwards [hbot.eventually_le_atBot (b - 1)] with n hn
    linarith
  have hlf : LocallyFinite (fun n : ℤ => Icc (n : ℝ) ((n : ℝ) + 1)) :=
    locallyFinite_Icc_of_tendsto tendsto_intCast_atTop_atTop hbot1
  have hQ : Continuous (fun x => (q x - c) / t) :=
    (hq.sub continuous_const).div_const t
  apply (hlf.preimage_continuous hQ).subset
  intro n x hx
  obtain ⟨s, rfl⟩ := hx
  change (q (P n s) - c) / t ∈ Icc (n : ℝ) ((n : ℝ) + 1)
  rw [hcoord]
  have hnorm : (c + ((n : ℝ) + (s : ℝ)) * t - c) / t = (n : ℝ) + (s : ℝ) := by
    rw [add_sub_cancel_left, mul_div_cancel_right₀ _ ht]
  rw [hnorm]
  constructor <;> linarith [s.property.1, s.property.2]

/-- Compactness of each joining arc and local finiteness make the full
translated union closed in the ambient Hausdorff space. -/
theorem isClosed_translated_arc_union
    {X : Type*} [TopologicalSpace X] [T2Space X]
    (P : ℤ → Icc (0 : ℝ) 1 → X) (hP : ∀ n, Continuous (P n))
    (q : X → ℝ) (hq : Continuous q) (c t : ℝ) (ht : t ≠ 0)
    (hcoord : ∀ n s, q (P n s) = c + ((n : ℝ) + (s : ℝ)) * t) :
    IsClosed (⋃ n, range (P n)) :=
  (locallyFinite_translated_arcs_of_affine_coordinate P q hq c t ht hcoord).isClosed_iUnion
    (fun n => (isCompact_range (hP n)).isClosed)

/-- Closedness in the range-of-pairs formulation used by the coordinate
bijection lemmas. -/
theorem isClosed_translated_arc_range
    {X : Type*} [TopologicalSpace X] [T2Space X]
    (P : ℤ → Icc (0 : ℝ) 1 → X) (hP : ∀ n, Continuous (P n))
    (q : X → ℝ) (hq : Continuous q) (c t : ℝ) (ht : t ≠ 0)
    (hcoord : ∀ n s, q (P n s) = c + ((n : ℝ) + (s : ℝ)) * t) :
    IsClosed (range (fun v : ℤ × Icc (0 : ℝ) 1 => P v.1 v.2)) := by
  have heq : range (fun v : ℤ × Icc (0 : ℝ) 1 => P v.1 v.2) = ⋃ n, range (P n) := by
    ext x
    simp only [mem_range, mem_iUnion, Prod.exists]
  rw [heq]
  exact isClosed_translated_arc_union P hP q hq c t ht hcoord

end MCWDClassification
