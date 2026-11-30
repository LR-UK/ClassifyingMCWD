module
public import MCWDClassification.FiniteMultiplicityLayerCake
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Card
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic
@[expose] public section
noncomputable section
open Set MeasureTheory
open scoped ENNReal BigOperators
namespace MCWDClassification

/-- A finite superlevel interval counts exactly the excess above the central
edge value. This is the finite level count used for EACH side separately. -/
theorem layer_side_interval_count (base value N : ℕ)
    (_hbase : base ≤ value) (hN : value ≤ N) :
    (∑ j ∈ Finset.range N,if base < j+1 ∧ j+1 ≤ value then (1 : ℕ) else 0) =
      value-base := by
  have heq : (Finset.range N).filter (fun j => base < j+1 ∧ j+1 ≤ value) =
      Finset.Ico base value := by
    ext j
    simp only [Finset.mem_filter,Finset.mem_range,Finset.mem_Ico]
    omega
  rw [Finset.sum_boole,heq]
  simp

/-- A missing target edge has TWO separately counted occupied sides.
If both sectors belong to a layer while the edge itself does not, both
summands are one; summing all levels gives the sum of the two excesses. -/
theorem missing_edge_two_side_layer_count (base left right N : ℕ)
    (hleft : base ≤ left) (hright : base ≤ right) (hLN : left ≤ N) (hRN : right ≤ N) :
    (∑ j ∈ Finset.range N,
      ((if base < j+1 ∧ j+1 ≤ left then (1 : ℕ) else 0) +
       (if base < j+1 ∧ j+1 ≤ right then (1 : ℕ) else 0))) =
      (left-base)+(right-base) := by
  rw [Finset.sum_add_distrib,layer_side_interval_count base left N hleft hLN,
    layer_side_interval_count base right N hright hRN]

/-- The SAME canonical extended-natural superlevels, with arbitrary ENNReal
weight, preserve the two side incidences. Finite bounds are proved BEFORE
converting counts to naturals; infinite weights remain valid. -/
theorem bounded_canonical_two_side_mass
    (base left right : ℕ∞) (N : ℕ) (hbase : base ≤ (N : ℕ∞))
    (hleft : left ≤ (N : ℕ∞)) (hright : right ≤ (N : ℕ∞))
    (hbl : base ≤ left) (hbr : base ≤ right) (w : ℝ≥0∞) :
    (∑ j ∈ Finset.range N,
      ((if ¬ (j+1 : ℕ∞) ≤ base ∧ (j+1 : ℕ∞) ≤ left then w else 0) +
       (if ¬ (j+1 : ℕ∞) ≤ base ∧ (j+1 : ℕ∞) ≤ right then w else 0))) =
      (((left.toNat-base.toNat)+(right.toNat-base.toNat) : ℕ) : ℝ≥0∞)*w := by
  have hbfin : base ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top N) hbase
  have hlfin : left ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top N) hleft
  have hrfin : right ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top N) hright
  lift base to ℕ using hbfin with b
  lift left to ℕ using hlfin with l
  lift right to ℕ using hrfin with r
  have hLN : l ≤ N := ENat.natCast_le_natCast.mp hleft
  have hRN : r ≤ N := ENat.natCast_le_natCast.mp hright
  have hBL : b ≤ l := ENat.natCast_le_natCast.mp hbl
  have hBR : b ≤ r := ENat.natCast_le_natCast.mp hbr
  have hcmp (j m : ℕ) : ((j+1 : ℕ∞) ≤ (m : ℕ∞)) ↔ j+1 ≤ m := by
    rw [← Nat.cast_add_one,ENat.natCast_le_natCast]
  simp_rw [hcmp,not_le]
  simp only [ENat.toNat_natCast]
  have hweighted (p : ℕ → Prop) [DecidablePred p] :
      (∑ j ∈ Finset.range N,if p j then w else 0) =
        ((∑ j ∈ Finset.range N,if p j then (1 : ℕ) else 0 : ℕ) : ℝ≥0∞)*w := by
    rw [Nat.cast_sum,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    split_ifs <;> simp
  rw [Finset.sum_add_distrib,hweighted,hweighted,
    layer_side_interval_count b l N hBL hLN,layer_side_interval_count b r N hBR hRN,
    Nat.cast_add,add_mul]

/-- Canonical two-sided level masses integrate to the actual pointwise side
excess. This is an integral ACCOUNTING theorem; the geometric identification
with source-edge length is a separate obligation. No separator, Euler or
final relative-length identity is a premise. -/
theorem integral_canonical_two_side_mass
    {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (base left right : X → ℕ∞)
    (hb : Measurable (fun x => (base x : ℝ≥0∞)))
    (hl : Measurable (fun x => (left x : ℝ≥0∞)))
    (hr : Measurable (fun x => (right x : ℝ≥0∞)))
    (N : ℕ) (hN : ∀ x,base x ≤ (N : ℕ∞) ∧ left x ≤ (N : ℕ∞) ∧ right x ≤ (N : ℕ∞))
    (hord : ∀ x,base x ≤ left x ∧ base x ≤ right x)
    (w : X → ℝ≥0∞) (hw : Measurable w) :
    (∑ j ∈ Finset.range N,∫⁻ x,
      ((if ¬ (j+1 : ℕ∞) ≤ base x ∧ (j+1 : ℕ∞) ≤ left x then w x else 0) +
       (if ¬ (j+1 : ℕ∞) ≤ base x ∧ (j+1 : ℕ∞) ≤ right x then w x else 0)) ∂μ) =
      ∫⁻ x,((((left x).toNat-(base x).toNat)+((right x).toNat-(base x).toNat) : ℕ) : ℝ≥0∞)*w x ∂μ := by
  classical
  have hlevels (j : ℕ) (m : X → ℕ∞) (hm : Measurable (fun x => (m x : ℝ≥0∞))) :
      MeasurableSet {x | (j+1 : ℕ∞) ≤ m x} := by
    have heq : {x | (j+1 : ℕ∞) ≤ m x} =
        {x | ((j+1 : ℕ∞) : ℝ≥0∞) ≤ (m x : ℝ≥0∞)} := by ext x;exact ENat.toENNReal_le.symm
    rw [heq]
    exact measurableSet_le measurable_const hm
  have hs (j : ℕ) (m : X → ℕ∞) (hm : Measurable (fun x => (m x : ℝ≥0∞))) :
      Measurable (fun x => if ¬ (j+1 : ℕ∞) ≤ base x ∧ (j+1 : ℕ∞) ≤ m x then w x else 0) := by
    apply Measurable.ite _ hw measurable_const
    exact (hlevels j base hb).compl.inter (hlevels j m hm)
  have hsum := lintegral_finsetSum (μ := μ) (Finset.range N)
    (fun j _ => (hs j left hl).add (hs j right hr))
  simp only [Pi.add_apply] at hsum
  rw [←hsum]
  apply lintegral_congr
  intro x
  have hh := bounded_canonical_two_side_mass (base x) (left x) (right x) N
    (hN x).1 (hN x).2.1 (hN x).2.2 (hord x).1 (hord x).2 (w x)
  exact hh
end MCWDClassification
