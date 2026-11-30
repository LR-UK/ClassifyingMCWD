module
public import MCWDClassification.CountablePhysicalTargetPartition
public import MCWDClassification.MeasurablePhysicalChartPreimages
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
@[expose] public section
noncomputable section
open Set Function MeasureTheory
open scoped ENNReal
namespace MCWDClassification

/-- An ACTUAL countable target-chart partition induces matching disjoint
measurable source preimages and the exact source integral sum. No injectivity
of F is assumed: all source points over every physical target piece remain
in the corresponding source piece. The physical partition is constructed
here from the open cover, not a supplied partition conclusion. -/
theorem exists_countable_physical_chart_preimage_partition
    (Q : Set ℂ) (hQ : MeasurableSet Q) (U : Q → Set ℂ)
    (hU : ∀ y,IsOpen (U y)) (hpU : ∀ y : Q,y.val ∈ U y)
    (S : Set ℝ) (hS : MeasurableSet S) (F : ℝ → ℂ)
    (hF : ContinuousOn F S) (hmap : MapsTo F S Q) :
    ∃ c : Set Q,c.Countable ∧ ∃ D : c → Set ℂ,
      (∀ i,MeasurableSet (D i)) ∧ (∀ i,D i ⊆ Q ∩ U i.val) ∧
      Pairwise (Disjoint on D) ∧ (⋃ i,D i) = Q ∧
      let A := fun i : c => S ∩ F ⁻¹' D i
      (∀ i,MeasurableSet (A i)) ∧ Pairwise (Disjoint on A) ∧ (⋃ i,A i) = S ∧
      ∀ φ : ℝ → ℝ≥0∞,(∫⁻ t in S,φ t) = ∑' i : c,∫⁻ t in A i,φ t := by
  obtain ⟨c,hc,D,hDm,hDs,hDd,hDc⟩ :=
    exists_countable_physical_target_chart_partition Q hQ U hU hpU
  let := hc.to_subtype
  let A := fun i : c => S ∩ F ⁻¹' D i
  have hAm (i : c) : MeasurableSet (A i) :=
    continuousOn_measurable_relative_preimage hS hF (hDm i)
  have hAd : Pairwise (Disjoint on A) := by
    intro i j hij
    apply disjoint_left.mpr
    intro t hti htj
    exact disjoint_left.mp (hDd hij) hti.2 htj.2
  have hAc : (⋃ i,A i) = S := by
    ext t
    constructor
    · intro ht
      obtain ⟨i,hi⟩ := mem_iUnion.mp ht
      exact hi.1
    · intro ht
      have hFQ := hmap ht
      rw [← hDc] at hFQ
      obtain ⟨i,hi⟩ := mem_iUnion.mp hFQ
      exact mem_iUnion.mpr ⟨i,ht,hi⟩
  refine ⟨c,hc,D,hDm,hDs,hDd,hDc,hAm,hAd,hAc,?_⟩
  intro φ
  calc
    (∫⁻ t in S,φ t) = ∫⁻ t in ⋃ i,A i,φ t :=
      congrArg (fun T : Set ℝ => ∫⁻ t in T,φ t) hAc.symm
    _ = _ := lintegral_iUnion hAm hAd φ

end MCWDClassification
