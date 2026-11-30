module
public import Mathlib.Order.Disjointed
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap

@[expose] public section
noncomputable section
open Set Function MeasureTheory
open scoped Topology ENNReal
namespace MCWDClassification

/-- A genuine finite measurable cover CONSTRUCTS subordinate disjoint
measurable source pieces and their exact finite integral decomposition.
Neither a source partition nor its integral identity is assumed. -/
theorem exists_finite_measurable_angular_partition
    {ι : Type*} [Fintype ι] (S : Set ℝ) (hS : MeasurableSet S)
    (U : ι → Set ℝ) (hU : ∀ i, MeasurableSet (U i))
    (hcover : S ⊆ ⋃ i, U i) :
    ∃ A : ι → Set ℝ,
      (∀ i, MeasurableSet (A i)) ∧ (∀ i, A i ⊆ S ∩ U i) ∧
      Pairwise (Disjoint on A) ∧ (⋃ i, A i) = S ∧
      ∀ φ : ℝ → ℝ≥0∞, (∫⁻ t in S, φ t) = ∑ i, ∫⁻ t in A i, φ t := by
  classical
  rcases isEmpty_or_nonempty ι with hι | hι
  · let := hι
    have hSE : S = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro t ht
      have hh := hcover ht
      simp only [iUnion_of_empty, mem_empty_iff_false] at hh
    refine ⟨fun _ => ∅, ?_⟩
    simp [hSE]
  let := hι
  have hcard : Fintype.card ι ≠ 0 := Fintype.card_ne_zero
  let : NeZero (Fintype.card ι) := ⟨hcard⟩
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let B : Fin (Fintype.card ι) → Set ℝ := fun i => S ∩ U (e.symm i)
  let P := disjointed B
  have hBm (i : Fin (Fintype.card ι)) : MeasurableSet (B i) := hS.inter (hU _)
  have hPm (i : Fin (Fintype.card ι)) : MeasurableSet (P i) := by
    exact disjointedRec (f := B) (p := MeasurableSet)
      (fun {t j} ht => ht.diff (hBm j)) (hBm i)
  let A : ι → Set ℝ := fun i => P (e i)
  have hAm (i : ι) : MeasurableSet (A i) := hPm _
  have hAs (i : ι) : A i ⊆ S ∩ U i := by
    have hh := disjointed_le B (e i)
    simpa only [B, e.symm_apply_apply] using hh
  have hAd : Pairwise (Disjoint on A) := fun i j hij =>
    disjoint_disjointed B (e.injective.ne hij)
  have hAc : (⋃ i, A i) = S := by
    apply Subset.antisymm
    · exact iUnion_subset (fun i => (hAs i).trans inter_subset_left)
    · intro t ht
      obtain ⟨i, hti⟩ := mem_iUnion.mp (hcover ht)
      have htB : t ∈ ⋃ j, B j := mem_iUnion.mpr ⟨e i, ht, by simpa using hti⟩
      rw [← iUnion_disjointed] at htB
      obtain ⟨j, htj⟩ := mem_iUnion.mp htB
      exact mem_iUnion.mpr ⟨e.symm j, by simpa only [A, e.apply_symm_apply] using htj⟩
  refine ⟨A, hAm, hAs, hAd, hAc, ?_⟩
  intro φ
  calc
    (∫⁻ t in S, φ t) = ∫⁻ t in ⋃ i, A i, φ t := by rw [hAc]
    _ = ∑ i, ∫⁻ t in A i, φ t := by rw [lintegral_iUnion hAm hAd φ, tsum_fintype]

/-- The two ORIGINAL angular seam endpoints are null; keeping them in the
compact chart-selection carrier does not alter any restricted nonnegative
angular integral. No neighbourhood of either endpoint is discarded. -/
theorem angular_closed_open_seam_lintegral_eq
    (S : Set ℝ) (φ : ℝ → ℝ≥0∞) :
    (∫⁻ t in S ∩ Icc (-Real.pi) Real.pi, φ t) =
      ∫⁻ t in S ∩ Ioo (-Real.pi) Real.pi, φ t := by
  apply setLIntegral_congr
  filter_upwards [(Ioo_ae_eq_Icc (μ := (volume : Measure ℝ))
    (a := -Real.pi) (b := Real.pi))] with t ht
  exact congrArg (fun p : Prop => t ∈ S ∧ p) ht.symm

end MCWDClassification

