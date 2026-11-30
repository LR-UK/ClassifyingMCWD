module
public import MCWDClassification.PhysicalAxisFiniteVertices
public import MCWDClassification.PhysicalEdgeCountableChartRegrouping
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
@[expose] public section
noncomputable section
open Set Filter Function MeasureTheory
open scoped Topology ENNReal
namespace MCWDClassification
/-- Regroup an actual countable Borel physical-chart partition over a
finite family of genuine embedded analytic open edges. The two matching
parameter partitions and integral decompositions are DERIVED. Finite
leftover physical vertices have derived null inverse-axis preimages;
they are not silently discarded. No length identity or layer data is input. -/
theorem countable_physical_integrals_eq_finite_ambient_edge_integrals
    {ι η : Type*} [Countable ι] [Fintype η] {S Q V : Set ℂ}
    (hQS : Q ⊆ S) (hV : V.Finite)
    (D : ι → Set ℂ) (hD : ∀ i,MeasurableSet (D i))
    (hDdis : Pairwise (Disjoint on D)) (hDcover : (⋃ i,D i) = Q)
    (c : ι → OpenPartialHomeomorph ℂ ℂ)
    (hc : ∀ i,AnalyticOnNhd ℂ (c i) (c i).source)
    (hci : ∀ i,AnalyticOnNhd ℂ (c i).symm (c i).target)
    (hSc : ∀ i,∀ z ∈ (c i).source,z ∈ S ↔ (c i z).re = 0)
    (hDsub : ∀ i,D i ⊆ Q ∩ (c i).source)
    (β : η → ℝ → ℂ) (a b : η → ℝ)
    (hβ : ∀ j,AnalyticOnNhd ℝ (β j) (Icc (a j) (b j)))
    (hd : ∀ j,∀ v ∈ Icc (a j) (b j),deriv (β j) v ≠ 0)
    (hi : ∀ j,InjOn (β j) (Icc (a j) (b j)))
    (hEdis : Pairwise (Disjoint on fun j => β j '' Ioo (a j) (b j)))
    (hEcover : (⋃ j,β j '' Ioo (a j) (b j)) = Q \ V) :
    let α := fun i => fun u : ℝ => (c i).symm ((u : ℂ)*Complex.I)
    let T := fun i => {u : ℝ | (u : ℂ)*Complex.I ∈ (c i).target} ∩ α i ⁻¹' D i
    ∀ W : ℂ → ℝ≥0∞,
      (∑' i,∫⁻ u in T i,W (α i u) * ENNReal.ofReal
        (2*‖deriv (α i) u‖/(1+‖α i u‖^2))) =
      ∑ j,∫⁻ v in Ioo (a j) (b j),W (β j v) * ENNReal.ofReal
        (2*‖deriv (β j) v‖/(1+‖β j v‖^2)) := by
  let α := fun i => fun u : ℝ => (c i).symm ((u : ℂ)*Complex.I)
  let J := fun i => {u : ℝ | (u : ℂ)*Complex.I ∈ (c i).target}
  let T := fun i => J i ∩ α i ⁻¹' D i
  let E := fun j => β j '' Ioo (a j) (b j)
  let P := fun i j => J i ∩ α i ⁻¹' (D i ∩ E j)
  have hEm (j : η) : MeasurableSet (E j) :=
    measurableSet_Ioo.image_of_continuousOn_injOn
      ((hβ j).continuousOn.mono Ioo_subset_Icc_self) ((hi j).mono Ioo_subset_Icc_self)
  have hES (j : η) : MapsTo (β j) (Ioo (a j) (b j)) S := by
    intro v hv
    have hh : β j v ∈ ⋃ j,E j := mem_iUnion.mpr ⟨j,v,hv,rfl⟩
    exact hQS (hEcover ▸ hh).1
  have hEc (j : η) : E j ⊆ ⋃ i,D i := by
    intro y hy
    have hh : y ∈ ⋃ j,E j := mem_iUnion.mpr ⟨j,hy⟩
    exact hDcover.symm ▸ (hEcover ▸ hh).1
  have hline : Continuous (fun u : ℝ => (u : ℂ)*Complex.I) := by fun_prop
  have hJm (i : ι) : MeasurableSet (J i) := ((c i).open_target.preimage hline).measurableSet
  have hαc (i : ι) : ContinuousOn (α i) (J i) := fun u hu =>
    (analytic_inverse_axis_parameter_at (c i) (hci i) hu).1.continuousAt.continuousWithinAt
  have hPm (i : ι) (j : η) : MeasurableSet (P i j) :=
    continuousOn_measurable_relative_preimage (hJm i) (hαc i) ((hD i).inter (hEm j))
  have hPd (i : ι) : Pairwise (Disjoint on P i) := by
    intro j k hjk
    apply disjoint_left.mpr
    intro u huj huk
    exact disjoint_left.mp (hEdis hjk) huj.2.2 huk.2.2
  have hPc (i : ι) : (⋃ j,P i j) = T i \ α i ⁻¹' V := by
    ext u
    constructor
    · intro hu
      obtain ⟨j,huj⟩ := mem_iUnion.mp hu
      have hh : α i u ∈ ⋃ j,E j := mem_iUnion.mpr ⟨j,huj.2.2⟩
      exact ⟨⟨huj.1,huj.2.1⟩,(hEcover ▸ hh).2⟩
    · intro hu
      have hh : α i u ∈ Q \ V := ⟨(hDsub i hu.1.2).1,hu.2⟩
      rw [← hEcover] at hh
      obtain ⟨j,hj⟩ := mem_iUnion.mp hh
      exact mem_iUnion.mpr ⟨j,hu.1.1,hu.1.2,hj⟩
  dsimp only
  intro W
  let ψ := fun i => fun u => W (α i u) * ENNReal.ofReal
    (2*‖deriv (α i) u‖/(1+‖α i u‖^2))
  have hrow (i : ι) : (∫⁻ u in T i,ψ i u) = ∑ j,∫⁻ u in P i j,ψ i u := by
    have htrim := (inverse_axis_finite_vertices_lintegral_invariant (c i) hV).2
      (T i) inter_subset_left (ψ i)
    calc
      (∫⁻ u in T i,ψ i u) = ∫⁻ u in T i \ α i ⁻¹' V,ψ i u := htrim
      _ = ∫⁻ u in ⋃ j,P i j,ψ i u := by rw [hPc i]
      _ = _ := by rw [lintegral_iUnion (hPm i) (hPd i),tsum_fintype]
  have hcol (j : η) :
      (∫⁻ v in Ioo (a j) (b j),W (β j v) * ENNReal.ofReal
        (2*‖deriv (β j) v‖/(1+‖β j v‖^2))) = ∑' i,∫⁻ u in P i j,ψ i u := by
    obtain ⟨_,_,_,_,hint⟩ := ambient_edge_countable_physical_chart_regrouping
      (hβ j) (hd j) (hi j) (hES j) D hD hDdis (hEc j) c hc hci hSc
      (fun i y hy => ⟨hQS (hDsub i hy).1,(hDsub i hy).2⟩)
    exact hint W
  calc
    (∑' i,∫⁻ u in T i,ψ i u) = ∑' i,∑ j,∫⁻ u in P i j,ψ i u := tsum_congr hrow
    _ = ∑ j,∑' i,∫⁻ u in P i j,ψ i u := by
      simpa only [tsum_fintype] using
        (ENNReal.tsum_comm (f := fun (i : ι) (j : η) => ∫⁻ u in P i j,ψ i u))
    _ = _ := Finset.sum_congr rfl (fun j _ => (hcol j).symm)

/-- Once the actual full-fibre count has been DERIVED constant on each
edge, finite natural weights factor out of its genuine ambient speed
integral. No measurability or finiteness premise on the speed is required. -/
theorem finite_ambient_edge_integrals_of_constant_natural_weight
    {η : Type*} [Fintype η] (β : η → ℝ → ℂ) (a b : η → ℝ)
    (W : ℂ → ℝ≥0∞) (m : η → ℕ)
    (hW : ∀ j,∀ v ∈ Ioo (a j) (b j),W (β j v) = (m j : ℝ≥0∞)) :
    (∑ j,∫⁻ v in Ioo (a j) (b j),W (β j v) * ENNReal.ofReal
      (2*‖deriv (β j) v‖/(1+‖β j v‖^2))) =
    ∑ j,(m j : ℝ≥0∞) * ∫⁻ v in Ioo (a j) (b j),ENNReal.ofReal
      (2*‖deriv (β j) v‖/(1+‖β j v‖^2)) := by
  apply Finset.sum_congr rfl
  intro j _
  calc
    (∫⁻ v in Ioo (a j) (b j),W (β j v) * ENNReal.ofReal
      (2*‖deriv (β j) v‖/(1+‖β j v‖^2))) =
      ∫⁻ v in Ioo (a j) (b j),(m j : ℝ≥0∞) * ENNReal.ofReal
        (2*‖deriv (β j) v‖/(1+‖β j v‖^2)) := by
          apply setLIntegral_congr_fun measurableSet_Ioo
          intro v hv
          dsimp only
          rw [hW j v hv]
    _ = _ := lintegral_const_mul' _ _ (by simp)
end MCWDClassification
