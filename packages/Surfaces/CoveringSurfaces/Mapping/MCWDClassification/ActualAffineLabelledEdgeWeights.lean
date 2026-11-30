module
public import MCWDClassification.UniqueOriginalLabelWeights
public import MCWDClassification.MeromorphicNativeBoundaryCoverageTrace
@[expose] public section
noncomputable section
open Set Function Metric MeasureTheory Schoenflies
open scoped Graph Topology ENNReal BigOperators
attribute [local instance] Classical.propDecidable
namespace MCWDClassification

/-- Choose ONE global ORIGINAL-edge weight from the uniquely labelled
ACTUAL affine test-image fractions. Every denominator is positive finite,
all numerators finite and all weights lie in [0,1], derived for the original
speed/interval. The same weight rewrites every native graph incidence mean;
no label map, weight compatibility or numerical weight bound is supplied.
The test family is fixed before sourcepiece/vertex/retained-graph choices. -/
theorem exists_actual_original_affine_edge_weights
    {α ι : Type*} [Nonempty ι]
    (f : ℂ → ℂ) (H : ℂ ≃ₜ Plane)
    (F : Finset (Set Plane)) (T : ι → Finset (Set Plane))
    (hlabels : ∀ e ∈ F,∃! i,e ∈ T i)
    (ζ d : ι → ℂ) (r : ι → ℝ) (hd : ∀ i,d i ≠ 0) (hr : ∀ i,0 < r i) :
    let D := fun i => affineSphericalTrace (ζ i) (d i) (Icc (-r i) (r i)) univ
    (∀ i,0 < D i ∧ D i ≠ ∞) ∧
    (∀ i e,affineSphericalTrace (ζ i) (d i) (Icc (-r i) (r i)) (f '' (H.symm '' e)) ≠ ∞) ∧
    ∃ (label : Set Plane → ι) (w : Set Plane → ℝ),
      (∀ e ∈ F,e ∈ T (label e)) ∧
      (∀ e ∈ F,∀ i,e ∈ T i ↔ label e = i) ∧
      (∀ e,e ∉ F → w e = 0) ∧
      (∀ i,∀ e ∈ F,e ∈ T i → w e =
        (affineSphericalTrace (ζ i) (d i) (Icc (-r i) (r i)) (f '' (H.symm '' e))).toReal/(D i).toReal) ∧
      (∀ e,0 ≤ w e ∧ w e ≤ 1) ∧
      ∀ (G : Graph α (Set Plane)) [G.Finite],E(G) = (F : Set (Set Plane)) →
        ∀ x i,(∑ e ∈ G.edgeFinset.filter (fun e => G.Inc e x ∧ label e = i),w e) =
          ∑ e ∈ (T i).filter (fun e => G.Inc e x),
            (affineSphericalTrace (ζ i) (d i) (Icc (-r i) (r i)) (f '' (H.symm '' e))).toReal/(D i).toReal := by
  classical
  dsimp only
  let D := fun i => affineSphericalTrace (ζ i) (d i) (Icc (-r i) (r i)) univ
  let κ := fun i e => (affineSphericalTrace (ζ i) (d i) (Icc (-r i) (r i)) (f '' (H.symm '' e))).toReal/(D i).toReal
  have hD (i : ι) : 0 < D i ∧ D i ≠ ∞ := affine_full_interval_trace_pos_finite (ζ i) (d i) (hd i) (hr i)
  have hle (i : ι) (e : Set Plane) :
      affineSphericalTrace (ζ i) (d i) (Icc (-r i) (r i)) (f '' (H.symm '' e)) ≤ D i :=
    affineSphericalTrace_mono _ _ _ (subset_univ _)
  have hfin (i : ι) (e : Set Plane) :
      affineSphericalTrace (ζ i) (d i) (Icc (-r i) (r i)) (f '' (H.symm '' e)) ≠ ∞ :=
    ne_top_of_le_ne_top (hD i).2 (hle i e)
  have hκ (i : ι) (e : Set Plane) : 0 ≤ κ i e ∧ κ i e ≤ 1 := by
    refine ⟨div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg,?_⟩
    exact (div_le_one (ENNReal.toReal_pos (hD i).1.ne' (hD i).2)).mpr
      (ENNReal.toReal_mono (hD i).2 (hle i e))
  obtain ⟨label,w,hl,hli,hzero,hw,hbounds⟩ := exists_unique_original_label_weights F T hlabels κ
    (fun i e _ _ => hκ i e)
  refine ⟨hD,hfin,label,w,hl,hli,hzero,hw,hbounds,?_⟩
  intro G inst hEF x i
  exact graph_original_selected_weight_label_mean G F T hEF label w κ hli hw x i
end MCWDClassification
