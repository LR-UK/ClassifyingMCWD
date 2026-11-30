module
public import MCWDClassification.ActualPolygonalNetworkNull
public import MCWDClassification.MeromorphicNullImageSphericalArea
public import MCWDClassification.FiniteActualSourcePieceAreaPartition
public import MCWDClassification.BoundedSphericalTargetArea
@[expose] public section
noncomputable section
open Set Function Filter Metric MeasureTheory
open scoped Topology ENNReal BigOperators
namespace WanderingDynamics.PlaneMeromorphicMap
/-- SAME-radius exact area aggregation over the ACTUAL finite sourcepiece
family. The lifted polygonal network is proved weighted-null; component
partition, actual target cells, target area positivity/finiteness, and the
conservative normalized-area bound are DERIVED, not application premises. -/
theorem forwardComponent_native_piece_area_aggregation
    {ι : Type*} [Fintype ι] (f : PlaneMeromorphicMap)
    (hn : ¬ ∃ c,∀ w,f.representative w = c) {z : ℂ} (hz : z ∈ f.fatouSet) (n : ℕ)
    {Ω : Set ℂ} (hΩ : IsOpen Ω) (hΩk : IsCompact (closure Ω))
    (hΩV : closure Ω ⊆ f.forwardComponent z (n+1)) (a : ℂ) (R : ℝ)
    (A : ι → Set ℂ)
    (hpoly : ∀ i,Schoenflies.IsPolygonal (EremenkosConjecture.complexPlaneHomeomorph '' A i)) :
    let U := (f.forwardComponent z n : Set ℂ)
    let C := connectedComponentIn ((U ∩ f.representative ⁻¹' Ω) ∩ ball 0 R) a
    let K := closure C ∩ f.representative ⁻¹' (⋃ i,A i)
    let P := connectedComponentIn (C \ K) '' (C \ K)
    let δ := NoWanderingDomains.sphericalDeriv (FunctionTheory.meromorphicSphereValue f.representative)
    let σ := fun y : ℂ => ENNReal.ofReal (4/(1+‖y‖^2)^2)
    ∀ hP : P.Finite,letI := hP.fintype
      ∃ (x : P → ℂ) (Δ : P → TopologicalSpace.Opens ℂ),
        (∀ D,x D ∈ C \ K ∧ connectedComponentIn (C \ K) (x D) = D.val) ∧
        (∀ D,(Δ D : Set ℂ) = connectedComponentIn (Ω \ ⋃ i,A i) (f.representative (x D)) ∧
          IsConnected (Δ D : Set ℂ) ∧ (Δ D : Set ℂ) ⊆ Ω) ∧
        (∫⁻ z in K,ENNReal.ofReal (δ z^2)) = 0 ∧
        (∫⁻ z in C,ENNReal.ofReal (δ z^2)) = ∑ D : P,∫⁻ z in D.val,ENNReal.ofReal (δ z^2) ∧
        (∀ D : P,IntegrableOn (fun z => δ z^2) D.val ∧ 0 ≤ ∫ z in D.val,δ z^2) ∧
        (∫ z in C,δ z^2) = ∑ D : P,∫ z in D.val,δ z^2 ∧
        (∀ D : P,0 < ∫⁻ y in (Δ D : Set ℂ),σ y ∧
          (∫⁻ y in (Δ D : Set ℂ),σ y) ≠ ∞ ∧
          (∫⁻ y in (Δ D : Set ℂ),σ y) ≤ ∫⁻ y in Ω,σ y) ∧
        (∫ z in C,δ z^2) ≤ (∫⁻ y in Ω,σ y).toReal *
          ∑ D : P,(∫ z in D.val,δ z^2)/(∫⁻ y in (Δ D : Set ℂ),σ y).toReal := by
  classical
  dsimp only
  intro hP
  let := hP.fintype
  let U := (f.forwardComponent z n : Set ℂ)
  let C := connectedComponentIn ((U ∩ f.representative ⁻¹' Ω) ∩ ball 0 R) a
  let K := closure C ∩ f.representative ⁻¹' (⋃ i,A i)
  let P := connectedComponentIn (C \ K) '' (C \ K)
  let δ := NoWanderingDomains.sphericalDeriv (FunctionTheory.meromorphicSphereValue f.representative)
  let σ := fun y : ℂ => ENNReal.ofReal (4/(1+‖y‖^2)^2)
  let H := EremenkosConjecture.complexPlaneHomeomorph
  have hAc (i : ι) : IsClosed (A i) := by
    have he : H.symm '' (H '' A i) = A i := by simp only [image_image,H.symm_apply_apply,image_id']
    rw [←he]
    exact ((hpoly i).isCompact.image H.symm.continuous).isClosed
  have hA : IsClosed (⋃ i,A i) := isClosed_iUnion_of_finite hAc
  have hC : IsOpen C := ((f.forwardComponent_target_preimage_isOpen hz n hΩ).inter isOpen_ball).connectedComponentIn
  obtain ⟨_hCk,hCreg,hCint⟩ := f.forwardComponent_compact_target_radial_cut_area hn hz n Ω hΩk hΩV a R
  have hK : IsClosed K := (f.analyticOnNhd_regularSet.continuousOn.mono hCreg).preimage_isClosed_of_isClosed isClosed_closure hA
  have hKzero := f.forwardComponent_compact_network_spherical_area_zero hn hz n hΩk hΩV a R (⋃ i,A i) hA
    (MCWDClassification.complex_finite_polygonal_network_volume_zero A hpoly)
  obtain ⟨hparts,_hpair,_hcover,hAreaF⟩ := MCWDClassification.finite_open_cut_components_weighted_integral
    hC hK hP (fun z => ENNReal.ofReal (δ z^2)) hKzero
  have hbase (D : P) : ∃ x,x ∈ C \ K ∧ connectedComponentIn (C \ K) x = D.val := D.property
  choose x hx hxD using hbase
  have hpdata (D : P) := f.forwardComponent_network_piece_compact_regular_trace_data hn hz n hΩ hΩk hΩV a R
    (⋃ i,A i) hA (x D) (hx D)
  choose DO Δ hDO hΔ _hDc hΔc _hDk _hDreg _hDU _hm using hpdata
  have hDVal (D : P) : (DO D : Set ℂ) = D.val := (hDO D).trans (hxD D)
  have hΔΩ (D : P) : (Δ D : Set ℂ) ⊆ Ω := by
    rw [hΔ D]
    exact (connectedComponentIn_subset _ _).trans sdiff_subset
  have hΔk (D : P) : IsCompact (closure (Δ D : Set ℂ)) :=
    hΩk.of_isClosed_subset isClosed_closure (closure_mono (hΔΩ D))
  have hTarget (D : P) : 0 < ∫⁻ y in (Δ D : Set ℂ),σ y ∧
      (∫⁻ y in (Δ D : Set ℂ),σ y) ≠ ∞ ∧ (∫⁻ y in (Δ D : Set ℂ),σ y) ≤ ∫⁻ y in Ω,σ y := by
    obtain ⟨hp,hf⟩ := MCWDClassification.bounded_open_spherical_area_pos_finite (Δ D).isOpen (hΔc D).nonempty (hΔk D)
    exact ⟨hp,hf.ne,lintegral_mono_set (hΔΩ D)⟩
  have hArea : (∫⁻ z in C,ENNReal.ofReal (δ z^2)) = ∑ D : P,∫⁻ z in D.val,ENNReal.ofReal (δ z^2) := by
    exact hAreaF.trans (Finset.sum_subtype hP.toFinset (fun _ => Set.mem_toFinset) (fun D => ∫⁻ z in D,ENNReal.ofReal (δ z^2)))
  have hIntC : IntegrableOn (fun z => δ z^2) C := hCint.mono_set subset_closure
  have hICeq : ENNReal.ofReal (∫ z in C,δ z^2) = ∫⁻ z in C,ENNReal.ofReal (δ z^2) :=
    ofReal_integral_eq_lintegral_ofReal hIntC (ae_of_all _ (fun _ => sq_nonneg _))
  have hfiniteC : (∫⁻ z in C,ENNReal.ofReal (δ z^2)) ≠ ∞ := by rw [←hICeq];exact ENNReal.ofReal_ne_top
  have hInt (D : P) : IntegrableOn (fun z => δ z^2) D.val := hIntC.mono_set
    ((hparts D.val (hP.mem_toFinset.mpr D.property)).2.2.trans sdiff_subset)
  have hIDeq (D : P) : ENNReal.ofReal (∫ z in D.val,δ z^2) = ∫⁻ z in D.val,ENNReal.ofReal (δ z^2) :=
    ofReal_integral_eq_lintegral_ofReal (hInt D) (ae_of_all _ (fun _ => sq_nonneg _))
  have hFiniteD (D : P) : (∫⁻ z in D.val,ENNReal.ofReal (δ z^2)) ≠ ∞ := by rw [←hIDeq D];exact ENNReal.ofReal_ne_top
  have hNonneg (D : P) : 0 ≤ ∫ z in D.val,δ z^2 := integral_nonneg (fun _ => sq_nonneg _)
  have hRealArea : (∫ z in C,δ z^2) = ∑ D : P,∫ z in D.val,δ z^2 := by
    calc
      _ = (∫⁻ z in C,ENNReal.ofReal (δ z^2)).toReal := by rw [←hICeq,ENNReal.toReal_ofReal (integral_nonneg (fun _ => sq_nonneg _))]
      _ = (∑ D : P,∫⁻ z in D.val,ENNReal.ofReal (δ z^2)).toReal := congrArg ENNReal.toReal hArea
      _ = ∑ D : P,(∫⁻ z in D.val,ENNReal.ofReal (δ z^2)).toReal := ENNReal.toReal_sum (fun D _ => hFiniteD D)
      _ = _ := by apply Finset.sum_congr rfl;intro D _;rw [←hIDeq D,ENNReal.toReal_ofReal (hNonneg D)]
  have hΩfin : (∫⁻ y in Ω,σ y) ≠ ∞ := by
    have hvol : volume Ω ≠ ∞ := ne_top_of_le_ne_top hΩk.measure_lt_top.ne (measure_mono subset_closure)
    apply ne_top_of_le_ne_top (ENNReal.mul_ne_top (by norm_num : (4 : ℝ≥0∞) ≠ ∞) hvol)
    calc
      _ ≤ ∫⁻ _y in Ω,(4 : ℝ≥0∞) := lintegral_mono (fun y => (MCWDClassification.unit_spherical_plane_density_pos_le_four y).2)
      _ = _ := by rw [lintegral_const,Measure.restrict_apply_univ]
  refine ⟨x,Δ,fun D => ⟨hx D,hxD D⟩,fun D => ⟨hΔ D,hΔc D,hΔΩ D⟩,hKzero,hArea,
    fun D => ⟨hInt D,hNonneg D⟩,hRealArea,hTarget,?_⟩
  rw [hRealArea,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro D _hD
  have hpos : 0 < (∫⁻ y in (Δ D : Set ℂ),σ y).toReal :=
    ENNReal.toReal_pos (hTarget D).1.ne' (hTarget D).2.1
  have hle : (∫⁻ y in (Δ D : Set ℂ),σ y).toReal ≤ (∫⁻ y in Ω,σ y).toReal :=
    ENNReal.toReal_mono hΩfin (hTarget D).2.2
  calc
    _ = (∫⁻ y in (Δ D : Set ℂ),σ y).toReal *
        ((∫ z in D.val,δ z^2)/(∫⁻ y in (Δ D : Set ℂ),σ y).toReal) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hle (div_nonneg (hNonneg D) hpos.le)
end WanderingDynamics.PlaneMeromorphicMap
