module
public import MCWDClassification.SurfaceChartDiskRetractionBridge
public import MCWDClassification.ChartDiskDeformationProperties
public import MCWDClassification.FiniteStationaryDeformations

@[expose] public section
set_option backward.isDefEq.respectTransparency false
open Set Function Metric
open scoped Topology ContinuousMap
noncomputable section
namespace MCWDClassification
open DifferentialGeometry.Topology

/-- The actual finite disjoint surface chart-disc family retracts
through a covering of the punctured ambient subspace. Each retained
set is preserved by all the other supported radial deformations, so
the full finite family is lifted together. -/
theorem finite_surface_chart_disc_covering_puncture_retraction
    {N E ι : Type*} [TopologicalSpace N] [ChartedSpace ℂ N] [T2Space N]
    [TopologicalSpace E] [Finite ι]
    (X : Set N) (c : ι → N) (r : ι → ℝ) (hr : ∀ i, 0 < r i)
    (ht : ∀ i, closedBall (chartAt ℂ (c i) (c i)) (r i) ⊆ (chartAt ℂ (c i)).target)
    (hsub : ∀ i, (chartAt ℂ (c i)).symm ''
      closedBall (chartAt ℂ (c i) (c i)) (r i) ⊆ X)
    (hdis : Pairwise (Disjoint on fun i =>
      (chartAt ℂ (c i)).symm '' closedBall (chartAt ℂ (c i) (c i)) (r i)))
    (p : E → ↥(X \ range c)) (hp : IsCoveringMap p) :
    isHomotopyEquivInclusion
      (p ⁻¹' ((Subtype.val : ↥(X \ range c) → N) ⁻¹'
        (X \ ⋃ i, (chartAt ℂ (c i)).symm '' ball (chartAt ℂ (c i) (c i)) (r i))))
      (univ : Set E) := by
  classical
  let D := fun i => (chartAt ℂ (c i)).symm ''
    ball (chartAt ℂ (c i) (c i)) (r i)
  let K := fun i => (chartAt ℂ (c i)).symm ''
    closedBall (chartAt ℂ (c i) (c i)) (r i)
  let B := X \ range c
  have hcD (i : ι) : c i ∈ D i :=
    (surface_chart_disc_closure_frontier (c i) (r i) (hr i) (ht i)).2.1
  have hDK (i : ι) : D i ⊆ K i := image_mono ball_subset_closedBall
  have hcK (i : ι) : c i ∈ K i := hDK i (hcD i)
  have hcontain (i : ι) : K i \ {c i} ⊆ B := by
    rintro x ⟨hxK, hxc⟩
    refine ⟨hsub i hxK, ?_⟩
    rintro ⟨j, rfl⟩
    by_cases hji : j = i
    · subst j
      exact hxc (mem_singleton _)
    · exact disjoint_left.mp (hdis (Ne.symm hji)) hxK (hcK j)
  have hcnot (i : ι) : c i ∉ B := fun h => h.2 ⟨i, rfl⟩
  have hchoice (i : ι) : ∃ H : C(unitInterval × B, B),
      (∀ y, H (0, y) = y) ∧
      (∀ y, (H (1, y)).val ∉ D i) ∧
      (∀ t y, y.val ∉ D i → H (t, y) = y) ∧
      (∀ j t y, y.val ∉ D j → (H (t, y)).val ∉ D j) := by
    obtain ⟨R, e, he, hRange, hInt, hcenter⟩ :=
      exists_surface_chart_disc_chartDisk (c i) (r i) (hr i) (ht i)
    let := R
    have hB₁ : e '' {v : Disk 2 | 0 < ‖(v : EuclideanSpace ℝ (Fin 2))‖} ⊆ B := by
      rintro x ⟨v, hv, rfl⟩
      apply hcontain i
      refine ⟨hRange.subset ⟨v, rfl⟩, ?_⟩
      intro heq
      have hv0 : v = diskCenter 2 := he.injective (heq.trans hcenter.symm)
      change 0 < ‖(v : EuclideanSpace ℝ (Fin 2))‖ at hv
      rw [hv0, coe_diskCenter, norm_zero] at hv
      exact lt_irrefl 0 hv
    have hB₂ : Disjoint B (e '' {v : Disk 2 | ‖(v : EuclideanSpace ℝ (Fin 2))‖ ≤ 0}) := by
      rw [disjoint_left]
      rintro x hx ⟨v, hv, rfl⟩
      have hv0 : v = diskCenter 2 := Subtype.ext (norm_le_zero_iff.mp hv)
      apply hcnot i
      simpa only [hv0, hcenter] using hx
    obtain ⟨hcont, h0, h1, hpresB, _⟩ :=
      chartDisk_annulusHomotopy_properties he (ρ := 0) le_rfl hB₁ hB₂
    have hcontB : Continuous (fun q : unitInterval × B =>
        he.annulusHomotopy (q.1, (q.2 : N))) :=
      hcont.comp_continuous (by fun_prop) (fun q => ⟨mem_univ _, q.2.property⟩)
    let H : C(unitInterval × B, B) :=
      ⟨fun q => ⟨he.annulusHomotopy (q.1, q.2), hpresB q.1 q.2 q.2.property⟩,
        hcontB.subtype_mk _⟩
    have hfixD (t : unitInterval) (y : B) (hy : y.val ∉ D i) : H (t, y) = y := by
      apply Subtype.ext
      exact he.annulusHomotopy_of_notMem_image_diskInterior t (fun h => hy (hInt.subset h))
    refine ⟨H, (fun y => Subtype.ext (h0 y y.property)), ?_, hfixD, ?_⟩
    · intro y hDy
      obtain ⟨v, hv, heq⟩ := hInt.symm.subset hDy
      have hvn : (v : EuclideanSpace ℝ (Fin 2)) ≠ 0 := by
        intro hv0
        have hev : e v = c i := (congrArg e (Subtype.ext hv0)).trans hcenter
        have hout : he.annulusHomotopy (1, (y : N)) = c i := heq.symm.trans hev
        exact hcnot i (hout ▸ (h1 y y.property).1)
      exact (h1 y y.property).2
        ⟨v, ⟨norm_pos_iff.mpr hvn, mem_diskInterior.mp hv⟩, heq⟩
    · intro j t y hy
      by_cases hji : j = i
      · subst j
        rw [hfixD t y hy]
        exact hy
      · change he.annulusHomotopy (t, (y : N)) ∉ D j
        by_cases hyK : y.val ∈ K i
        · obtain ⟨v, hev⟩ := hRange.symm.subset hyK
          have houtK : he.annulusHomotopy (t, (y : N)) ∈ K i := by
            rw [← hev, he.annulusHomotopy_apply]
            exact hRange.subset ⟨_, rfl⟩
          exact fun houtD => disjoint_left.mp (hdis (Ne.symm hji)) houtK (hDK j houtD)
        · have hyR : y.val ∉ range e := fun h => hyK (hRange.subset h)
          rw [he.annulusHomotopy_of_notMem t hyR]
          exact hy
  choose H h0 h1 hf hpAll using hchoice
  let A := fun i => {y : B | y.val ∉ D i}
  have hAeq : (⋂ i, A i) = (Subtype.val : B → N) ⁻¹' (X \ ⋃ i, D i) := by
    ext y
    constructor
    · intro hy
      refine ⟨y.property.1, ?_⟩
      intro hu
      obtain ⟨i, hDi⟩ := mem_iUnion.mp hu
      exact mem_iInter.mp hy i hDi
    · intro hy
      exact mem_iInter.mpr (fun i hDi => hy.2 (mem_iUnion.mpr ⟨i, hDi⟩))
  have hret := finite_stationary_deformations_covering_preimage p hp A H h0 h1 hpAll hf
  rwa [hAeq] at hret

#print axioms finite_surface_chart_disc_covering_puncture_retraction
end MCWDClassification
