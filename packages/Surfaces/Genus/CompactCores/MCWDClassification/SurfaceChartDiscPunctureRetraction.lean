module
public import MCWDClassification.SurfaceChartDiskRetractionBridge
public import MCWDClassification.FiniteDiscPunctureRetraction

@[expose] public section
set_option backward.isDefEq.respectTransparency false
open Set Function Metric
noncomputable section
namespace MCWDClassification
open DifferentialGeometry.Topology

/-- The actual round surface chart disc can be replaced by its specified
centre through the reused supported radial retraction. The ambient
subset may have other boundary or punctures. No global planarity of
the surface is used. -/
theorem surface_chart_disc_supported_puncture_retraction
    {N : Type*} [TopologicalSpace N] [ChartedSpace ℂ N] [T2Space N]
    (a : N) (r : ℝ) (hr : 0 < r)
    (ht : closedBall (chartAt ℂ a a) r ⊆ (chartAt ℂ a).target) :
    ∀ B : Set N,
      ((chartAt ℂ a).symm '' closedBall (chartAt ℂ a a) r) \ {a} ⊆ B →
      a ∉ B →
      isHomotopyEquivInclusion
        (B \ (chartAt ℂ a).symm '' ball (chartAt ℂ a a) r) B := by
  obtain ⟨A, e, he, hRange, hInt, hcenter⟩ := exists_surface_chart_disc_chartDisk a r hr ht
  let := A
  have hpos : e '' {v : Disk 2 | 0 < ‖(v : EuclideanSpace ℝ (Fin 2))‖} =
      ((chartAt ℂ a).symm '' closedBall (chartAt ℂ a a) r) \ {a} := by
    ext x
    constructor
    · rintro ⟨v, hv, rfl⟩
      refine ⟨hRange.subset ⟨v, rfl⟩, ?_⟩
      intro hva
      have hv0 : v = diskCenter 2 := he.injective (hva.trans hcenter.symm)
      change 0 < ‖(v : EuclideanSpace ℝ (Fin 2))‖ at hv
      rw [hv0, coe_diskCenter, norm_zero] at hv
      exact lt_irrefl 0 hv
    · rintro ⟨hx, hxa⟩
      obtain ⟨v, rfl⟩ := hRange.symm.subset hx
      refine ⟨v, norm_pos_iff.mpr ?_, rfl⟩
      intro hv0
      apply hxa
      exact (congrArg e (Subtype.ext hv0)).trans hcenter
  intro B hB haB
  have hsmall : Disjoint B (e '' {v : Disk 2 | ‖(v : EuclideanSpace ℝ (Fin 2))‖ ≤ 0}) := by
    rw [disjoint_left]
    rintro x hx ⟨v, hv, rfl⟩
    have hv0 : v = diskCenter 2 := Subtype.ext (norm_le_zero_iff.mp hv)
    apply haB
    simpa only [hv0, hcenter] using hx
  have hret := he.isHomotopyEquivInclusion_annulus (ρ := 0) le_rfl
    (B := B) (by rwa [hpos]) hsmall
  have hdiff : B \ e '' {v : Disk 2 |
      0 < ‖(v : EuclideanSpace ℝ (Fin 2))‖ ∧ ‖(v : EuclideanSpace ℝ (Fin 2))‖ < 1} =
      B \ (chartAt ℂ a).symm '' ball (chartAt ℂ a a) r := by
    ext x
    constructor
    · rintro ⟨hx, h⟩
      refine ⟨hx, ?_⟩
      intro hxi
      obtain ⟨v, hv, rfl⟩ := hInt.symm.subset hxi
      have hv0 : (v : EuclideanSpace ℝ (Fin 2)) ≠ 0 := by
        intro hzero
        apply haB
        have heq : e v = a := (congrArg e (Subtype.ext hzero)).trans hcenter
        exact heq ▸ hx
      exact h ⟨v, ⟨norm_pos_iff.mpr hv0, mem_diskInterior.mp hv⟩, rfl⟩
    · rintro ⟨hx, hxi⟩
      refine ⟨hx, ?_⟩
      rintro ⟨v, hv, rfl⟩
      exact hxi (hInt.subset ⟨v, mem_diskInterior.mpr hv.2, rfl⟩)
  rwa [hdiff] at hret

#print axioms surface_chart_disc_supported_puncture_retraction
end MCWDClassification
