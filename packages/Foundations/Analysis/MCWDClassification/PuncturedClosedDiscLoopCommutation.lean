module
public import MCWDClassification.ClosedDiscPunctureRetraction
public import MCWDClassification.FundamentalLoopCommutation
public import MCWDClassification.PointedClosedDiscNormalization

@[expose] public section
noncomputable section
open Set Metric Function
open scoped ContinuousMap
namespace MCWDClassification
open DifferentialGeometry.Topology

/-- The existing chart-disc radial retraction identifies the punctured unit
 closed disc with its boundary circle up to homotopy, by literal inclusion. -/
theorem unit_closedDisc_puncture_circle_homotopy :
    isHomotopyEquivInclusion (sphere (0 : ℂ) 1)
      (closedBall (0 : ℂ) 1 \ {0}) := by
  let L : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) := Complex.orthonormalBasisOneI.repr
  let G := L.toHomeomorph
  let φ := G.toOpenPartialHomeomorph
  let : ChartedSpace (EuclideanSpace ℝ (Fin 2)) ℂ :=
    { atlas := {φ}
      chartAt := fun _ => φ
      mem_chart_source := fun _ => mem_univ _
      chart_mem_atlas := fun _ => mem_singleton _ }
  let e : Disk 2 → ℂ := fun v => L.symm v
  have he : isChartDisk e := by
    refine ⟨φ, 0, 1, mem_singleton _, zero_lt_one, subset_univ _, ?_⟩
    intro v
    simp only [zero_add, one_smul]
    rfl
  let B := closedBall (0 : ℂ) 1 \ {0}
  have hnorm (v : Disk 2) : ‖e v‖ = ‖(v : EuclideanSpace ℝ (Fin 2))‖ := L.symm.norm_map v
  have hnon (v : Disk 2) : e v ≠ 0 ↔ (v : EuclideanSpace ℝ (Fin 2)) ≠ 0 := by
    rw [← norm_pos_iff, hnorm, norm_pos_iff]
  have hret := he.isHomotopyEquivInclusion_annulus (ρ := 0) le_rfl (B := B) ?_ ?_
  · have heq : B \ e '' {v : Disk 2 |
        0 < ‖(v : EuclideanSpace ℝ (Fin 2))‖ ∧ ‖(v : EuclideanSpace ℝ (Fin 2))‖ < 1} =
        sphere (0 : ℂ) 1 := by
      ext x
      constructor
      · rintro ⟨hx, hnot⟩
        have hx1 : ‖x‖ ≤ 1 := mem_closedBall_zero_iff.mp hx.1
        have hx0 : x ≠ 0 := hx.2
        apply mem_sphere_zero_iff_norm.mpr
        apply le_antisymm hx1
        by_contra h
        have hlt : ‖x‖ < 1 := lt_of_not_ge h
        let v : Disk 2 := ⟨L x, by simpa only [mem_closedBall_zero_iff, L.norm_map] using hx1⟩
        apply hnot
        exact ⟨v, ⟨by simpa only [v, L.norm_map] using norm_pos_iff.mpr hx0,
          by simpa only [v, L.norm_map] using hlt⟩, L.symm_apply_apply x⟩
      · intro hx
        have hx1 := mem_sphere_zero_iff_norm.mp hx
        refine ⟨⟨sphere_subset_closedBall hx, ?_⟩, ?_⟩
        · intro hz
          have : x = 0 := hz
          rw [this, norm_zero] at hx1
          norm_num at hx1
        · rintro ⟨v, hv, rfl⟩
          rw [hnorm] at hx1
          linarith [hv.2]
    rwa [heq] at hret
  · rintro x ⟨v, hv, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [mem_closedBall_zero_iff, hnorm]
      exact mem_closedBall_zero_iff.mp v.property
    · exact (hnon v).mpr (norm_pos_iff.mp hv)
  · rw [disjoint_left]
    rintro x hx ⟨v, hv, rfl⟩
    have hv0 := norm_le_zero_iff.mp hv
    apply hx.2
    change L.symm (v : EuclideanSpace ℝ (Fin 2)) = 0
    rw [hv0, map_zero]

/-- Actual punctured closed topological discs have commuting based loop classes. -/
theorem IsClosedTopologicalDisc.punctured_fundamentalGroup_commute
    {P : Set ℂ} (hP : IsClosedTopologicalDisc P) {p : ℂ} (hp : p ∈ interior P)
    (x : ↥(P \ {p})) (a b : FundamentalGroup ↥(P \ {p}) x) : Commute a b := by
  obtain ⟨e⟩ := hP.punctured_homeomorphic_unitDisc hp
  obtain ⟨f, _⟩ := unit_closedDisc_puncture_circle_homotopy
  exact fundamentalGroup_commute_of_homotopyEquiv
    (e.toHomotopyEquiv.trans f.symm) circle_fundamentalGroup_commute x a b

end MCWDClassification
