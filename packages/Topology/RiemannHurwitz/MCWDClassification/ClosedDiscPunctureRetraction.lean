module
public import MCWDClassification.ClosedDiscAmbientNormalization
public import MCWDClassification.External.DifferentialGeometry.Topology.Homology.Punctures.ChartDiskRetract

@[expose] public section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Metric
namespace MCWDClassification
open DifferentialGeometry.Topology

/-- A closed topological disc can be replaced by a puncture through a
retraction supported in that disc. The arbitrary ambient subset `B` makes
this usable successively for a finite family of disjoint discs. -/
theorem IsClosedTopologicalDisc.exists_supported_puncture_retraction
    {K : Set ℂ} (hK : IsClosedTopologicalDisc K) :
    ∃ p ∈ interior K, ∀ B : Set ℂ, K \ {p} ⊆ B → p ∉ B →
      isHomotopyEquivInclusion (B \ interior K) B := by
  obtain ⟨F, hF⟩ := hK.exists_ambient_normalization
  let L : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) := Complex.orthonormalBasisOneI.repr
  let G : ℂ ≃ₜ EuclideanSpace ℝ (Fin 2) := F.trans L.toHomeomorph
  have hGK : G '' K = closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    calc
      G '' K = L '' (F '' K) := by rw [image_image]; rfl
      _ = closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
        rw [hF, L.image_closedBall, map_zero]
  have hpre : G ⁻¹' closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 = K := by
    rw [← hGK, G.preimage_image]
  have hpreInt : G ⁻¹' ball (0 : EuclideanSpace ℝ (Fin 2)) 1 = interior K := by
    rw [← interior_closedBall (0 : EuclideanSpace ℝ (Fin 2)) (by norm_num : (1 : ℝ) ≠ 0),
      G.preimage_interior, hpre]
  let φ := G.toOpenPartialHomeomorph
  let : ChartedSpace (EuclideanSpace ℝ (Fin 2)) ℂ :=
    { atlas := {φ}
      chartAt := fun _ => φ
      mem_chart_source := fun _ => mem_univ _
      chart_mem_atlas := fun _ => mem_singleton _ }
  let e : Disk 2 → ℂ := fun v => G.symm v
  have he : isChartDisk e := by
    refine ⟨φ, 0, 1, ?_, zero_lt_one, ?_, ?_⟩
    · exact mem_singleton _
    · exact subset_univ _
    · intro v
      simp only [zero_add, one_smul]
      rfl
  let p : ℂ := G.symm 0
  have hp : p ∈ interior K := by
    rw [← hpreInt]
    change G (G.symm 0) ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) 1
    rw [G.apply_symm_apply]
    exact mem_ball_self zero_lt_one
  have hRange : range e = K := by
    ext x
    constructor
    · rintro ⟨v, rfl⟩
      rw [← hpre]
      change G (G.symm v) ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1
      simpa only [G.apply_symm_apply] using v.property
    · intro hx
      have hx' : G x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
        change x ∈ G ⁻¹' closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1
        rwa [hpre]
      exact ⟨⟨G x, hx'⟩, G.symm_apply_apply x⟩
  have hInt : e '' {v : Disk 2 | ‖(v : EuclideanSpace ℝ (Fin 2))‖ < 1} = interior K := by
    ext x
    constructor
    · rintro ⟨v, hv, rfl⟩
      change ‖(v : EuclideanSpace ℝ (Fin 2))‖ < 1 at hv
      rw [← hpreInt]
      change G (G.symm v) ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) 1
      simpa only [G.apply_symm_apply, mem_ball_zero_iff] using hv
    · intro hx
      have hx' : G x ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
        change x ∈ G ⁻¹' ball (0 : EuclideanSpace ℝ (Fin 2)) 1
        rwa [hpreInt]
      exact ⟨⟨G x, ball_subset_closedBall hx'⟩, mem_ball_zero_iff.mp hx', G.symm_apply_apply x⟩
  have hpos : e '' {v : Disk 2 | 0 < ‖(v : EuclideanSpace ℝ (Fin 2))‖} = K \ {p} := by
    ext x
    constructor
    · rintro ⟨v, hv, rfl⟩
      refine ⟨hRange.subset ⟨v, rfl⟩, ?_⟩
      intro hx
      have hz : (v : EuclideanSpace ℝ (Fin 2)) = 0 :=
        G.symm.injective (show G.symm v = G.symm 0 from hx)
      have hv' : 0 < ‖(v : EuclideanSpace ℝ (Fin 2))‖ := hv
      rw [hz, norm_zero] at hv'
      exact lt_irrefl 0 hv' 
    · rintro ⟨hx, hxp⟩
      obtain ⟨v, rfl⟩ := hRange.symm.subset hx
      refine ⟨v, norm_pos_iff.mpr ?_, rfl⟩
      intro hv
      apply hxp
      change G.symm v = G.symm 0
      rw [hv]
  refine ⟨p, hp, ?_⟩
  intro B hB hpB
  have hsmall : Disjoint B (e '' {v : Disk 2 | ‖(v : EuclideanSpace ℝ (Fin 2))‖ ≤ 0}) := by
    rw [disjoint_left]
    rintro x hx ⟨v, hv, rfl⟩
    have hv0 := norm_le_zero_iff.mp hv
    apply hpB
    simpa only [e, p, hv0] using hx
  have hret := he.isHomotopyEquivInclusion_annulus (ρ := 0) le_rfl
    (B := B) (by rwa [hpos]) hsmall
  have hdiff : B \ e '' {v : Disk 2 | 0 < ‖(v : EuclideanSpace ℝ (Fin 2))‖ ∧
      ‖(v : EuclideanSpace ℝ (Fin 2))‖ < 1} = B \ interior K := by
    ext x
    constructor
    · rintro ⟨hx, h⟩
      refine ⟨hx, ?_⟩
      intro hxi
      obtain ⟨v, hv, rfl⟩ := hInt.symm.subset hxi
      have hv0 : (v : EuclideanSpace ℝ (Fin 2)) ≠ 0 := by
        intro hzero
        apply hpB
        simpa only [e, p, hzero] using hx
      exact h ⟨v, ⟨norm_pos_iff.mpr hv0, hv⟩, rfl⟩
    · rintro ⟨hx, hxi⟩
      refine ⟨hx, ?_⟩
      rintro ⟨v, hv, rfl⟩
      exact hxi (hInt.subset ⟨v, hv.2, rfl⟩)
  rwa [hdiff] at hret

/-- Complementary form: deleting the disc interior is homotopy equivalent,
by the literal inclusion, to deleting one chosen interior point. -/
theorem IsClosedTopologicalDisc.exists_complement_puncture_homotopy
    {K : Set ℂ} (hK : IsClosedTopologicalDisc K) :
    ∃ p ∈ interior K, isHomotopyEquivInclusion (interior K)ᶜ ({p}ᶜ : Set ℂ) := by
  obtain ⟨p, hp, h⟩ := hK.exists_supported_puncture_retraction
  refine ⟨p, hp, ?_⟩
  have hret := h ({p}ᶜ) (fun _ hx => hx.2) (by simp)
  have heq : ({p}ᶜ : Set ℂ) \ interior K = (interior K)ᶜ := by
    ext x
    simp only [mem_sdiff, mem_compl_iff, mem_singleton_iff]
    constructor
    · exact fun h => h.2
    · intro hx
      exact ⟨fun h => hx (h.symm ▸ hp), hx⟩
  rwa [heq] at hret

end MCWDClassification
