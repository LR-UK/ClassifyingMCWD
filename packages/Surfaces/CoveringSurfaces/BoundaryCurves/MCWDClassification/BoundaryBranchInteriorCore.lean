module
public import MCWDClassification.AnalyticPersistentFibreCore
public import MCWDClassification.CompactAnalyticFibreLayers
@[expose] public section
noncomputable section
open Set Function Filter Metric
open scoped Topology
namespace MCWDClassification
/-- Construct the actual constant interior fibre core away from the compact
inverse images of one common small closed target disc. The named boundary
branch fibres are disjoint from it on that disc, without assuming disjoint
source neighbourhoods from a preselected interior core. -/
theorem exists_interior_core_away_boundary_branches {β : Type*} [Fintype β]
    {f : ℂ → ℂ} {C : Set ℂ} (hC : IsOpen C) (hK : IsCompact (closure C))
    (hf : AnalyticOnNhd ℂ f (closure C))
    (hnc : ∀ z ∈ closure C,¬ ∀ᶠ w in 𝓝 z,f w = f z)
    (q : β → OpenPartialHomeomorph ℂ ℂ) (hq : ∀ p,(q p : ℂ → ℂ) = f)
    (y₀ : ℂ) (hy : ∀ p,y₀ ∈ (q p).target)
    (hboundary : ∀ p,(q p).symm y₀ ∈ frontier C) :
    ∃ ε > 0,∃ S : Set ℂ,IsOpen S ∧ S ⊆ C ∧ C ∩ f ⁻¹' {y₀} ⊆ S ∧
      (∀ᶠ y in 𝓝 y₀,fibreMultiplicity f S y = fibreMultiplicity f C y₀) ∧
      ∀ y ∈ ball y₀ ε,∀ p : β,Disjoint (S ∩ f ⁻¹' {y})
        ((C ∩ (q p).source) ∩ f ⁻¹' {y}) := by
  classical
  let O : Set ℂ := ⋂ p : β,(q p).target
  have hO : IsOpen O := isOpen_iInter_of_finite (fun p => (q p).open_target)
  have hyO : y₀ ∈ O := mem_iInter.mpr hy
  obtain ⟨ε,hε,hεsub⟩ := nhds_basis_closedBall.mem_iff.mp (hO.mem_nhds hyO)
  let K : β → Set ℂ := fun p => (q p).symm '' closedBall y₀ ε
  have hball (p : β) : closedBall y₀ ε ⊆ (q p).target :=
    fun _ hz => mem_iInter.mp (hεsub hz) p
  have hKp (p : β) : IsCompact (K p) :=
    (isCompact_closedBall y₀ ε).image_of_continuousOn ((q p).continuousOn_symm.mono (hball p))
  have hKsource (p : β) : K p ⊆ (q p).source := by
    rintro z ⟨y,hy,rfl⟩
    exact (q p).map_target (hball p hy)
  have hcentral : C ∩ f ⁻¹' {y₀} ⊆ C \ ⋃ p : β,K p := by
    intro z hz
    refine ⟨hz.1,?_⟩
    intro hzK
    obtain ⟨p,hp⟩ := mem_iUnion.mp hzK
    have hzq := hKsource p hp
    have hzinv : z = (q p).symm y₀ := by
      have hh := (q p).left_inv hzq
      rw [hq p,hz.2] at hh
      exact hh.symm
    have hnot : (q p).symm y₀ ∉ C := by
      have hb := hboundary p
      rw [frontier,hC.interior_eq] at hb
      exact hb.2
    exact hnot (hzinv ▸ hz.1)
  let D := C \ ⋃ p : β,K p
  have hDo : IsOpen D := hC.sdiff (isClosed_iUnion_of_finite (fun p => (hKp p).isClosed))
  have hDC : D ⊆ C := sdiff_subset
  have hfin (y : ℂ) : (D ∩ f ⁻¹' {y}).Finite :=
    (finite_fibres_of_compact_analytic_closure hK hf hnc y).subset (inter_subset_inter_left _ hDC)
  obtain ⟨S,hSo,hSD,hcore,hstable⟩ := exists_persistent_open_fibre_core hDo
    (hf.mono (hDC.trans subset_closure)) hfin
    (fun z hz => hnc z (subset_closure (hDC hz))) y₀
  have hCD : C ∩ f ⁻¹' {y₀} = D ∩ f ⁻¹' {y₀} := by
    apply Set.Subset.antisymm
    · intro z hz; exact ⟨hcentral hz,hz.2⟩
    · exact inter_subset_inter_left _ hDC
  have hcoreC : C ∩ f ⁻¹' {y₀} ⊆ S := by rw [hCD]; exact hcore
  refine ⟨ε,hε,S,hSo,hSD.trans hDC,hcoreC,?_,?_⟩
  · exact hstable.mono (fun y hy => hy.trans (fibreMultiplicity_eq_of_fibre_eq y₀ hCD).symm)
  · intro y hy p
    apply Set.disjoint_left.mpr
    intro z hzS hzq
    have hzK : z ∈ K p := by
      refine ⟨y,ball_subset_closedBall hy,?_⟩
      have hh := (q p).left_inv hzq.1.2
      rw [hq p,hzq.2] at hh
      exact hh
    exact (hSD hzS.1).2 (mem_iUnion.mpr ⟨p,hzK⟩)
end MCWDClassification

