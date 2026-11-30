module
public import MCWDClassification.BoundaryBranchInteriorCore
public import MCWDClassification.AnalyticFiniteFibrePartitions
@[expose] public section
noncomputable section
open Set Function Filter Metric
open scoped Topology BigOperators
namespace MCWDClassification
/-- The FULL actual weighted source count decomposes near a noncritical
boundary fibre as its constant interior count plus all named boundary branch
counts. The core, exclusion of other preimages, and fibre partition are
proved, rather than supplied as local sheet-count hypotheses. -/
theorem fibreMultiplicity_eventually_eq_interior_add_boundary_branches
    {β : Type*} [Fintype β] {f : ℂ → ℂ} {C : Set ℂ}
    (hC : IsOpen C) (hK : IsCompact (closure C)) (hf : AnalyticOnNhd ℂ f (closure C))
    (hnc : ∀ z ∈ closure C,¬ ∀ᶠ w in 𝓝 z,f w = f z)
    (q : β → OpenPartialHomeomorph ℂ ℂ) (hq : ∀ p,(q p : ℂ → ℂ) = f)
    (hpair : Pairwise (fun p j => Disjoint (q p).source (q j).source))
    (y₀ : ℂ) (hy : ∀ p,y₀ ∈ (q p).target)
    (hboundary : ∀ p,(q p).symm y₀ ∈ frontier C)
    (hcoverB : frontier C ∩ f ⁻¹' {y₀} ⊆ ⋃ p,(q p).source) :
    ∀ᶠ y in 𝓝 y₀,fibreMultiplicity f C y = fibreMultiplicity f C y₀ +
      ∑ p : β,fibreMultiplicity f (C ∩ (q p).source) y := by
  classical
  obtain ⟨ε,hε,S,hSo,hSC,hcore,hstable,hdiscore⟩ :=
    exists_interior_core_away_boundary_branches hC hK hf hnc q hq y₀ hy hboundary
  let T := S ∪ ⋃ p : β,(q p).source
  have hTo : IsOpen T := hSo.union (isOpen_iUnion (fun p => (q p).open_source))
  have hbad : IsCompact (f '' (closure C \ T)) :=
    (hK.diff hTo).image_of_continuousOn (hf.continuousOn.mono sdiff_subset)
  have hybad : y₀ ∉ f '' (closure C \ T) := by
    rintro ⟨z,hz,hzy⟩
    apply hz.2
    by_cases hzC : z ∈ C
    · exact Or.inl (hcore ⟨hzC,hzy⟩)
    · exact Or.inr (hcoverB ⟨⟨hz.1,fun hi => hzC (interior_subset hi)⟩,hzy⟩)
  filter_upwards [hstable,hbad.isClosed.isOpen_compl.mem_nhds hybad,ball_mem_nhds y₀ hε] with y hcount hybad hyball
  let A : Option β → Set ℂ | none => S | some p => C ∩ (q p).source
  have hAS : ∀ i,A i ⊆ C := by intro i; cases i; exact hSC; exact inter_subset_left
  have hcover : C ∩ f ⁻¹' {y} = ⋃ i : Option β,A i ∩ f ⁻¹' {y} := by
    apply Set.Subset.antisymm
    · intro z hz
      have hzT : z ∈ T := by
        by_contra hn
        exact hybad ⟨z,⟨subset_closure hz.1,hn⟩,hz.2⟩
      rcases hzT with hzS | hzq
      · exact mem_iUnion.mpr ⟨none,⟨hzS,hz.2⟩⟩
      · obtain ⟨p,hp⟩ := mem_iUnion.mp hzq
        exact mem_iUnion.mpr ⟨some p,⟨⟨hz.1,hp⟩,hz.2⟩⟩
    · intro z hz
      obtain ⟨i,hi⟩ := mem_iUnion.mp hz
      exact ⟨hAS i hi.1,hi.2⟩
  have hdis : Pairwise (fun i j : Option β => Disjoint (A i ∩ f ⁻¹' {y}) (A j ∩ f ⁻¹' {y})) := by
    intro i j hij
    cases i with
    | none =>
      cases j with
      | none => exact False.elim (hij rfl)
      | some p => exact hdiscore y hyball p
    | some p =>
      cases j with
      | none => exact (hdiscore y hyball p).symm
      | some l =>
        have hpl : p ≠ l := fun h => hij (congrArg some h)
        exact (hpair hpl).mono (inter_subset_left.trans inter_subset_right)
          (inter_subset_left.trans inter_subset_right)
  have hsum := fibreMultiplicity_eq_sum_of_finite_fibre_partition A
    (finite_fibres_of_compact_analytic_closure hK hf hnc y) hAS hcover hdis
  simpa only [Fintype.sum_option,A,hcount] using hsum
end MCWDClassification
