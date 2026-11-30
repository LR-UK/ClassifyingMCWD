module
public import MCWDClassification.AxisComplementFrontierCharts
public import MCWDClassification.PolygonalArcInteriorAxisCharts
public import MCWDClassification.JordanCurveAxisCharts
@[expose] public section
noncomputable section
open Set Function Filter Schoenflies
open scoped Topology
namespace MCWDClassification
/-- On the ORIGINAL finite polygonal cut target, EVERY cell frontier point
outside the DERIVED finite true-cut endpoint set has a genuine ambient
axis chart. Original boundary corners and interior cut corners are INCLUDED.
No simple-connectivity-to-Jordan inference or supplied cell chart is used.
The true 3-branch endpoints remain explicitly separate. -/
theorem target_cut_cell_frontier_axis_off_finite_endpoints
    {ι : Type*} [Fintype ι] {Ω : Set ℂ} (hΩ : IsOpen Ω)
    (s : Finset (Set ℂ)) (hJ : ∀ C ∈ s,TauCeti.IsJordanCurve C)
    (hdis : ∀ C ∈ s,∀ D ∈ s,C ≠ D → Disjoint C D)
    (hfront : frontier Ω = ⋃ C ∈ s,C)
    (A : ι → Set ℂ) (p q : ι → ℂ)
    (hpoly : ∀ i,IsPolygonal (EremenkosConjecture.complexPlaneHomeomorph '' A i))
    (harc : ∀ i,IsArcBetween (EremenkosConjecture.complexPlaneHomeomorph '' A i)
      (EremenkosConjecture.complexPlaneHomeomorph (p i)) (EremenkosConjecture.complexPlaneHomeomorph (q i)))
    (hinterior : ∀ i,A i \ {p i,q i} ⊆ Ω)
    (hpair : Pairwise (Disjoint on A)) :
    (⋃ i,({p i,q i} : Set ℂ)).Finite ∧
      ∀ x z : ℂ,z ∈ frontier (connectedComponentIn (Ω \ ⋃ i,A i) x) →
        z ∉ ⋃ i,({p i,q i} : Set ℂ) →
        ∃ e : OpenPartialHomeomorph ℂ ℂ,z ∈ e.source ∧ e z = 0 ∧
          ∀ w ∈ e.source,w ∈ frontier (connectedComponentIn (Ω \ ⋃ i,A i) x) ↔ (e w).re = 0 := by
  classical
  let H := EremenkosConjecture.complexPlaneHomeomorph
  let K := ⋃ i,A i
  have hAc (i : ι) : IsClosed (A i) := by
    have him : H.symm '' (H '' A i) = A i := by simp only [image_image,H.symm_apply_apply,image_id']
    rw [←him]
    exact ((harc i).isArc.isCompact.image H.symm.continuous).isClosed
  have hK : IsClosed K := isClosed_iUnion_of_finite hAc
  have hF : IsOpen (Ω \ K) := hΩ.sdiff hK
  refine ⟨Set.finite_iUnion (fun i => (finite_singleton (q i)).insert (p i)),?_⟩
  intro x z hz hzE
  change z ∈ frontier (connectedComponentIn (Ω \ K) x) at hz
  have hnon : (connectedComponentIn (Ω \ K) x).Nonempty := by
    by_contra hn
    have he : connectedComponentIn (Ω \ K) x = ∅ := not_nonempty_iff_eq_empty.mp hn
    simp only [he,frontier_empty,mem_empty_iff_false] at hz
  have hxF := connectedComponentIn_nonempty_iff.mp hnon
  have heq := connectedComponentIn_open_eq_compl_frontier hF hxF
  have hzF : z ∈ frontier (Ω \ K) := by
    rw [heq] at hz
    exact frontier_component_compl_subset isClosed_frontier x hz
  have hfrontAxis : ∃ e : OpenPartialHomeomorph ℂ ℂ,z ∈ e.source ∧ e z = 0 ∧
      ∀ w ∈ e.source,w ∈ frontier (Ω \ K) ↔ (e w).re = 0 := by
    by_cases hzK : z ∈ K
    · obtain ⟨i,hzi⟩ := mem_iUnion.mp hzK
      have hzends : z ∉ ({p i,q i} : Set ℂ) := fun h => hzE (mem_iUnion.mpr ⟨i,h⟩)
      have hzΩ : z ∈ Ω := hinterior i ⟨hzi,hzends⟩
      obtain ⟨e,hze,he0,hea⟩ := polygonal_complex_arc_interior_axis_chart (hpoly i) (harc i) ⟨hzi,hzends⟩
      have hlocal : ∃ c : OpenPartialHomeomorph ℂ ℂ,z ∈ c.source ∧ c z = 0 ∧
          ∀ w ∈ c.source,w ∈ K ↔ (c w).re = 0 := by
        apply exists_axis_coordinate_of_eventually_eq e hze he0 hea
        let O := ⋃ j ∈ Finset.univ.erase i,A j
        have hO : IsClosed O := isClosed_biUnion_finset (fun j _ => hAc j)
        have hzO : z ∉ O := by
          intro hzO
          obtain ⟨j,hj,hzj⟩ := mem_iUnion₂.mp hzO
          exact disjoint_left.mp (hpair (Finset.mem_erase.mp hj).1.symm) hzi hzj
        filter_upwards [hO.isOpen_compl.mem_nhds hzO] with w hw
        constructor
        · intro hwi
          exact mem_iUnion.mpr ⟨i,hwi⟩
        · intro hwK
          obtain ⟨j,hwj⟩ := mem_iUnion.mp hwK
          by_cases hji : j = i
          · exact hji ▸ hwj
          · exact False.elim (hw (mem_iUnion₂.mpr ⟨j,Finset.mem_erase.mpr ⟨hji,Finset.mem_univ j⟩,hwj⟩))
      obtain ⟨c,hzc,hc0,hca⟩ := hlocal
      obtain ⟨d,hzd,hd0,hda⟩ := exists_axis_coordinate_frontier_inter_open hΩ hzΩ c hzc hc0
        (axis_coordinate_frontier_complement c hca)
      refine ⟨d,hzd,hd0,?_⟩
      intro w hw
      have heqset : Kᶜ ∩ Ω = Ω \ K := by ext v;simp only [mem_inter_iff,mem_compl_iff,Set.mem_sdiff,and_comm]
      simpa only [heqset] using hda w hw
    · have hzfrontΩ : z ∈ frontier Ω := by
        have hh := frontier_inter_subset Ω Kᶜ hzF
        rcases hh with ⟨h,_⟩ | ⟨_,h⟩
        · exact h
        · rw [frontier_compl] at h
          exact False.elim (hzK (hK.closure_eq ▸ frontier_subset_closure h))
      obtain ⟨e,hze,he0,hea⟩ := exists_finite_jordan_family_axis_coordinate s hJ hdis (hfront ▸ hzfrontΩ)
      have heaΩ : ∀ w ∈ e.source,w ∈ frontier Ω ↔ (e w).re = 0 := by
        intro w hw
        rw [hfront]
        exact hea w hw
      obtain ⟨d,hzd,hd0,hda⟩ := exists_axis_coordinate_frontier_inter_open hK.isOpen_compl hzK e hze he0 heaΩ
      refine ⟨d,hzd,hd0,?_⟩
      intro w hw
      have heqset : Ω ∩ Kᶜ = Ω \ K := by ext v;rfl
      simpa only [heqset] using hda w hw
  obtain ⟨e,hze,he0,hea⟩ := hfrontAxis
  exact exists_axis_coordinate_frontier_connectedComponentIn hF x hz e hze he0 hea
end MCWDClassification
