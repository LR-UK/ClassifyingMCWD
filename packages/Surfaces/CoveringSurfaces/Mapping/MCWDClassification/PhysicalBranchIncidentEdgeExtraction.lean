module
public import MCWDClassification.RetainedEdgeOriginalStarLabel
@[expose] public section
noncomputable section
open Set Function Filter Metric
open scoped Topology
namespace MCWDClassification

/-- An ACTUAL embedded half-branch in a finite physical graph has a unique
incident edge on a derived positive prefix. Other vertices are excluded by
continuity, and the existing finite closed-partition theorem selects the
edge; no branch-to-edge assignment is supplied. -/
theorem physical_half_branch_unique_incident_edge
    {ι : Type*} [Fintype ι] (S V : Set ℂ) (hV : V.Finite)
    (K : ι → Set ℂ) (hK : ∀ i,IsClosed (K i))
    (hcover : S ⊆ ⋃ i,K i)
    (hpair : ∀ i j,i ≠ j → K i ∩ K j ⊆ V)
    (γ : ℝ → ℂ) (p : ℂ) {s : ℝ} (hs : 0 < s)
    (hc : ContinuousOn γ (Icc 0 s)) (hi : InjOn γ (Icc 0 s))
    (hzero : γ 0 = p) (hphysical : γ '' Icc 0 s ⊆ S) :
    ∃ a : ℝ,0 < a ∧ a < s ∧ ∃! i : ι,p ∈ K i ∧ γ '' Icc 0 a ⊆ K i := by
  let T := V \ {p}
  have hT : IsClosed T := (hV.subset (show T ⊆ V from sdiff_subset)).isClosed
  have hpT : p ∉ T := fun h => h.2 rfl
  have hv : γ ⁻¹' Tᶜ ∈ 𝓝[Icc 0 s] (0 : ℝ) := by
    apply (hc 0 (left_mem_Icc.mpr hs.le)).preimage_mem_nhdsWithin
    rw [hzero]
    exact hT.isOpen_compl.mem_nhds hpT
  obtain ⟨ε,hε,hsmall⟩ := Metric.mem_nhdsWithin_iff.mp hv
  let a := min (s/2) (ε/2)
  have ha : 0 < a := lt_min (half_pos hs) (half_pos hε)
  have has : a < s := (min_le_left _ _).trans_lt (half_lt_self hs)
  have hsub : Icc (0 : ℝ) a ⊆ Icc 0 s := Icc_subset_Icc_right has.le
  have hnotT (t : ℝ) (ht : t ∈ Icc 0 a) : γ t ∉ T := by
    apply hsmall
    refine ⟨?_,hsub ht⟩
    rw [mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg ht.1]
    exact (ht.2.trans (min_le_right _ _)).trans_lt (half_lt_self hε)
  have hnotV (t : ℝ) (ht : t ∈ Ioc 0 a) : γ t ∉ V := by
    intro hVt
    have hne : γ t ≠ p := by
      intro hh
      have ht0 := hi (hsub (Ioc_subset_Icc_self ht)) (left_mem_Icc.mpr hs.le) (hh.trans hzero.symm)
      exact ht.1.ne' ht0
    exact hnotT t (Ioc_subset_Icc_self ht) ⟨hVt,hne⟩
  let D := Ioc (0 : ℝ) a
  let : PreconnectedSpace D := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ioc
  let : Nonempty D := ⟨⟨a,ha,le_rfl⟩⟩
  let f : D → ℂ := fun t => γ t
  have hfc : Continuous f := (hc.mono (fun _ ht => hsub (Ioc_subset_Icc_self ht))).domRestrict
  let F : ι → Set D := fun i => f ⁻¹' K i
  have hclosed (i : ι) : IsClosed (F i) := (hK i).preimage hfc
  have hdis (i j : ι) (hij : i ≠ j) : Disjoint (F i) (F j) := by
    apply disjoint_left.mpr
    intro t hti htj
    exact hnotV t t.property (hpair i j hij ⟨hti,htj⟩)
  have hcov : (⋃ i,F i) = univ := by
    apply eq_univ_iff_forall.mpr
    intro t
    obtain ⟨i,hi⟩ := mem_iUnion.mp (hcover (hphysical ⟨t,hsub (Ioc_subset_Icc_self t.property),rfl⟩))
    exact mem_iUnion.mpr ⟨i,hi⟩
  obtain ⟨i,hiF⟩ := exists_univ_of_finite_disjoint_closed_cover F hclosed hdis hcov
  have hpos : γ '' Ioc 0 a ⊆ K i := by
    rintro z ⟨t,ht,rfl⟩
    have hf : (⟨t,ht⟩ : D) ∈ F i := by rw [hiF];trivial
    exact hf
  have hzcl : (0 : ℝ) ∈ closure (Ioc 0 a) := by rw [closure_Ioc ha.ne];exact ⟨le_rfl,ha.le⟩
  have hcw : ContinuousWithinAt γ (Ioc 0 a) 0 :=
    (hc 0 (left_mem_Icc.mpr hs.le)).mono (fun _ ht => hsub (Ioc_subset_Icc_self ht))
  have hpKi : p ∈ K i := by
    have hz := hcw.mem_closure_image hzcl
    rw [hzero] at hz
    exact ((hK i).closure_subset_iff.mpr hpos) hz
  have hlabel : γ '' Icc 0 a ⊆ K i := by
    rintro z ⟨t,ht,rfl⟩
    by_cases ht0 : t = 0
    · simpa only [ht0,hzero] using hpKi
    · exact hpos ⟨t,⟨lt_of_le_of_ne ht.1 (Ne.symm ht0),ht.2⟩,rfl⟩
  refine ⟨a,ha,has,i,⟨hpKi,hlabel⟩,?_⟩
  intro j hj
  by_contra hji
  exact hnotV a ⟨ha,le_rfl⟩ (hpair j i hji ⟨hj.2 ⟨a,⟨ha.le,le_rfl⟩,rfl⟩,
    hlabel ⟨a,⟨ha.le,le_rfl⟩,rfl⟩⟩)

/-- In the actual closed/open interval presentation, every retained graph
vertex lying on an edge is one of that edge's two original endpoints. -/
theorem physical_edge_vertex_is_endpoint
    (δ : ℝ → ℂ) (V : Set ℂ) {a b : ℝ}
    (hopen : (δ '' Icc a b) \ V = δ '' Ioo a b)
    {p : ℂ} (hpV : p ∈ V) (hp : p ∈ δ '' Icc a b) : p = δ a ∨ p = δ b := by
  obtain ⟨t,ht,rfl⟩ := hp
  by_cases hta : t = a
  · exact Or.inl (congrArg δ hta)
  by_cases htb : t = b
  · exact Or.inr (congrArg δ htb)
  have hti : t ∈ Ioo a b := ⟨lt_of_le_of_ne ht.1 (Ne.symm hta),lt_of_le_of_ne ht.2 htb⟩
  have hh : δ t ∈ (δ '' Icc a b) \ V := hopen.symm ▸ ⟨t,hti,rfl⟩
  exact False.elim (hh.2 hpV)
end MCWDClassification
