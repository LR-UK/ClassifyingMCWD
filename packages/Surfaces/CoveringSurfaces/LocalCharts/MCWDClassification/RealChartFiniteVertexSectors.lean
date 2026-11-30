module
public import MCWDClassification.CompactRealChartClosedArcCover
public import Mathlib.Topology.Connected.Basic

@[expose] public section
open Set Function Filter Topology
noncomputable section
namespace MCWDClassification

/-- An actual real chart at a point gives two nonempty connected local
sectors, each accumulating at that point and avoiding every prescribed
finite vertex. The open neighbourhood and sectors are constructed. -/
theorem exists_two_real_chart_sectors_avoiding_finite_vertices
    {K : Type*} [TopologicalSpace K] [T1Space K]
    (V : Set K) (hV : V.Finite) (v : K)
    (e : OpenPartialHomeomorph K ℝ) (hv : v ∈ e.source) :
    ∃ U L R : Set K, IsOpen U ∧ v ∈ U ∧ U ⊆ L ∪ {v} ∪ R ∧
      IsPreconnected L ∧ IsPreconnected R ∧ L.Nonempty ∧ R.Nonempty ∧
      Disjoint L V ∧ Disjoint R V ∧ v ∈ closure L ∧ v ∈ closure R := by
  let W : Set K := (V \ {v})ᶜ ∩ e.source
  have hWopen : IsOpen W := (hV.subset sdiff_subset).isClosed.isOpen_compl.inter e.open_source
  have hvW : v ∈ W := ⟨fun hh => hh.2 (mem_singleton v),hv⟩
  have hOopen : IsOpen (e '' W) := e.isOpen_image_of_subset_source hWopen inter_subset_right
  have hevO : e v ∈ e '' W := mem_image_of_mem e hvW
  have hOtarget : e '' W ⊆ e.target := by
    rintro t ⟨x,hx,rfl⟩
    exact e.map_source hx.2
  obtain ⟨a,b,_,hnhds,hI⟩ := exists_Icc_mem_subset_of_mem_nhds (hOopen.mem_nhds hevO)
  have heI : e v ∈ Ioo a b := by
    rw [←interior_Icc]
    exact mem_interior_iff_mem_nhds.mpr hnhds
  have htarget : Icc a b ⊆ e.target := hI.trans hOtarget
  let U : Set K := e.symm '' Ioo a b
  let L : Set K := e.symm '' Ioo a (e v)
  let R : Set K := e.symm '' Ioo (e v) b
  have hLI : Ioo a (e v) ⊆ Ioo a b := fun _ ht => ⟨ht.1,ht.2.trans heI.2⟩
  have hRI : Ioo (e v) b ⊆ Ioo a b := fun _ ht => ⟨heI.1.trans ht.1,ht.2⟩
  have hLU : L ⊆ U := image_mono hLI
  have hRU : R ⊆ U := image_mono hRI
  have hUverts (y : K) (hy : y ∈ U) (hyV : y ∈ V) : y = v := by
    obtain ⟨t,ht,rfl⟩ := hy
    obtain ⟨x,hx,hext⟩ := hI (Ioo_subset_Icc_self ht)
    have hsymm : e.symm t = x := by rw [←hext]; exact e.left_inv hx.2
    have hnot : e.symm t ∉ V \ {v} := by rw [hsymm]; exact hx.1
    by_contra hne
    exact hnot ⟨hyV,fun hh => hne (mem_singleton_iff.mp hh)⟩
  have havoidL : Disjoint L V := by
    apply disjoint_left.mpr
    rintro y ⟨t,ht,rfl⟩ hyV
    have hh := congrArg e (hUverts _ (hLU ⟨t,ht,rfl⟩) hyV)
    rw [e.right_inv (htarget (Ioo_subset_Icc_self (hLI ht)))] at hh
    exact (ne_of_lt ht.2) hh
  have havoidR : Disjoint R V := by
    apply disjoint_left.mpr
    rintro y ⟨t,ht,rfl⟩ hyV
    have hh := congrArg e (hUverts _ (hRU ⟨t,ht,rfl⟩) hyV)
    rw [e.right_inv (htarget (Ioo_subset_Icc_self (hRI ht)))] at hh
    exact (ne_of_gt ht.1) hh
  have hvL : v ∈ closure L := by
    have hc : ContinuousOn e.symm (closure (Ioo a (e v))) := by
      rw [closure_Ioo heI.1.ne]
      exact e.symm.continuousOn.mono (fun _ ht => htarget ⟨ht.1,ht.2.trans heI.2.le⟩)
    have hevcl : e v ∈ closure (Ioo a (e v)) := by
      rw [closure_Ioo heI.1.ne]
      exact ⟨heI.1.le,le_rfl⟩
    have hh := hc.image_closure (mem_image_of_mem e.symm hevcl)
    rwa [e.left_inv hv] at hh
  have hvR : v ∈ closure R := by
    have hc : ContinuousOn e.symm (closure (Ioo (e v) b)) := by
      rw [closure_Ioo heI.2.ne]
      exact e.symm.continuousOn.mono (fun _ ht => htarget ⟨heI.1.le.trans ht.1,ht.2⟩)
    have hevcl : e v ∈ closure (Ioo (e v) b) := by
      rw [closure_Ioo heI.2.ne]
      exact ⟨le_rfl,heI.2.le⟩
    have hh := hc.image_closure (mem_image_of_mem e.symm hevcl)
    rwa [e.left_inv hv] at hh
  refine ⟨U,L,R,e.isOpen_image_symm_of_subset_target isOpen_Ioo
    (Ioo_subset_Icc_self.trans htarget),⟨e v,heI,e.left_inv hv⟩,?_,?_,?_,?_,?_,havoidL,havoidR,hvL,hvR⟩
  · rintro y ⟨t,ht,rfl⟩
    rcases lt_trichotomy t (e v) with hlt | heq | hgt
    · exact Or.inl (Or.inl ⟨t,⟨ht.1,hlt⟩,rfl⟩)
    · left; right
      rw [heq,e.left_inv hv]
      exact mem_singleton v
    · exact Or.inr ⟨t,⟨hgt,ht.2⟩,rfl⟩
  · exact isPreconnected_Ioo.image e.symm (e.symm.continuousOn.mono
      (hLI.trans (Ioo_subset_Icc_self.trans htarget)))
  · exact isPreconnected_Ioo.image e.symm (e.symm.continuousOn.mono
      (hRI.trans (Ioo_subset_Icc_self.trans htarget)))
  · exact (nonempty_Ioo.mpr heI.1).image e.symm
  · exact (nonempty_Ioo.mpr heI.2).image e.symm
end MCWDClassification