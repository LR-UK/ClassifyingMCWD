module
/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
/- Selected original DualCells declarations, pinned
qinz1yang/differential-geometry bafefb7ce5ce7e40417641d67e6e95727b7bba1f.
Apache-2.0; selected statements and proof bodies unchanged. -/
public import MCWDClassification.External.DifferentialGeometry.Topology.PiecewiseLinear.DerivedNeighborhoodManifold
@[expose] public section
open Set Topology
namespace DifferentialGeometry.Topology.PiecewiseLinear
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem mem_faces_of_mem_openSimplex_of_mem_space {K L : Geometry.SimplicialComplex ℝ E}
    (hL : L.faces ⊆ K.faces) {s : Finset E} (hs : s ∈ K.faces) {x : E}
    (hxs : x ∈ openSimplex s) (hxL : x ∈ L.space) : s ∈ L.faces := by
  obtain ⟨t, ht, hxt⟩ := L.mem_space_iff.mp hxL
  exact L.down_closed ht (face_subset_of_mem_openSimplex_of_mem_convexHull K hs (hL ht) hxs hxt)
    (K.nonempty_of_mem_faces hs)

open Classical in
theorem IsFlag.eq_of_image_centroid_eq {K : Geometry.SimplicialComplex ℝ E}
    {d d' : Finset (Finset E)} (hd : IsFlag K d) (hd' : IsFlag K d')
    (h : (d.image fun s => s.centroid ℝ id) = d'.image fun s => s.centroid ℝ id) : d = d' := by
  classical
  apply Finset.Subset.antisymm
  · intro s hs
    have hcs : s.centroid ℝ id ∈ d'.image (fun s => s.centroid ℝ id) :=
      h ▸ Finset.mem_image_of_mem _ hs
    obtain ⟨t, ht, hts⟩ := Finset.mem_image.mp hcs
    have heq := injOn_faces_of_mem_openSimplex K (centroid_mem_openSimplex_of_mem_faces K)
      (hd'.mem_faces ht) (hd.mem_faces hs) hts
    exact heq ▸ ht
  · intro s hs
    have hcs : s.centroid ℝ id ∈ d.image (fun s => s.centroid ℝ id) :=
      h.symm ▸ Finset.mem_image_of_mem _ hs
    obtain ⟨t, ht, hts⟩ := Finset.mem_image.mp hcs
    have heq := injOn_faces_of_mem_openSimplex K (centroid_mem_openSimplex_of_mem_faces K)
      (hd.mem_faces ht) (hd'.mem_faces hs) hts
    exact heq ▸ ht

open Classical in
theorem isConeBase_upperLink (K : Geometry.SimplicialComplex ℝ E) {e : Finset E}
    (he : e ∈ K.faces) : IsConeBase (e.centroid ℝ id) (upperLink K e) :=
  (isConeBase_geometricLink (barycentricSubdivision K)).of_faces_subset
    (upperLink_faces_subset_geometricLink K he)

open Classical in
noncomputable def dualCell (K : Geometry.SimplicialComplex ℝ E) (e : Finset E)
    (he : e ∈ K.faces) : Geometry.SimplicialComplex ℝ E :=
  coneComplex (isConeBase_upperLink K he)

open Classical in
theorem IsFlag.insert_of_subset {K : Geometry.SimplicialComplex ℝ E}
    {d : Finset (Finset E)} (hd : IsFlag K d) {e : Finset E} (he : e ∈ K.faces)
    (hed : ∀ s ∈ d, e ⊆ s) : IsFlag K (insert e d) := by
  classical
  refine ⟨fun s hs => ?_, fun s hs t ht => ?_⟩
  · rcases Finset.mem_insert.mp hs with rfl | hs'
    · exact he
    · exact hd.mem_faces hs'
  · rcases Finset.mem_insert.mp hs with rfl | hs'
    · rcases Finset.mem_insert.mp ht with rfl | ht'
      · exact Or.inl subset_rfl
      · exact Or.inl (hed t ht')
    · rcases Finset.mem_insert.mp ht with rfl | ht'
      · exact Or.inr (hed s hs')
      · exact hd.subset_or_subset hs' ht'

open Classical in
theorem mem_dualCell_faces_iff (K : Geometry.SimplicialComplex ℝ E) {e : Finset E}
    (he : e ∈ K.faces) {u : Finset E} :
    u ∈ (dualCell K e he).faces ↔ ∃ d : Finset (Finset E), IsFlag K d ∧ d.Nonempty ∧
      (∀ s ∈ d, e ⊆ s) ∧ u = d.image fun s => s.centroid ℝ id := by
  classical
  constructor
  · intro hu
    rcases hu with hu | rfl | ⟨s, hs, rfl⟩
    · obtain ⟨d, hd, hne, hlt, rfl⟩ := hu
      exact ⟨d, hd, hne, fun s hs => (hlt s hs).subset, rfl⟩
    · refine ⟨{e}, ?_, Finset.singleton_nonempty e, ?_, by rw [Finset.image_singleton]⟩
      · exact ⟨fun s hs => (Finset.mem_singleton.mp hs).symm ▸ he, fun s hs t ht =>
          Or.inl ((Finset.mem_singleton.mp hs).trans (Finset.mem_singleton.mp ht).symm ▸
            Finset.Subset.refl _)⟩
      · intro s hs
        rw [Finset.mem_singleton.mp hs]
    · obtain ⟨d, hd, _, hlt, rfl⟩ := hs
      refine ⟨insert e d, hd.insert_of_subset he (fun s hs => (hlt s hs).subset),
        Finset.insert_nonempty e d, ?_, (Finset.image_insert _ _ _).symm⟩
      intro s hs
      rcases Finset.mem_insert.mp hs with rfl | hs
      · exact subset_rfl
      · exact (hlt s hs).subset
  · rintro ⟨d, hd, hne, hsub, rfl⟩
    by_cases hed : e ∈ d
    · rcases (d.erase e).eq_empty_or_nonempty with hempty | hrest
      · right
        left
        have hd' : d = {e} := by
          rw [← Finset.insert_erase hed, hempty, Finset.insert_empty]
        rw [hd', Finset.image_singleton]
      · right
        right
        refine ⟨(d.erase e).image fun s => s.centroid ℝ id, ?_, ?_⟩
        · refine ⟨d.erase e, hd.mono (Finset.erase_subset _ _), hrest, ?_, rfl⟩
          intro s hs
          exact Finset.ssubset_iff_subset_ne.mpr
            ⟨hsub s (Finset.mem_of_mem_erase hs), (Finset.ne_of_mem_erase hs).symm⟩
        · simpa only [Finset.insert_erase hed] using
            Finset.image_insert (fun s : Finset E => s.centroid ℝ id) e (d.erase e)
    · left
      refine ⟨d, hd, hne, ?_, rfl⟩
      intro s hs
      exact Finset.ssubset_iff_subset_ne.mpr ⟨hsub s hs, (ne_of_mem_of_not_mem hs hed).symm⟩

open Classical in
theorem mem_dualCell_faces_iff_of_flag {K : Geometry.SimplicialComplex ℝ E} {e : Finset E}
    (he : e ∈ K.faces) {d : Finset (Finset E)} (hd : IsFlag K d) (hne : d.Nonempty) :
    (d.image fun s => s.centroid ℝ id) ∈ (dualCell K e he).faces ↔ ∀ s ∈ d, e ⊆ s := by
  constructor
  · intro hu
    obtain ⟨d', hd', _, hsub, himage⟩ := (mem_dualCell_faces_iff K he).mp hu
    exact hd.eq_of_image_centroid_eq hd' himage ▸ hsub
  · intro hsub
    exact (mem_dualCell_faces_iff K he).mpr ⟨d, hd, hne, hsub, rfl⟩

open Classical in
theorem dualCell_faces_subset (K : Geometry.SimplicialComplex ℝ E) {e : Finset E}
    (he : e ∈ K.faces) : (dualCell K e he).faces ⊆ (barycentricSubdivision K).faces := by
  classical
  rintro s (hs | rfl | ⟨t, ht, rfl⟩)
  · exact upperLink_faces_subset K e hs
  · exact singleton_centroid_mem_barycentricSubdivision K he
  · exact (SimplicialComplex.mem_geometricLink_singleton _ _ _).mp
      (upperLink_faces_subset_geometricLink K he ht) |>.2.2

open Classical in
theorem closedStar_barycentricSubdivision_eq_dualCell (K : Geometry.SimplicialComplex ℝ E)
    {v : E} (hv : {v} ∈ K.faces) :
    closedStar (barycentricSubdivision K) v = (dualCell K {v} hv).space := by
  classical
  apply Subset.antisymm
  · intro x hx
    obtain ⟨u, ⟨hu, hvu⟩, hxu⟩ := mem_iUnion₂.mp hx
    have hvu' := mem_of_mem_convexHull_of_singleton_mem (barycentricSubdivision K)
      ((barycentricSubdivision_isSubdivision K).singleton_mem hv) hu hvu
    obtain ⟨d, hd, hne, himage⟩ := hu
    obtain ⟨s, hs, hcs⟩ := Finset.mem_image.mp (himage ▸ hvu')
    have hseq : s = {v} := injOn_faces_of_mem_openSimplex K
      (centroid_mem_openSimplex_of_mem_faces K) (hd.mem_faces hs) hv
      (by simpa only [Finset.centroid_singleton, id_eq] using hcs)
    have hsing : {v} ∈ d := hseq ▸ hs
    refine (dualCell K {v} hv).convexHull_subset_space
      ((mem_dualCell_faces_iff K hv).mpr ⟨d, hd, hne, ?_, himage⟩) hxu
    intro t ht
    rcases hd.subset_or_subset hsing ht with h | h
    · exact h
    · rcases Finset.subset_singleton_iff.mp h with h | h
      · exact ((K.nonempty_of_mem_faces (hd.mem_faces ht)).ne_empty h).elim
      · rw [h]
  · intro x hx
    obtain ⟨u, hu, hxu⟩ := (dualCell K {v} hv).mem_space_iff.mp hx
    obtain ⟨d, hd, hne, hsub, himage⟩ := (mem_dualCell_faces_iff K hv).mp hu
    have hins : insert v u ∈ (barycentricSubdivision K).faces := by
      refine ⟨insert {v} d, hd.insert_of_subset hv hsub, Finset.insert_nonempty _ _, ?_⟩
      simp only [himage, Finset.image_insert, Finset.centroid_singleton, id_eq]
    exact mem_biUnion (x := insert v u) ⟨hins, subset_convexHull ℝ _ (by simp)⟩
      (convexHull_mono (Finset.coe_subset.mpr (Finset.subset_insert v u)) hxu)

open Classical in
theorem starComplex_barycentricSubdivision_eq_dualCell (K : Geometry.SimplicialComplex ℝ E)
    {v : E} (hv : {v} ∈ K.faces) :
    starComplex (barycentricSubdivision K) v = dualCell K {v} hv := by
  classical
  have hspace := (starComplex_space (barycentricSubdivision K) v
    ((barycentricSubdivision_isSubdivision K).singleton_mem hv)).trans
      (closedStar_barycentricSubdivision_eq_dualCell K hv)
  ext s
  constructor
  · intro hs
    have hx : s.centroid ℝ id ∈ (starComplex (barycentricSubdivision K) v).space :=
      (starComplex _ _).convexHull_subset_space hs
        (s.centroid_mem_convexHull ((starComplex _ _).nonempty_of_mem_faces hs))
    rw [hspace] at hx
    exact mem_faces_of_mem_openSimplex_of_mem_space (dualCell_faces_subset K hv) hs.1
      (centroid_mem_openSimplex ((barycentricSubdivision K).nonempty_of_mem_faces hs.1)) hx
  · intro hs
    have hx : s.centroid ℝ id ∈ (dualCell K {v} hv).space :=
      (dualCell K {v} hv).convexHull_subset_space hs
        (s.centroid_mem_convexHull ((dualCell K {v} hv).nonempty_of_mem_faces hs))
    rw [← hspace] at hx
    exact mem_faces_of_mem_openSimplex_of_mem_space (starComplex_faces_subset _ _)
      (dualCell_faces_subset K hv hs) (centroid_mem_openSimplex
        ((dualCell K {v} hv).nonempty_of_mem_faces hs)) hx

open Classical in
theorem dualCell_faces_inter (K : Geometry.SimplicialComplex ℝ E) {e f : Finset E}
    (he : e ∈ K.faces) (hf : f ∈ K.faces) (hef : e ∪ f ∈ K.faces) :
    (dualCell K e he).faces ∩ (dualCell K f hf).faces = (dualCell K (e ∪ f) hef).faces := by
  classical
  ext u
  constructor
  · rintro ⟨hu, hv⟩
    obtain ⟨d, hd, hne, rfl⟩ := dualCell_faces_subset K he hu
    have he' := (mem_dualCell_faces_iff_of_flag he hd hne).mp hu
    have hf' := (mem_dualCell_faces_iff_of_flag hf hd hne).mp hv
    exact (mem_dualCell_faces_iff_of_flag hef hd hne).mpr fun s hs =>
      Finset.union_subset (he' s hs) (hf' s hs)
  · intro hu
    obtain ⟨d, hd, hne, rfl⟩ := dualCell_faces_subset K hef hu
    have hef' := (mem_dualCell_faces_iff_of_flag hef hd hne).mp hu
    exact ⟨(mem_dualCell_faces_iff_of_flag he hd hne).mpr fun s hs =>
        Finset.subset_union_left.trans (hef' s hs),
      (mem_dualCell_faces_iff_of_flag hf hd hne).mpr fun s hs =>
        Finset.subset_union_right.trans (hef' s hs)⟩

open Classical in
theorem subset_or_subset_of_centroid_mem_face (K : Geometry.SimplicialComplex ℝ E)
    {e f u : Finset E} (he : e ∈ K.faces) (hf : f ∈ K.faces)
    (hu : u ∈ (barycentricSubdivision K).faces)
    (heu : e.centroid ℝ id ∈ u) (hfu : f.centroid ℝ id ∈ u) : e ⊆ f ∨ f ⊆ e := by
  classical
  obtain ⟨d, hd, _, rfl⟩ := hu
  obtain ⟨e', he', hce⟩ := Finset.mem_image.mp heu
  obtain ⟨f', hf', hcf⟩ := Finset.mem_image.mp hfu
  have heq := injOn_faces_of_mem_openSimplex K (centroid_mem_openSimplex_of_mem_faces K)
    (hd.mem_faces he') he hce
  have hfq := injOn_faces_of_mem_openSimplex K (centroid_mem_openSimplex_of_mem_faces K)
    (hd.mem_faces hf') hf hcf
  exact heq ▸ hfq ▸ hd.subset_or_subset he' hf'

end DifferentialGeometry.Topology.PiecewiseLinear
#print axioms DifferentialGeometry.Topology.PiecewiseLinear.mem_faces_of_mem_openSimplex_of_mem_space
#print axioms DifferentialGeometry.Topology.PiecewiseLinear.IsFlag.eq_of_image_centroid_eq
#print axioms DifferentialGeometry.Topology.PiecewiseLinear.isConeBase_upperLink
#print axioms DifferentialGeometry.Topology.PiecewiseLinear.dualCell
#print axioms DifferentialGeometry.Topology.PiecewiseLinear.IsFlag.insert_of_subset
#print axioms DifferentialGeometry.Topology.PiecewiseLinear.mem_dualCell_faces_iff
#print axioms DifferentialGeometry.Topology.PiecewiseLinear.mem_dualCell_faces_iff_of_flag
#print axioms DifferentialGeometry.Topology.PiecewiseLinear.dualCell_faces_subset
#print axioms DifferentialGeometry.Topology.PiecewiseLinear.closedStar_barycentricSubdivision_eq_dualCell
#print axioms DifferentialGeometry.Topology.PiecewiseLinear.starComplex_barycentricSubdivision_eq_dualCell
#print axioms DifferentialGeometry.Topology.PiecewiseLinear.dualCell_faces_inter
#print axioms DifferentialGeometry.Topology.PiecewiseLinear.subset_or_subset_of_centroid_mem_face
