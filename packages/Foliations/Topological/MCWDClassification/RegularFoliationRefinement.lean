module
public import MCWDClassification.ProngedModels
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Analysis.Complex.ReImTopology
public import Mathlib.Topology.OpenPartialHomeomorph.Basic

/-! # Leaf comparison in regular foliation charts

Source: source/MCWD.pdf, the local-model definition and the uniqueness
argument following Theorem 4.6. Model leaves have empty interior.
A connected set containing every regular plaque it meets has one height
unless it contains an open strip. This gives equality of local plaques
at a regular chart under containment of whole leaves.
-/
@[expose] public section
open Set
noncomputable section
namespace MCWDClassification.ProngedModels

theorem interior_two_heights (a b : ℝ) :
    interior (Complex.im ⁻¹' ({a, b} : Set ℝ)) = ∅ := by
  have hfinite : interior ({a, b} : Set ℝ) = ∅ := by
    rw [show ({a, b} : Set ℝ) = {a} ∪ {b} by ext x; simp [or_comm]]
    rw [interior_union_isClosed_of_interior_empty isClosed_singleton (interior_singleton b),
      interior_singleton a]
  rw [Complex.interior_preimage_im, hfinite, preimage_empty]

theorem interior_oneProngLevel (z : ℂ) :
    interior {w : ℂ | oneProngRelated z w} = ∅ := by
  by_cases hz : z ∈ oneProngDomain
  · obtain ⟨a, ha, rfl⟩ := hz
    let L : Set ℂ := {w | oneProngRelated (a ^ 2) w}
    have hpre : (fun w : ℂ => w ^ 2) ⁻¹' L ⊆
        Complex.im ⁻¹' ({a.im, -a.im} : Set ℝ) := by
      intro w hw
      have hraw : w ∈ rawProngLevel 2 a := hw
      rcases raw_two_height hraw with h | h <;> simp [h]
    have hsmall : interior ((fun w : ℂ => w ^ 2) ⁻¹' L) = ∅ := by
      apply Subset.antisymm
      · intro w hw
        have := interior_mono hpre hw
        rwa [interior_two_heights] at this
      · exact empty_subset _
    have hpreInt : (fun w : ℂ => w ^ 2) ⁻¹' interior L = ∅ := by
      rw [(Complex.isOpenQuotientMap_pow 2).isOpenMap.preimage_interior_eq_interior_preimage
        (continuous_id.pow 2) L]
      exact hsmall
    change interior L = ∅
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro w hw
    obtain ⟨v, hv⟩ := (Complex.isOpenQuotientMap_pow 2).surjective w
    change v ^ 2 = w at hv
    have : v ∈ (fun v : ℂ => v ^ 2) ⁻¹' interior L := by
      change v ^ 2 ∈ interior L
      rwa [hv]
    rw [hpreInt] at this
    exact this
  · have he : {w : ℂ | oneProngRelated z w} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro w hw
      exact hz (oneProngRelated_target_mem (oneProngRelated_symm hw))
    rw [he, interior_empty]

theorem interior_rawProngLevel {m : ℕ} (hm : 0 < m) (z : ℂ) :
    interior (rawProngLevel m z) = ∅ := by
  let : NeZero m := ⟨Nat.ne_of_gt hm⟩
  change interior ((fun w : ℂ => w ^ m) ⁻¹' {v | oneProngRelated (z ^ m) v}) = ∅
  rw [← (Complex.isOpenQuotientMap_pow m).isOpenMap.preimage_interior_eq_interior_preimage
    (continuous_id.pow m) _, interior_oneProngLevel, preimage_empty]

theorem interior_prongLeaf {m : ℕ} (hm : 0 < m) (z : ℂ) :
    interior (prongLeaf m z) = ∅ := by
  apply Subset.antisymm
  · intro w hw
    have := interior_mono
      (pathComponentIn_subset (F := rawProngLevel m z) (x := z)) hw
    rwa [interior_rawProngLevel hm] at this
  · exact empty_subset _

end MCWDClassification.ProngedModels

namespace MCWDClassification

/-- Every leaf has empty interior, directly from its local pronged charts. -/
theorem TopologicalSingularFoliation.interior_leaf_eq_empty
    {M : Type*} [TopologicalSpace M] [LocallyPathConnectedSpace M]
    (C : TopologicalSingularFoliation M) (a : M) :
    interior (C.leaf a) = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro b hb
  obtain ⟨m, hm, e, hbe, _, _, hmodel⟩ := C.local_model b
  let V := e.source ∩ interior (C.leaf a)
  have hV : IsOpen V := e.open_source.inter isOpen_interior
  have hbV : b ∈ V := ⟨hbe, hb⟩
  let P := pathComponentIn V b
  have hP : IsOpen P := hV.pathComponentIn b
  have hbP : b ∈ P := mem_pathComponentIn_self hbV
  have hPs : P ⊆ e.source := pathComponentIn_subset.trans inter_subset_left
  have hPc : P ⊆ C.leaf b ∩ e.source := by
    intro z hz
    refine ⟨?_, hPs hz⟩
    rw [← C.leaf_eq a b (interior_subset hb)]
    exact interior_subset (pathComponentIn_subset hz).2
  have hPplaque : P ⊆ pathComponentIn (C.leaf b ∩ e.source) b :=
    (isPathConnected_pathComponentIn hbV).subset_pathComponentIn hbP hPc
  have hImage : e '' P ⊆ ProngedModels.prongLeaf m (e b) := by
    rw [← hmodel b hbe]
    exact image_mono hPplaque
  have hImageOpen : IsOpen (e '' P) := e.isOpen_image_of_subset_source hP hPs
  have hmem : e b ∈ interior (ProngedModels.prongLeaf m (e b)) :=
    hImageOpen.subset_interior_iff.mpr hImage ⟨b, hbP, rfl⟩
  rw [ProngedModels.interior_prongLeaf hm] at hmem
  exact hmem

end MCWDClassification

namespace MCWDClassification.ProngedModels

/-- A connected set of a regular model that contains each horizontal plaque
it meets cannot have more than one height unless it has interior. -/
theorem height_eq_of_preconnected_saturated_empty_interior
    (S : Set ℂ) (hS : S ⊆ modelSquare) (hc : IsPreconnected S)
    (hsat : ∀ z ∈ S, modelSquare ∩ {w | w.im = z.im} ⊆ S)
    (hi : interior S = ∅) :
    ∀ a ∈ S, ∀ b ∈ S, a.im = b.im := by
  have hnlt : ∀ a ∈ S, ∀ b ∈ S, ¬ a.im < b.im := by
    intro a ha b hb hab
    let O : Set ℂ := modelSquare ∩ Complex.im ⁻¹' Ioo a.im b.im
    have hO : IsOpen O :=
      isOpen_modelSquare.inter (isOpen_Ioo.preimage Complex.continuous_im)
    have hOS : O ⊆ S := by
      intro z hz
      have hrange : z.im ∈ Complex.im '' S :=
        (hc.image _ Complex.continuous_im.continuousOn).Icc_subset
          ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩ ⟨hz.2.1.le, hz.2.2.le⟩
      obtain ⟨w, hw, hwz⟩ := hrange
      exact hsat w hw ⟨hz.1, hwz.symm⟩
    let z : ℂ := ⟨0, (a.im + b.im) / 2⟩
    have hzO : z ∈ O := by
      have haQ := (hS ha).2
      have hbQ := (hS hb).2
      have haB := abs_lt.mp haQ
      have hbB := abs_lt.mp hbQ
      refine ⟨⟨by norm_num [z], ?_⟩, ?_, ?_⟩
      · change |(a.im + b.im) / 2| < 1
        rw [abs_lt]
        constructor <;> linarith
      · change a.im < (a.im + b.im) / 2
        linarith
      · change (a.im + b.im) / 2 < b.im
        linarith
    have hzint : z ∈ interior S := hO.subset_interior_iff.mpr hOS hzO
    rw [hi] at hzint
    exact hzint
  intro a ha b hb
  by_contra h
  rcases lt_or_gt_of_ne h with hab | hab
  · exact hnlt a ha b hb hab
  · exact hnlt b hb a ha hab

end MCWDClassification.ProngedModels


namespace MCWDClassification

theorem TopologicalSingularFoliation.regular_local_eq_of_refinement
    {M : Type*} [TopologicalSpace M] [LocallyPathConnectedSpace M]
    (C D : TopologicalSingularFoliation M)
    (hrefine : ∀ x, C.leaf x ⊆ D.leaf x)
    (a : M) (e : OpenPartialHomeomorph M ℂ)
    (ha : a ∈ e.source) (het : e.target = ProngedModels.modelSquare)
    (hmodel : ∀ y ∈ e.source,
      e '' pathComponentIn (C.leaf y ∩ e.source) y =
        ProngedModels.modelSquare ∩ {w | w.im = (e y).im}) :
    pathComponentIn (C.leaf a ∩ e.source) a =
      pathComponentIn (D.leaf a ∩ e.source) a := by
  let P := pathComponentIn (D.leaf a ∩ e.source) a
  have haF : a ∈ D.leaf a ∩ e.source := ⟨D.point_mem a, ha⟩
  have haP : a ∈ P := mem_pathComponentIn_self haF
  have hPs : P ⊆ e.source := pathComponentIn_subset.trans inter_subset_right
  let S := e '' P
  have hST : S ⊆ e.target := by
    rintro z ⟨w, hw, rfl⟩
    exact e.map_source (hPs hw)
  have hSQ : S ⊆ ProngedModels.modelSquare := het ▸ hST
  have hSc : IsPreconnected S :=
    (isPathConnected_pathComponentIn haF).isConnected.isPreconnected.image e
      (e.continuousOn.mono hPs)
  have hSi : interior S = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro z hz
    have hopen : IsOpen (e.symm '' interior S) :=
      e.symm.isOpen_image_of_subset_source isOpen_interior (interior_subset.trans hST)
    have hback : e.symm '' interior S ⊆ D.leaf a := by
      rintro _ ⟨v, hv, rfl⟩
      obtain ⟨b, hb, rfl⟩ := interior_subset hv
      simpa only [e.left_inv (hPs hb)] using (pathComponentIn_subset hb).1
    have hmem : e.symm z ∈ interior (D.leaf a) :=
      hopen.subset_interior_iff.mpr hback ⟨z, hz, rfl⟩
    rw [D.interior_leaf_eq_empty a] at hmem
    exact hmem
  have hSsat : ∀ z ∈ S, ProngedModels.modelSquare ∩ {w | w.im = z.im} ⊆ S := by
    intro z hz w hw
    obtain ⟨b, hb, rfl⟩ := hz
    rw [← hmodel b (hPs hb)] at hw
    obtain ⟨c, hc, rfl⟩ := hw
    refine ⟨c, ?_, rfl⟩
    have hbD : b ∈ D.leaf a := (pathComponentIn_subset hb).1
    have hsub : C.leaf b ∩ e.source ⊆ D.leaf a ∩ e.source := by
      intro x hx
      refine ⟨?_, hx.2⟩
      rw [D.leaf_eq a b hbD]
      exact hrefine b hx.1
    have hcD : c ∈ pathComponentIn (D.leaf a ∩ e.source) b :=
      pathComponentIn_mono hsub hc
    rwa [pathComponentIn_congr hb] at hcD
  have hheight := ProngedModels.height_eq_of_preconnected_saturated_empty_interior
    S hSQ hSc hSsat hSi
  apply Subset.antisymm
  · exact pathComponentIn_mono (inter_subset_inter_left e.source (hrefine a))
  · intro w hw
    have him : e w ∈ e '' pathComponentIn (C.leaf a ∩ e.source) a := by
      rw [hmodel a ha]
      exact ⟨hSQ ⟨w, hw, rfl⟩, hheight (e w) ⟨w, hw, rfl⟩ (e a) ⟨a, haP, rfl⟩⟩
    obtain ⟨v, hv, hvw⟩ := him
    have hvw' : v = w :=
      e.injOn (pathComponentIn_subset hv).2 (hPs hw) hvw
    simpa only [hvw'] using hv

end MCWDClassification
