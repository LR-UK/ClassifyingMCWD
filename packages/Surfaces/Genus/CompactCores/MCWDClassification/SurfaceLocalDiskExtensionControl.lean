module
public import MCWDClassification.SurfacePrescribedDiskLocalExtension
public import Mathlib.Topology.OpenPartialHomeomorph.IsImage

@[expose] public section
set_option autoImplicit false
noncomputable section
open Set Function Topology
namespace MCWDClassification

set_option backward.isDefEq.respectTransparency false in
/-- A prescribed disk extension can be confined to any open neighbourhood
of the entire disk while retaining agreement and reverse patch detection. -/
theorem restrict_local_disk_extension_to_open_neighborhood
    {Y : Type*} [TopologicalSpace Y]
    (d : Metric.closedBall (0 : ℂ) 1 → Y)
    (κ : OpenPartialHomeomorph ℂ Y)
    (p : Circle) (hp : (p : ℂ) ∈ κ.source)
    (hagree : ∀ v : Metric.closedBall (0 : ℂ) 1, v.val ∈ κ.source → κ v.val = d v)
    (hdetect : ∀ v : Metric.closedBall (0 : ℂ) 1, d v ∈ κ.target → v.val ∈ κ.source)
    (W : Set Y) (hW : IsOpen W) (hDW : range d ⊆ W) :
    ∃ κ' : OpenPartialHomeomorph ℂ Y,
      κ'.target ⊆ W ∧ (p : ℂ) ∈ κ'.source ∧
      (∀ v : Metric.closedBall (0 : ℂ) 1, v.val ∈ κ'.source → κ' v.val = d v) ∧
      (∀ v : Metric.closedBall (0 : ℂ) 1, d v ∈ κ'.target → v.val ∈ κ'.source) := by
  let κ' := (κ.symm.restrOpen W hW).symm
  refine ⟨κ',?_,?_,?_,?_⟩
  · intro y hy
    exact hy.2
  · change (p : ℂ) ∈ κ.source ∧ κ p ∈ W
    refine ⟨hp,?_⟩
    change κ (unitDiskBoundaryPoint p).val ∈ W
    rw [hagree (unitDiskBoundaryPoint p) hp]
    exact hDW ⟨unitDiskBoundaryPoint p,rfl⟩
  · intro v hv
    change κ v.val = d v
    exact hagree v hv.1
  · intro v hv
    change v.val ∈ κ.source ∧ κ v.val ∈ W
    have hvs := hdetect v hv.1
    refine ⟨hvs,?_⟩
    rw [hagree v hvs]
    exact hDW ⟨v,rfl⟩

/-- A local extension is retained by an embedding whenever its whole
target patch has open image. This is the transport needed after later,
disjoint cap attachments. -/
theorem transport_local_disk_extension
    {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    (j : Y → Z) (hj : IsEmbedding j)
    (d : Metric.closedBall (0 : ℂ) 1 → Y)
    (κ : OpenPartialHomeomorph ℂ Y)
    (p : Circle) (hp : (p : ℂ) ∈ κ.source)
    (hagree : ∀ v : Metric.closedBall (0 : ℂ) 1, v.val ∈ κ.source → κ v.val = d v)
    (hdetect : ∀ v : Metric.closedBall (0 : ℂ) 1, d v ∈ κ.target → v.val ∈ κ.source)
    (hopen : IsOpen (j '' κ.target)) :
    ∃ κ' : OpenPartialHomeomorph ℂ Z,
      κ'.source = κ.source ∧ κ'.target = j '' κ.target ∧
      (p : ℂ) ∈ κ'.source ∧
      (∀ v : Metric.closedBall (0 : ℂ) 1, v.val ∈ κ'.source → κ' v.val = j (d v)) ∧
      (∀ v : Metric.closedBall (0 : ℂ) 1, j (d v) ∈ κ'.target → v.val ∈ κ'.source) := by
  let h := κ.toHomeomorphSourceTarget.trans (hj.homeomorphImage κ.target)
  obtain ⟨κ',hs,ht,hval⟩ := exists_partial_chart_with_exact_regions
    κ.source κ.open_source (j '' κ.target) hopen h ⟨p,hp⟩
  refine ⟨κ',hs,ht,?_,?_,?_⟩
  · rw [hs]
    exact hp
  · intro v hv
    have hvs : v.val ∈ κ.source := (Set.ext_iff.mp hs v.val).mp hv
    rw [hval ⟨v.val,hvs⟩]
    change j (κ v.val) = j (d v)
    rw [hagree v hvs]
  · intro v hv
    have hm : j (d v) ∈ j '' κ.target := (Set.ext_iff.mp ht (j (d v))).mp hv
    obtain ⟨y,hy,hjy⟩ := hm
    have hyv : y = d v := hj.injective hjy
    rw [hs]
    exact hdetect v (hyv ▸ hy)

end MCWDClassification
#print axioms MCWDClassification.restrict_local_disk_extension_to_open_neighborhood
#print axioms MCWDClassification.transport_local_disk_extension
