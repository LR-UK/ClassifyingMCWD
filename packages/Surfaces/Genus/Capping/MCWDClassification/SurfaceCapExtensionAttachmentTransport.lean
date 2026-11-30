module
public import MCWDClassification.SurfaceLocalDiskExtensionControl
public import MCWDClassification.SurfacePushoutOpenPatches

@[expose] public section
set_option autoImplicit false
noncomputable section
open Set Function Topology CategoryTheory CategoryTheory.Limits
open Convexity.StdSimplex
open DifferentialGeometry.Simplex DifferentialGeometry.Simplex.Attachment
namespace MCWDClassification

set_option backward.isDefEq.respectTransparency false in
/-- A prescribed cap extension survives a later disk attachment on a
disjoint circle. The target is first restricted away from that closed
circle, so its image is proved open in the actual pushout. -/
theorem local_disk_extension_after_disjoint_attachment
    (X : TopCat) (g : TopCat.of (boundary (Fin 3)) ⟶ X)
    (hg : IsClosedEmbedding g)
    (d : Metric.closedBall (0 : ℂ) 1 → X)
    (hdis : Disjoint (range d) (range g))
    (κ : OpenPartialHomeomorph ℂ X) (p : Circle)
    (hp : (p : ℂ) ∈ κ.source)
    (hagree : ∀ v : Metric.closedBall (0 : ℂ) 1, v.val ∈ κ.source → κ v.val = d v)
    (hdetect : ∀ v : Metric.closedBall (0 : ℂ) 1, d v ∈ κ.target → v.val ∈ κ.source) :
    ∃ κ' : OpenPartialHomeomorph ℂ (attachSurfaceTriangle X g),
      (p : ℂ) ∈ κ'.source ∧
      (∀ v : Metric.closedBall (0 : ℂ) 1, v.val ∈ κ'.source →
        κ' v.val = pushout.inr boundaryι g (d v)) ∧
      (∀ v : Metric.closedBall (0 : ℂ) 1,
        pushout.inr boundaryι g (d v) ∈ κ'.target → v.val ∈ κ'.source) := by
  have hdaway : range d ⊆ (range g)ᶜ := by
    intro y hy
    exact fun hyg => Set.disjoint_left.mp hdis hy hyg
  obtain ⟨κ0,h0away,hp0,hagree0,hdetect0⟩ :=
    restrict_local_disk_extension_to_open_neighborhood d κ p hp hagree hdetect
      (range g)ᶜ hg.isClosed_range.isOpen_compl hdaway
  have hgp : g ⁻¹' κ0.target = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro t ht
    exact h0away ht ⟨t,rfl⟩
  have hm : boundaryι ⁻¹' (∅ : Set (coordinateSet ℝ (Fin 3))) = g ⁻¹' κ0.target := by
    rw [preimage_empty,hgp]
  have hopen : IsOpen (pushout.inr boundaryι g '' κ0.target) := by
    simpa only [image_empty,empty_union] using SurfacePushoutPatch.isOpen
      (attachSurfaceTriangle_isPushout X g) isClosedEmbedding_boundaryι.injective hg.injective
      ∅ κ0.target hm isOpen_empty κ0.open_target
  obtain ⟨κ',_hs,_ht,hp',hagree',hdetect'⟩ := transport_local_disk_extension
    (pushout.inr boundaryι g) (attachSurfaceTriangle_core_isClosedEmbedding X g).isEmbedding
    d κ0 p hp0 hagree0 hdetect0 hopen
  exact ⟨κ',hp',hagree',hdetect'⟩

end MCWDClassification
#print axioms MCWDClassification.local_disk_extension_after_disjoint_attachment
