module
public import MCWDClassification.ConnectedCoordinateBand
public import Mathlib.Topology.Connected.Clopen

@[expose] public section
open Set Function
open scoped Topology
namespace MCWDClassification

/-- The connected interior of a closed coordinate band is the entire
component of the open height interval. Closedness prevents the component
from leaving the band's coordinate neighbourhood at an interior height. -/
theorem interior_closed_band_eq_component
    {X : Type*} [TopologicalSpace X] (u : X → ℝ)
    (hu : Continuous u) (ho : IsOpenMap u)
    (A W : Set X) (hA : IsClosed A) (hW : IsOpen W)
    {l r : ℝ} (hlr : l < r) (hband : A = W ∩ u ⁻¹' Icc l r)
    (hconn : IsPreconnected (interior A)) (a : X) (ha : a ∈ interior A) :
    interior A = connectedComponentIn (u ⁻¹' Ioo l r) a := by
  have hi := (coordinate_band_interior_and_closure u hu ho A W hA hW hlr hband).1
  have hsub : interior A ⊆ u ⁻¹' Ioo l r := by rw [hi]; exact inter_subset_right
  have hforward := hconn.subset_connectedComponentIn ha hsub
  let C := connectedComponentIn (u ⁻¹' Ioo l r) a
  let : PreconnectedSpace C :=
    isPreconnected_iff_preconnectedSpace.mp isPreconnected_connectedComponentIn
  let B : Set C := Subtype.val ⁻¹' interior A
  have hBeq : B = Subtype.val ⁻¹' A := by
    ext x
    constructor
    · intro hx
      exact (show (x : X) ∈ A from interior_subset (show (x : X) ∈ interior A from hx))
    · intro hx
      have hheight := connectedComponentIn_subset (u ⁻¹' Ioo l r) a x.property
      change (x : X) ∈ interior A
      rw [hi]
      exact ⟨(hband ▸ hx).1, hheight⟩
  have hBc : IsClosed B := by rw [hBeq]; exact hA.preimage continuous_subtype_val
  have hBo : IsOpen B := isOpen_interior.preimage continuous_subtype_val
  have hBu : B = univ := (show IsClopen B from ⟨hBc, hBo⟩).eq_univ
    ⟨⟨a, hforward ha⟩, ha⟩
  apply Subset.antisymm hforward
  intro x hx
  have hm : (⟨x, hx⟩ : C) ∈ B := by rw [hBu]; trivial
  exact hm

/-- The exact closed leaf saturation is the closure of its open height
component. This identifies the closed set in Theorem 4.7 with the component
used by the conformal annulus construction. -/
theorem saturation_eq_closure_height_component
    {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    (D : SingularAnalyticFoliation M) (u : M → ℝ)
    (hu : Continuous u) (ho : IsOpenMap u) (K W : Set M)
    (hW : IsOpen W) (hAW : D.saturation K ⊆ W)
    (hclosed : IsClosed (D.saturation K))
    (hleaf : ∀ x ∈ K, D.leaf x = levelComponent u x)
    (hfibre : ∀ t : ℝ, IsPreconnected ({x | u x = t} ∩ W))
    {l r : ℝ} (hlr : l < r) (hKi : u '' K = Icc l r)
    (hAi : u '' D.saturation K = Icc l r) (a : M)
    (ha : a ∈ interior (D.saturation K)) :
    D.saturation K = closure (connectedComponentIn (u ⁻¹' Ioo l r) a) := by
  obtain ⟨hband, _, hclosure⟩ := saturation_coordinate_band_interior_and_closure
    D u hu ho K W hW hAW hclosed hleaf hfibre hlr hKi
  have hc := isConnected_interior_coordinate_band u hu ho _ W hclosed hW hlr hband hAi hfibre
  rw [← interior_closed_band_eq_component u hu ho _ W hclosed hW hlr hband hc.isPreconnected a ha]
  exact hclosure.symm

end MCWDClassification
