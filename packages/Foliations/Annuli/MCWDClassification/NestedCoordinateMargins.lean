module
public import MCWDClassification.FoliationSaturationCoordinate
public import Mathlib.Topology.Maps.Basic

@[expose] public section
open Set
namespace MCWDClassification

/-- Compact containment in a connected outer set supplies strict margins
between the inner coordinate extrema and the outer coordinate extrema. -/
theorem exists_nested_coordinate_margins
    {X : Type*} [TopologicalSpace X] (u : X → ℝ)
    (hu : Continuous u) (ho : IsOpenMap u) (K L : Set X)
    (hK : IsCompact K) (hne : K.Nonempty) (hL : IsCompact L)
    (hc : IsConnected L) (hKL : K ⊆ interior L) :
    ∃ l a b r : ℝ, l < a ∧ a ≤ b ∧ b < r ∧
      u '' L = Icc l r ∧ ∀ x ∈ K, a ≤ u x ∧ u x ≤ b := by
  let l := sInf (u '' L)
  let r := sSup (u '' L)
  let a := sInf (u '' K)
  let b := sSup (u '' K)
  have him : u '' L = Icc l r :=
    eq_Icc_of_connected_compact (hc.image u hu.continuousOn) (hL.image hu)
  have hinside : u '' interior L ⊆ interior (u '' L) :=
    interior_maximal (image_mono interior_subset) (ho _ isOpen_interior)
  have hstrict : ∀ x ∈ K, l < u x ∧ u x < r := by
    intro x hx
    have hi := hinside (mem_image_of_mem u (hKL hx))
    rw [him, interior_Icc] at hi
    exact hi
  have hcomp := hK.image hu
  have hne' := hne.image u
  obtain ⟨x, hx, hxa⟩ := hcomp.sInf_mem hne'
  obtain ⟨y, hy, hyb⟩ := hcomp.sSup_mem hne'
  have hbounds : ∀ z ∈ K, a ≤ u z ∧ u z ≤ b := by
    intro z hz
    exact ⟨csInf_le hcomp.bddBelow (mem_image_of_mem u hz),
      le_csSup hcomp.bddAbove (mem_image_of_mem u hz)⟩
  refine ⟨l, a, b, r, ?_, ?_, ?_, him, hbounds⟩
  · change l < sInf (u '' K)
    rw [← hxa]
    exact (hstrict x hx).1
  · exact (hbounds x hx).1.trans (hbounds x hx).2
  · change sSup (u '' K) < r
    rw [← hyb]
    exact (hstrict y hy).2

end MCWDClassification
