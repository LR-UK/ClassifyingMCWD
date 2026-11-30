module
public import MCWDClassification.ClosedHeightBandAnnulus
public import MCWDClassification.LeafLocalHomeomorph
public import Mathlib.Topology.Connected.Clopen
public import Mathlib.Analysis.Complex.Convex

@[expose] public section
open Set Function
open scoped Topology
noncomputable section
namespace MCWDClassification

/-- A closed round annulus is the exponential image of a convex closed
vertical strip; this supplies connectedness of the whole closed inner band. -/
theorem exp_image_closed_vertical_strip (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    Complex.exp '' {z : ℂ | Real.log a ≤ z.re ∧ z.re ≤ Real.log b} =
      {w : ℂ | a ≤ ‖w‖ ∧ ‖w‖ ≤ b} := by
  ext w
  constructor
  · rintro ⟨z, hz, rfl⟩
    change a ≤ ‖Complex.exp z‖ ∧ ‖Complex.exp z‖ ≤ b
    rw [Complex.norm_exp]
    exact ⟨by simpa only [Real.exp_log ha] using Real.exp_le_exp.mpr hz.1,
      by simpa only [Real.exp_log hb] using Real.exp_le_exp.mpr hz.2⟩
  · intro hw
    have hw0 : 0 < ‖w‖ := ha.trans_le hw.1
    refine ⟨Complex.log w, ?_, Complex.exp_log (norm_pos_iff.mp hw0)⟩
    change Real.log a ≤ (Complex.log w).re ∧ (Complex.log w).re ≤ Real.log b
    rw [Complex.log_re]
    exact ⟨Real.log_le_log ha hw.1, Real.log_le_log hw0 hw.2⟩

theorem isPreconnected_closed_round_annulus (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    IsPreconnected {w : ℂ | a ≤ ‖w‖ ∧ ‖w‖ ≤ b} := by
  rw [← exp_image_closed_vertical_strip a b ha hb]
  exact ((convex_halfSpace_re_ge (Real.log a)).inter
    (convex_halfSpace_re_le (Real.log b))).isPreconnected.image _
      Complex.continuous_exp.continuousOn

/-- A nonempty closed band that is locally the full height interval equals
the corresponding connected inner band of an enclosing region. -/
theorem closed_band_eq_enclosing_subband
    {X : Type*} [TopologicalSpace X] (u : X → ℝ) (A W B : Set X)
    (hA : IsClosed A) (hW : IsOpen W) (hAB : A ⊆ B)
    (l r : ℝ) (hband : A = W ∩ u ⁻¹' Icc l r)
    (hconn : IsPreconnected (B ∩ u ⁻¹' Icc l r)) (hne : A.Nonempty) :
    A = B ∩ u ⁻¹' Icc l r := by
  let C := B ∩ u ⁻¹' Icc l r
  let : PreconnectedSpace C := isPreconnected_iff_preconnectedSpace.mp hconn
  have hAC : A ⊆ C := fun x hx => ⟨hAB hx, (hband ▸ hx).2⟩
  let S : Set C := Subtype.val ⁻¹' A
  have hS : S = Subtype.val ⁻¹' W := by
    ext x
    constructor
    · intro hx
      change (x : X) ∈ W
      exact (hband ▸ (show (x : X) ∈ A from hx)).1
    · intro hx
      change (x : X) ∈ A
      rw [hband]
      exact ⟨hx, x.property.2⟩
  have hSc : IsClosed S := hA.preimage continuous_subtype_val
  have hSo : IsOpen S := by rw [hS]; exact hW.preimage continuous_subtype_val
  obtain ⟨a, ha⟩ := hne
  have hSu : S = univ := (show IsClopen S from ⟨hSc, hSo⟩).eq_univ ⟨⟨a, hAC ha⟩, ha⟩
  apply Subset.antisymm hAC
  intro x hx
  have hxS : (⟨x, hx⟩ : C) ∈ S := by rw [hSu]; trivial
  exact hxS

/-- Identify the exact locally described closed band with an inner
subannulus of an enclosing radial coordinate, including both boundaries. -/
theorem closed_band_round_model_of_enclosing_coordinate
    {X : Type*} [TopologicalSpace X]
    (B : TopologicalSpace.Opens X) (e : OpenPartialHomeomorph B ℂ)
    (hs : e.source = univ) (u : X → ℝ) (k l r c d : ℝ) (hk : 0 < k)
    (hlc : l < c) (hcd : c < d) (hdr : d < r)
    (hnorm : ∀ x : B, ‖e x‖ = Real.exp (-k * (u x - l)))
    (ht : e.target = {w : ℂ | Real.exp (-k * (r - l)) < ‖w‖ ∧ ‖w‖ < 1})
    (A W : Set X) (hA : IsClosed A) (hW : IsOpen W) (hAB : A ⊆ B)
    (hband : A = W ∩ u ⁻¹' Icc c d) (hne : A.Nonempty) :
    ∃ α β : ℝ, 0 < α ∧ α < β ∧
      Nonempty (A ≃ₜ {w : ℂ | α ≤ ‖w‖ ∧ ‖w‖ ≤ β}) := by
  obtain ⟨α, β, hα, hαβ, ⟨E⟩⟩ := closed_height_band_model_in_enclosing_annulus
    e hs (fun x : B => u x) k l r c d hk hlc hcd hdr hnorm ht
  let C : Set X := (B : Set X) ∩ u ⁻¹' Icc c d
  let H : C ≃ₜ {w : ℂ | α ≤ ‖w‖ ∧ ‖w‖ ≤ β} :=
    (plaqueSubtypeHomeomorph (B : Set X) (u ⁻¹' Icc c d)).trans E
  let : PreconnectedSpace {w : ℂ | α ≤ ‖w‖ ∧ ‖w‖ ≤ β} :=
    isPreconnected_iff_preconnectedSpace.mp
      (isPreconnected_closed_round_annulus α β hα (hα.trans hαβ))
  have hRange : range (fun w => (H.symm w : X)) = C := by
    ext x
    constructor
    · rintro ⟨w, rfl⟩
      exact (H.symm w).property
    · intro hx
      exact ⟨H ⟨x, hx⟩, congrArg Subtype.val (H.symm_apply_apply ⟨x, hx⟩)⟩
  have hconn : IsPreconnected C := by
    rw [← hRange]
    exact isPreconnected_range (continuous_subtype_val.comp H.symm.continuous)
  have hAC : A = C := closed_band_eq_enclosing_subband u A W B hA hW hAB c d hband hconn hne
  exact ⟨α, β, hα, hαβ, ⟨(Homeomorph.setCongr hAC).trans H⟩⟩

end MCWDClassification
