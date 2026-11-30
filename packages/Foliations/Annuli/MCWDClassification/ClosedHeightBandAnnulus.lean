module
public import MCWDClassification.AnnulusCoordinateFibres
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

@[expose] public section
open Set Function
noncomputable section
namespace MCWDClassification

/-- Restrict the exact radial law of an enclosing annulus coordinate to a
closed height interval. The resulting homeomorphism includes both boundary
circles; no extension from an open annulus closure is assumed. -/
theorem exists_closed_height_band_homeomorph
    {X : Type*} [TopologicalSpace X]
    (e : OpenPartialHomeomorph X ℂ) (hs : e.source = univ)
    (u : X → ℝ) (k l c d : ℝ) (hk : 0 < k)
    (hnorm : ∀ x, ‖e x‖ = Real.exp (-k * (u x - l)))
    (htarget : {w : ℂ | Real.exp (-k * (d - l)) ≤ ‖w‖ ∧
      ‖w‖ ≤ Real.exp (-k * (c - l))} ⊆ e.target) :
    ∃ E : ↥(u ⁻¹' Icc c d) ≃ₜ
      {w : ℂ | Real.exp (-k * (d - l)) ≤ ‖w‖ ∧
        ‖w‖ ≤ Real.exp (-k * (c - l))},
      ∀ x, (E x : ℂ) = e x := by
  have hforward (x : u ⁻¹' Icc c d) :
      Real.exp (-k * (d - l)) ≤ ‖e x‖ ∧
        ‖e x‖ ≤ Real.exp (-k * (c - l)) := by
    rw [hnorm]
    constructor
    · apply Real.exp_le_exp.mpr
      have h := x.property.2
      nlinarith
    · apply Real.exp_le_exp.mpr
      have h := x.property.1
      nlinarith
  have hback (w : {w : ℂ | Real.exp (-k * (d - l)) ≤ ‖w‖ ∧
      ‖w‖ ≤ Real.exp (-k * (c - l))}) : u (e.symm w) ∈ Icc c d := by
    have he := hnorm (e.symm w)
    rw [e.right_inv (htarget w.property)] at he
    have hlo := w.property.1
    have hhi := w.property.2
    rw [he] at hlo hhi
    have h₀ := Real.exp_le_exp.mp hlo
    have h₁ := Real.exp_le_exp.mp hhi
    constructor <;> nlinarith
  refine ⟨{
    toFun := fun x => ⟨e x, hforward x⟩
    invFun := fun w => ⟨e.symm w, hback w⟩
    left_inv := fun x => Subtype.ext (e.left_inv (by rw [hs]; trivial))
    right_inv := fun w => Subtype.ext (e.right_inv (htarget w.property))
    continuous_toFun := (e.continuousOn.comp_continuous continuous_subtype_val
      (fun x => by rw [hs]; trivial)).subtype_mk _
    continuous_invFun := (e.continuousOn_symm.comp_continuous continuous_subtype_val
      (fun w => htarget w.property)).subtype_mk _ }, fun x => rfl⟩

/-- A nondegenerate inner height band has a closed round-annulus model
with strictly positive and distinct radii. -/
theorem closed_height_band_has_round_annulus_model
    {X : Type*} [TopologicalSpace X]
    (e : OpenPartialHomeomorph X ℂ) (hs : e.source = univ)
    (u : X → ℝ) (k l c d : ℝ) (hk : 0 < k) (hcd : c < d)
    (hnorm : ∀ x, ‖e x‖ = Real.exp (-k * (u x - l)))
    (htarget : {w : ℂ | Real.exp (-k * (d - l)) ≤ ‖w‖ ∧
      ‖w‖ ≤ Real.exp (-k * (c - l))} ⊆ e.target) :
    ∃ a b : ℝ, 0 < a ∧ a < b ∧
      Nonempty (↥(u ⁻¹' Icc c d) ≃ₜ {w : ℂ | a ≤ ‖w‖ ∧ ‖w‖ ≤ b}) := by
  obtain ⟨E, hE⟩ := exists_closed_height_band_homeomorph e hs u k l c d hk hnorm htarget
  refine ⟨Real.exp (-k * (d - l)), Real.exp (-k * (c - l)), Real.exp_pos _, ?_, ⟨E⟩⟩
  apply Real.exp_lt_exp.mpr
  nlinarith

/-- Strict inner height margins put the entire closed radial subannulus
inside the enclosing coordinate target. -/
theorem closed_height_band_model_in_enclosing_annulus
    {X : Type*} [TopologicalSpace X]
    (e : OpenPartialHomeomorph X ℂ) (hs : e.source = univ)
    (u : X → ℝ) (k l r c d : ℝ) (hk : 0 < k)
    (hlc : l < c) (hcd : c < d) (hdr : d < r)
    (hnorm : ∀ x, ‖e x‖ = Real.exp (-k * (u x - l)))
    (ht : e.target = {w : ℂ | Real.exp (-k * (r - l)) < ‖w‖ ∧ ‖w‖ < 1}) :
    ∃ a b : ℝ, 0 < a ∧ a < b ∧
      Nonempty (↥(u ⁻¹' Icc c d) ≃ₜ {w : ℂ | a ≤ ‖w‖ ∧ ‖w‖ ≤ b}) := by
  apply closed_height_band_has_round_annulus_model e hs u k l c d hk hcd hnorm
  intro w hw
  rw [ht]
  constructor
  · apply lt_of_lt_of_le _ hw.1
    apply Real.exp_lt_exp.mpr
    nlinarith
  · apply lt_of_le_of_lt hw.2
    apply Real.exp_lt_one_iff.mpr
    nlinarith

end MCWDClassification
