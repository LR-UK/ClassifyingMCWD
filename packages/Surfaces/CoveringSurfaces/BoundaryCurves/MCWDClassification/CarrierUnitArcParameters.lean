module
public import Mathlib.Topology.Order.ProjIcc
public import Mathlib.Topology.ContinuousOn
public import Mathlib.Tactic
@[expose] public section
noncomputable section
open Set Function
namespace MCWDClassification

/-- Clamping supplies a genuine carrier-valued extension of an actual unit
arc. Every original parameter, endpoint and subinterval image is retained
literally on the unit interval. No global ambient-range hypothesis is used. -/
theorem exists_carrier_unit_arc_parameter
    {X : Type*} [TopologicalSpace X] (S : Set X) (γ : ℝ → X)
    (hc : ContinuousOn γ (Icc 0 1)) (hi : InjOn γ (Icc 0 1))
    (hS : γ '' Icc 0 1 ⊆ S) :
    ∃ δ : ℝ → S,Continuous δ ∧ InjOn δ (Icc 0 1) ∧
      (∀ t ∈ Icc 0 1,(δ t : X) = γ t) ∧
      ∀ J : Set ℝ,J ⊆ Icc 0 1 →
        δ '' J = (Subtype.val : S → X) ⁻¹' (γ '' J) := by
  let β : Icc (0 : ℝ) 1 → S := fun t => ⟨γ t,hS ⟨t,t.property,rfl⟩⟩
  have hβ : Continuous β := hc.domRestrict.subtype_mk _
  let δ : ℝ → S := fun t => β (projIcc 0 1 zero_le_one t)
  have hagree (t : ℝ) (ht : t ∈ Icc 0 1) : (δ t : X) = γ t := by
    dsimp only [δ]
    rw [projIcc_of_mem _ ht]
  refine ⟨δ,hβ.comp continuous_projIcc,?_,hagree,?_⟩
  · intro t ht u hu htu
    apply hi ht hu
    simpa only [hagree t ht,hagree u hu] using congrArg Subtype.val htu
  · intro J hJ
    ext x
    constructor
    · rintro ⟨t,ht,hx⟩
      refine ⟨t,ht,?_⟩
      exact (hagree t (hJ ht)).symm.trans (congrArg Subtype.val hx)
    · rintro ⟨t,ht,hx⟩
      refine ⟨t,ht,Subtype.ext ?_⟩
      exact (hagree t (hJ ht)).trans hx
end MCWDClassification
