module
public import Mathlib.Logic.Function.Basic
@[expose] public section
noncomputable section
open Function
namespace MCWDClassification
/-- Extend preferred witnesses along an injection, keeping them LITERALLY
at their original indices, while retaining the pointwise certificate.
This is used to fill peripheral physical-edge axes without changing the
already measured relative-edge axes. -/
theorem exists_subfamily_witness_extension
    {ι κ α : Type*} (i : ι → κ) (hi : Injective i) (P : κ → α → Prop)
    (preferred : ι → α) (hp : ∀ a,P (i a) (preferred a))
    (h : ∀ b,∃ x,P b x) :
    ∃ full : κ → α,(∀ b,P b (full b)) ∧ ∀ a,full (i a) = preferred a := by
  classical
  let default (b : κ) : α := Classical.choose (h b)
  have hd (b : κ) : P b (default b) := Classical.choose_spec (h b)
  let full := Function.extend i preferred default
  have hsame (a : ι) : full (i a) = preferred a := hi.extend_apply preferred default a
  refine ⟨full,?_,hsame⟩
  intro b
  by_cases hb : ∃ a,i a = b
  · obtain ⟨a,rfl⟩ := hb
    rw [hsame]
    exact hp a
  · change P b (Function.extend i preferred default b)
    rw [Function.extend_apply' preferred default b hb]
    exact hd b
end MCWDClassification
