module
public import MCWDClassification.ExplicitIntervalPrimalDrawing

@[expose] public section
noncomputable section
open Set Function unitInterval
open scoped Graph
attribute [local instance] Classical.propDecidable
namespace Graph
variable {α β : Type*} {G : Graph α β}

/-- Exact named endpoint incidence and injective unit arcs rule out loops,
without assuming a drawing or a looplessness conclusion. -/
theorem not_isLoopAt_of_exact_unit_arc_incidence
    (F : Finset β) (d : β → ℝ → α)
    (hInc : ∀ a x,G.Inc a x ↔ a ∈ F ∧ (x = d a 0 ∨ x = d a 1))
    (hinj : ∀ a ∈ F,InjOn (d a) (Icc 0 1)) (a : β) (x : α) :
    ¬ G.IsLoopAt a x := by
  intro hl
  have ha : a ∈ F := (hInc a x).mp hl.inc |>.1
  have h0 : G.Inc a (d a 0) := (hInc a _).mpr ⟨ha,Or.inl rfl⟩
  have h1 : G.Inc a (d a 1) := (hInc a _).mpr ⟨ha,Or.inr rfl⟩
  have heq : d a 0 = d a 1 := (hl.eq_of_inc h0).symm.trans (hl.eq_of_inc h1)
  have h01 : (0 : ℝ) = 1 := hinj a ha ⟨le_rfl,zero_le_one⟩ ⟨zero_le_one,le_rfl⟩ heq
  norm_num at h01

/-- For an exact named unit-arc incidence relation, degree is precisely the
number of incident carrier names. Looplessness is DERIVED from injectivity;
parallel named edges remain separate terms of the finite filter. -/
theorem degree_eq_filter_card_of_exact_unit_arc_incidence [G.Finite]
    (F : Finset β) (d : β → ℝ → α)
    (hInc : ∀ a x,G.Inc a x ↔ a ∈ F ∧ (x = d a 0 ∨ x = d a 1))
    (hinj : ∀ a ∈ F,InjOn (d a) (Icc 0 1)) (x : α) :
    G.degree x = (F.filter (fun a => x = d a 0 ∨ x = d a 1)).card := by
  classical
  have hset : G.incidenceSet x =
      (F.filter (fun a => x = d a 0 ∨ x = d a 1) : Set β) := by
    ext a
    simp only [mem_incidenceSet,Finset.mem_coe,Finset.mem_filter]
    exact hInc a x
  rw [G.degree_eq_ncard_incidenceSet
    (fun a => not_isLoopAt_of_exact_unit_arc_incidence F d hInc hinj a x),
    hset,Set.ncard_coe_finset]

end Graph

