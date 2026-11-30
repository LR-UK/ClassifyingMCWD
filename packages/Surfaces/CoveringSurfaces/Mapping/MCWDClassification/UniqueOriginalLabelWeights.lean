module
public import Schoenflies.Graph.Degree
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
@[expose] public section
noncomputable section
open Set Function
open scoped Graph BigOperators
attribute [local instance] Classical.propDecidable
namespace MCWDClassification

/-- Unique ORIGINAL cut labels choose ONE global edge weight from the
per-cut values, independent of the sourcepiece or retained subgraph.
The weight is zero off the original finite edge family; no compatibility
between separately supplied weight functions is assumed. -/
theorem exists_unique_original_label_weights
    {β ι : Type*} [Nonempty ι] (F : Finset β) (T : ι → Finset β)
    (hlabels : ∀ e ∈ F,∃! i,e ∈ T i) (κ : ι → β → ℝ)
    (hκ : ∀ i,∀ e ∈ F,e ∈ T i → 0 ≤ κ i e ∧ κ i e ≤ 1) :
    ∃ (label : β → ι) (w : β → ℝ),
      (∀ e ∈ F,e ∈ T (label e)) ∧
      (∀ e ∈ F,∀ i,e ∈ T i ↔ label e = i) ∧
      (∀ e,e ∉ F → w e = 0) ∧
      (∀ i,∀ e ∈ F,e ∈ T i → w e = κ i e) ∧
      (∀ e,0 ≤ w e ∧ w e ≤ 1) := by
  classical
  let label : β → ι := fun e => if he : e ∈ F then Classical.choose (hlabels e he) else Classical.choice inferInstance
  have hl (e : β) (he : e ∈ F) : e ∈ T (label e) := by
    simpa only [label,dite_eq_left he] using (Classical.choose_spec (hlabels e he)).1
  have hli (e : β) (he : e ∈ F) (i : ι) : e ∈ T i ↔ label e = i := by
    constructor
    · intro hi
      exact (hlabels e he).unique (hl e he) hi
    · intro hi
      exact hi ▸ hl e he
  let w := fun e => if e ∈ F then κ (label e) e else 0
  refine ⟨label,w,hl,hli,?_,?_,?_⟩
  · intro e he
    simp only [w,ite_eq_right he]
  · intro i e he hi
    simp only [w,ite_eq_left he,(hli e he i).mp hi]
  · intro e
    by_cases he : e ∈ F
    · simpa only [w,ite_eq_left he] using hκ (label e) e he (hl e he)
    · simp only [w,ite_eq_right he,le_refl,zero_le_one,and_self]

/-- The SAME original labelled incidence mean expressed using the one
global edge weight equals its per-cut formula. Incidence itself derives
original-edge membership; no extra T_i-subset-F premise is needed. -/
theorem graph_original_selected_weight_label_mean
    {α β ι : Type*} (G : Graph α β) [G.Finite]
    (F : Finset β) (T : ι → Finset β) (hEF : E(G) = (F : Set β))
    (label : β → ι) (w : β → ℝ) (κ : ι → β → ℝ)
    (hlabel : ∀ e ∈ F,∀ i,e ∈ T i ↔ label e = i)
    (hw : ∀ i,∀ e ∈ F,e ∈ T i → w e = κ i e) (x : α) (i : ι) :
    (∑ e ∈ G.edgeFinset.filter (fun e => G.Inc e x ∧ label e = i),w e) =
      ∑ e ∈ (T i).filter (fun e => G.Inc e x),κ i e := by
  classical
  have hmem (e : β) : e ∈ E(G) ↔ e ∈ F := by rw [hEF];rfl
  have hfilter : G.edgeFinset.filter (fun e => G.Inc e x ∧ label e = i) =
      (T i).filter (fun e => G.Inc e x) := by
    ext e
    simp only [Finset.mem_filter,Graph.mem_edgeFinset]
    constructor
    · rintro ⟨he,hinc,hi⟩
      exact ⟨(hlabel e ((hmem e).mp he) i).mpr hi,hinc⟩
    · rintro ⟨hi,hinc⟩
      exact ⟨hinc.edge_mem,hinc,(hlabel e ((hmem e).mp hinc.edge_mem) i).mp hi⟩
  rw [hfilter]
  apply Finset.sum_congr rfl
  intro e he
  have h := Finset.mem_filter.mp he
  exact hw i e ((hmem e).mp h.2.edge_mem) h.1
end MCWDClassification
