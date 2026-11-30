module
public import Mathlib.Data.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
@[expose] public section
noncomputable section
open Set
namespace MCWDClassification

/-- Finitely many genuine compact trims have ONE wider compact trim of
the same original interval. A midpoint baseline handles the empty family. -/
theorem finite_trim_family_common_enclosure
    {κ : Type*} (K : Finset κ) {a b : ℝ} (hab : a < b)
    (u v : κ → ℝ) (htrim : ∀ k ∈ K,a < u k ∧ u k ≤ v k ∧ v k < b) :
    ∃ U V : ℝ,a < U ∧ U ≤ V ∧ V < b ∧ ∀ k ∈ K,U ≤ u k ∧ v k ≤ V := by
  classical
  induction K using Finset.induction_on with
  | empty =>
      refine ⟨(a+b)/2,(a+b)/2,?_,le_rfl,?_,?_⟩
      · linarith
      · linarith
      · simp
  | @insert k K hk ih =>
      have ht := htrim k (Finset.mem_insert_self _ _)
      obtain ⟨U,V,ha,hUV,hb,hall⟩ := ih (fun j hj => htrim j (Finset.mem_insert_of_mem hj))
      refine ⟨min U (u k),max V (v k),lt_min ha ht.1,
        (min_le_left _ _).trans (hUV.trans (le_max_left _ _)),max_lt hb ht.2.2,?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact ⟨min_le_right _ _,le_max_right _ _⟩
      · exact ⟨(min_le_left _ _).trans (hall j hj).1,(hall j hj).2.trans (le_max_left _ _)⟩
end MCWDClassification
