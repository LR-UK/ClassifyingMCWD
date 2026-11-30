module
public import MCWDClassification.NamedAlignedBranchSideMass
public import Mathlib.Data.Fintype.Prod
@[expose] public section
noncomputable section
open scoped BigOperators ENNReal
namespace MCWDClassification
/-- Sum literal edge-by-Bool occupied missing-bank charges over all
canonical levels. The two signs remain separate; each original named
branch contributes one full edge weight. The geometric application must
DERIVE the displayed membership implication from actual frontiers and
sheet counts; this lemma does not assert such a geometric conclusion. -/
theorem finite_named_signed_layer_budget
    {E : Type*} [Fintype E] (B : E → Type*) [∀ e,Fintype (B e)]
    (σ : ∀ e,B e → Bool) (base neg pos : E → ℕ∞)
    (N : ℕ) (hb : ∀ e,base e ≤ (N : ℕ∞))
    (hn : ∀ e,neg e ≤ (N : ℕ∞)) (hp : ∀ e,pos e ≤ (N : ℕ∞))
    (hneg : ∀ e,neg e = base e + ((Finset.univ.filter (fun b => σ e b = true)).card : ℕ∞))
    (hpos : ∀ e,pos e = base e + ((Finset.univ.filter (fun b => σ e b = false)).card : ℕ∞))
    (w : E → ℝ≥0∞) (selected : ℕ → Finset (E × Bool))
    (hselected : ∀ k ∈ Finset.range N,∀ z ∈ selected k,
      ¬ (k+1 : ℕ∞) ≤ base z.1 ∧ (k+1 : ℕ∞) ≤ if z.2 then pos z.1 else neg z.1) :
    (∑ k ∈ Finset.range N,∑ z ∈ selected k,w z.1) ≤
      ∑ e : E,(Fintype.card (B e) : ℝ≥0∞)*w e := by
  classical
  let charge := fun (k : ℕ) (z : E × Bool) =>
    if ¬ (k+1 : ℕ∞) ≤ base z.1 ∧ (k+1 : ℕ∞) ≤ if z.2 then pos z.1 else neg z.1
      then w z.1 else 0
  have hlevel (k : ℕ) (hk : k ∈ Finset.range N) :
      (∑ z ∈ selected k,w z.1) ≤ ∑ z : E × Bool,charge k z := by
    calc
      (∑ z ∈ selected k,w z.1) = ∑ z ∈ selected k,charge k z := by
        apply Finset.sum_congr rfl
        intro z hz
        exact (ite_eq_left (hselected k hk z hz)).symm
      _ ≤ ∑ z : E × Bool,charge k z :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => bot_le)
  calc
    (∑ k ∈ Finset.range N,∑ z ∈ selected k,w z.1) ≤
        ∑ k ∈ Finset.range N,∑ z : E × Bool,charge k z := Finset.sum_le_sum hlevel
    _ = ∑ e : E,(Fintype.card (B e) : ℝ≥0∞)*w e := by
      simp only [Fintype.sum_prod_type]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro e _
      have hh := canonical_two_side_mass_of_named_branches (σ e) (base e) (neg e) (pos e) N
        (hb e) (hn e) (hp e) (hneg e) (hpos e) (w e)
      simpa only [Fintype.sum_bool,charge,Bool.false_eq_true,ite_false,ite_true,add_comm] using hh
end MCWDClassification
