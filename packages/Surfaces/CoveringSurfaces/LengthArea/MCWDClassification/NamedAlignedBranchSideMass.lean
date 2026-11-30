module
public import MCWDClassification.MappedBoundaryTwoSectorAlignment
public import MCWDClassification.AhlforsLayerSideIncidence
@[expose] public section
noncomputable section
open Set Function
open scoped BigOperators ENNReal
namespace MCWDClassification

/-- The two named Boolean branch classes partition the ACTUAL finite index
type; branches occupying opposite sides are not collapsed. -/
theorem named_bool_branch_cards_add {β : Type*} [Fintype β] (σ : β → Bool) :
    (Finset.univ.filter (fun i => σ i = true)).card +
      (Finset.univ.filter (fun i => σ i = false)).card = Fintype.card β := by
  classical
  have heq : Finset.univ.filter (fun i => σ i = false) =
      Finset.univ.filter (fun i => ¬ σ i = true) := by
    ext i
    cases hs : σ i <;> simp [hs]
  rw [heq]
  simpa using (Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun i => σ i = true))

section
attribute [local instance] Classical.propDecidable

/-- The already-proved named branch formula and derived geometric alignment
give constant FULL counts in both genuine sectors and on the edge itself. -/
theorem full_counts_on_aligned_two_sectors {X β : Type*} [TopologicalSpace X] [Fintype β]
    {S : Set X} {p : X} (P : TwoSidedCurvePlaque S p) (σ : β → Bool)
    (v : X → ℕ∞) (base : ℕ∞) (g : β → X → Prop)
    (hfull : ∀ x ∈ P.neighborhood,v x = base + ∑ i : β,if g i x then 1 else 0)
    (halign : ∀ i,∀ x ∈ P.neighborhood,g i x ↔ if σ i then x ∈ P.lower else x ∈ P.upper) :
    (∀ x ∈ P.lower,v x = base + ((Finset.univ.filter (fun i => σ i = true)).card : ℕ∞)) ∧
      (∀ x ∈ P.upper,v x = base + ((Finset.univ.filter (fun i => σ i = false)).card : ℕ∞)) ∧
      ∀ x ∈ S ∩ P.neighborhood,v x = base := by
  classical
  have hL : P.lower ⊆ P.neighborhood := by
    intro x hx
    have hh : x ∈ P.lower ∪ P.upper := Or.inl hx
    rw [P.union_eq] at hh
    exact hh.1
  have hR : P.upper ⊆ P.neighborhood := by
    intro x hx
    have hh : x ∈ P.lower ∪ P.upper := Or.inr hx
    rw [P.union_eq] at hh
    exact hh.1
  have hcount (x : X) (hx : x ∈ P.neighborhood) (hpred : β → Prop)
      [DecidablePred hpred] (heq : ∀ i,g i x ↔ hpred i) :
      v x = base + ((Finset.univ.filter hpred).card : ℕ∞) := by
    rw [hfull x hx]
    congr 1
    calc
      (∑ i : β,if g i x then (1 : ℕ∞) else 0) =
          ∑ i : β,if hpred i then (1 : ℕ∞) else 0 := Finset.sum_congr rfl (fun i _ => by by_cases h : hpred i <;> simp [heq i,h])
      _ = _ := Finset.sum_boole hpred Finset.univ
  refine ⟨?_,?_,?_⟩
  · intro x hx
    have hn : x ∉ P.upper := fun hh => Set.disjoint_left.mp P.disjoint hx hh
    apply hcount x (hL hx) (fun i => σ i = true)
    intro i
    have hi := halign i x (hL hx)
    cases hs : σ i <;> simpa [hs,hx,hn] using hi
  · intro x hx
    have hn : x ∉ P.lower := fun hh => Set.disjoint_left.mp P.disjoint hh hx
    apply hcount x (hR hx) (fun i => σ i = false)
    intro i
    have hi := halign i x (hR hx)
    cases hs : σ i <;> simpa [hs,hx,hn] using hi
  · intro x hx
    have hn : x ∉ P.lower ∧ x ∉ P.upper := by
      constructor
      · intro hl
        have hh : x ∈ P.lower ∪ P.upper := Or.inl hl
        rw [P.union_eq] at hh
        exact hh.2 hx.1
      · intro hr
        have hh : x ∈ P.lower ∪ P.upper := Or.inr hr
        rw [P.union_eq] at hh
        exact hh.2 hx.1
    rw [hfull x hx.2]
    have heq : ∀ i,¬ g i x := by
      intro i
      have hi := halign i x hx.2
      cases hs : σ i <;> simpa [hs,hn.1,hn.2] using not_congr hi
    simp [heq]

end

/-- Instantiate the checked canonical side-mass arithmetic with actual
named branch counts. All finite bounds are supplied BEFORE any toNat use;
arbitrary ENNReal weights, including infinity, remain valid. -/
theorem canonical_two_side_mass_of_named_branches {β : Type*} [Fintype β]
    (σ : β → Bool) (base left right : ℕ∞) (N : ℕ)
    (hb : base ≤ (N : ℕ∞)) (hl : left ≤ (N : ℕ∞)) (hr : right ≤ (N : ℕ∞))
    (hleft : left = base + ((Finset.univ.filter (fun i => σ i = true)).card : ℕ∞))
    (hright : right = base + ((Finset.univ.filter (fun i => σ i = false)).card : ℕ∞))
    (w : ℝ≥0∞) :
    (∑ j ∈ Finset.range N,
      ((if ¬ (j+1 : ℕ∞) ≤ base ∧ (j+1 : ℕ∞) ≤ left then w else 0) +
       (if ¬ (j+1 : ℕ∞) ≤ base ∧ (j+1 : ℕ∞) ≤ right then w else 0))) =
      (Fintype.card β : ℝ≥0∞) * w := by
  have hbl : base ≤ left := by rw [hleft]; exact le_add_of_nonneg_right bot_le
  have hbr : base ≤ right := by rw [hright]; exact le_add_of_nonneg_right bot_le
  have hh := bounded_canonical_two_side_mass base left right N hb hl hr hbl hbr w
  have hbfin : base ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top N) hb
  rw [hleft,hright,ENat.toNat_add hbfin (ENat.natCast_ne_top _),
    ENat.toNat_add hbfin (ENat.natCast_ne_top _),ENat.toNat_natCast,ENat.toNat_natCast,
    Nat.add_sub_cancel_left,Nat.add_sub_cancel_left,named_bool_branch_cards_add] at hh
  simpa only [hleft,hright] using hh
end MCWDClassification


