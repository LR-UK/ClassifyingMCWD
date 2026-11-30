module
public import MCWDClassification.FiniteRealConsecutiveGaps

@[expose] public section
open Set Function
noncomputable section
namespace MCWDClassification

/-- Splitting at ALL points of a finite parameter cut set constructs a
finite consecutive-interval family. Its closed intervals cover exactly
[0,1], while its disjoint open intervals cover precisely the nonvertices. -/
theorem exists_finite_unit_interval_subdivision_at_cuts
    (T : Finset ℝ) (h0 : 0 ∈ T) (h1 : 1 ∈ T) (hT : (T : Set ℝ) ⊆ Icc 0 1) :
    ∃ E : Finset (ℝ × ℝ),
      (∀ q, q ∈ E ↔ q.1 ∈ T ∧ q.2 ∈ T ∧ q.1 < q.2 ∧
        ∀ c ∈ T, ¬ (q.1 < c ∧ c < q.2)) ∧
      (⋃ q ∈ E, Icc q.1 q.2) = Icc 0 1 ∧
      (⋃ q ∈ E, Ioo q.1 q.2) = Icc 0 1 \ (T : Set ℝ) ∧
      ∀ q ∈ E, ∀ p ∈ E, q ≠ p → Disjoint (Ioo q.1 q.2) (Ioo p.1 p.2) := by
  classical
  let E := (T.product T).filter (fun q => q.1 < q.2 ∧ ∀ c ∈ T, ¬ (q.1 < c ∧ c < q.2))
  have hmem (q : ℝ × ℝ) : q ∈ E ↔ q.1 ∈ T ∧ q.2 ∈ T ∧ q.1 < q.2 ∧
      ∀ c ∈ T, ¬ (q.1 < c ∧ c < q.2) := by
    rcases q with ⟨a,b⟩
    simp only [E,Finset.mem_filter,Finset.product_eq_sprod,Finset.mem_product,and_assoc]
  have hclosed : (⋃ q ∈ E, Icc q.1 q.2) = Icc 0 1 := by
    ext t
    constructor
    · intro ht
      obtain ⟨q,hq,htq⟩ := mem_iUnion₂.mp ht
      exact ⟨(hT (hmem q |>.mp hq).1).1.trans htq.1,
        htq.2.trans (hT (hmem q |>.mp hq).2.1).2⟩
    · intro ht
      obtain ⟨a,ha,b,hb,hab,hat,htb,hgap⟩ := exists_consecutive_finite_real_gap_covering T h0 h1 t ht
      exact mem_iUnion₂.mpr ⟨(a,b),(hmem (a,b)).mpr ⟨ha,hb,hab,hgap⟩,hat,htb⟩
  refine ⟨E,hmem,hclosed,?_,?_⟩
  · ext t
    constructor
    · intro ht
      obtain ⟨q,hq,htq⟩ := mem_iUnion₂.mp ht
      have hh := (hmem q).mp hq
      refine ⟨?_,fun htT => hh.2.2.2 t htT htq⟩
      exact ⟨(hT hh.1).1.trans htq.1.le,htq.2.le.trans (hT hh.2.1).2⟩
    · rintro ⟨ht,htT⟩
      have htc : t ∈ ⋃ q ∈ E, Icc q.1 q.2 := hclosed.symm ▸ ht
      obtain ⟨q,hq,htq⟩ := mem_iUnion₂.mp htc
      have hh := (hmem q).mp hq
      refine mem_iUnion₂.mpr ⟨q,hq,?_,?_⟩
      · exact lt_of_le_of_ne htq.1 (fun heq => htT (heq ▸ hh.1))
      · exact lt_of_le_of_ne htq.2 (fun heq => htT (heq.symm ▸ hh.2.1))
  · intro q hq p hp hqp
    have hq' := (hmem q).mp hq
    have hp' := (hmem p).mp hp
    exact consecutive_finite_real_gaps_disjoint T q.1 q.2 p.1 p.2
      hq'.1 hq'.2.1 hp'.1 hp'.2.1 hq'.2.2.2 hp'.2.2.2 hqp
end MCWDClassification
