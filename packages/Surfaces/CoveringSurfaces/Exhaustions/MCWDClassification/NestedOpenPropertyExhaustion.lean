module
public import MCWDClassification.RegularJordanExhaustion
@[expose] public section
noncomputable section
open Set
namespace MCWDClassification
/-- Choose a genuinely nested, compact-cofinal open exhaustion while
retaining any property supplied by a compact-neighbourhood construction.
The property witnesses are chosen ONCE per target stage; no source-radius
sequence enters this selection. -/
theorem exists_nested_open_exhaustion_with_property
    {G : Set ℂ} (hG : IsOpen G) (P : Set ℂ → Prop)
    (hex : ∀ K : Set ℂ,IsCompact K → K ⊆ G →
      ∃ Ω : Set ℂ,IsOpen Ω ∧ IsConnected Ω ∧ IsCompact (closure Ω) ∧
        closure Ω ⊆ G ∧ K ⊆ Ω ∧ P Ω)
    (B : ℕ → Set ℂ) (hBk : ∀ k,IsCompact (B k)) (hBG : ∀ k,B k ⊆ G) :
    ∃ Ω : ℕ → Set ℂ,Monotone Ω ∧ (⋃ k,Ω k) = G ∧
      (∀ k,IsOpen (Ω k) ∧ IsConnected (Ω k) ∧ IsCompact (closure (Ω k)) ∧
        closure (Ω k) ⊆ G ∧ B k ⊆ Ω k ∧ P (Ω k)) ∧
      (∀ k,closure (Ω k) ⊆ Ω (k+1)) ∧
      ∀ K : Set ℂ,IsCompact K → K ⊆ G → ∃ k,K ⊆ Ω k := by
  classical
  obtain ⟨K,hK,hunion⟩ := exists_compact_plane_covering hG
  let Q (Ω : Set ℂ) : Prop := IsOpen Ω ∧ IsConnected Ω ∧
    IsCompact (closure Ω) ∧ closure Ω ⊆ G ∧ P Ω
  have hselect (A : Set ℂ) (hA : IsCompact A) (hAG : A ⊆ G) :
      ∃ Ω : Set ℂ,Q Ω ∧ A ⊆ Ω := by
    obtain ⟨Ω,ho,hc,hk,hcl,hAΩ,hP⟩ := hex A hA hAG
    exact ⟨Ω,⟨ho,hc,hk,hcl,hP⟩,hAΩ⟩
  choose F hF hAF using hselect
  let State := {Ω : Set ℂ // Q Ω}
  let step (A : Set ℂ) (hA : IsCompact A) (hAG : A ⊆ G) : State :=
    ⟨F A hA hAG,hF A hA hAG⟩
  have hstep (A : Set ℂ) (hA : IsCompact A) (hAG : A ⊆ G) :
      A ⊆ (step A hA hAG).val := hAF A hA hAG
  let next (k : ℕ) (q : State) : State :=
    step (closure q.val ∪ (K (k+1) ∪ B (k+1)))
      (q.property.2.2.1.union ((hK (k+1)).1.union (hBk (k+1))))
      (union_subset q.property.2.2.2.1 (union_subset (hK (k+1)).2 (hBG (k+1))))
  let seq : ℕ → State := Nat.rec
    (step (K 0 ∪ B 0) ((hK 0).1.union (hBk 0)) (union_subset (hK 0).2 (hBG 0))) next
  let Ω := fun k => (seq k).val
  have hdata (k : ℕ) : Q (Ω k) := (seq k).property
  have hnest (k : ℕ) : closure (Ω k) ⊆ Ω (k+1) := by
    change closure (seq k).val ⊆ (next k (seq k)).val
    exact subset_union_left.trans (hstep _ _ _)
  have hcontains (k : ℕ) : K k ∪ B k ⊆ Ω k := by
    cases k with
    | zero => exact hstep _ _ _
    | succ k =>
      change K (k+1) ∪ B (k+1) ⊆ (next k (seq k)).val
      exact subset_union_right.trans (hstep _ _ _)
  have hm : Monotone Ω := monotone_nat_of_le_succ (fun k => subset_closure.trans (hnest k))
  have hΩunion : (⋃ k,Ω k) = G := by
    apply Subset.antisymm
    · exact iUnion_subset (fun k => subset_closure.trans (hdata k).2.2.2.1)
    · intro w hw
      obtain ⟨k,hk⟩ := mem_iUnion.mp (hunion.symm ▸ hw)
      exact mem_iUnion.mpr ⟨k,hcontains k (Or.inl hk)⟩
  refine ⟨Ω,hm,hΩunion,?_,hnest,?_⟩
  · intro k
    obtain ⟨ho,hc,hcl,hG,hP⟩ := hdata k
    exact ⟨ho,hc,hcl,hG,subset_union_right.trans (hcontains k),hP⟩
  · intro L hL hLG
    exact hL.elim_directed_cover Ω (fun k => (hdata k).1)
      (hLG.trans hΩunion.symm.subset) hm.directed_le
end MCWDClassification
