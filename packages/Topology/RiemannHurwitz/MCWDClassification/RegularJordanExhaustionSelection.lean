module
public import MCWDClassification.CompactConnectedPlaneSeeds

@[expose] public section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set
namespace MCWDClassification

/-- Choose nested regular Jordan neighbourhoods containing prescribed
compact sets. The preceding closure is included at every next stage;
boundary avoidance and outside-domain witnesses are retained throughout. -/
theorem exists_regular_jordan_sequence_containing_compacts
    {G N : Set ℂ} (hG : IsOpen G) (hGc : IsConnected G) (hN : N.Countable)
    (K : ℕ → Set ℂ) (hKk : ∀ n, IsCompact (K n)) (hKG : ∀ n, K n ⊆ G) :
    ∃ Ω : ℕ → Set ℂ, ∃ b : ℕ → Finset (Set ℂ), Monotone Ω ∧
      (∀ n, IsOpen (Ω n) ∧ IsConnected (Ω n) ∧ IsCompact (closure (Ω n)) ∧
        closure (Ω n) ⊆ G ∧ K n ⊆ Ω n ∧
        (∀ C ∈ b n, TauCeti.IsJordanCurve C) ∧
        (∀ C ∈ b n, ∀ D ∈ b n, C ≠ D → Disjoint C D) ∧
        frontier (Ω n) = ⋃ C ∈ b n, C ∧ Disjoint (frontier (Ω n)) N ∧
        (∀ x ∈ sphereComplement (Ω n), ∃ y ∈ sphereComplement G,
          y ∈ connectedComponentIn (sphereComplement (Ω n)) x)) ∧
      ∀ n, closure (Ω n) ⊆ Ω (n + 1) := by
  classical
  let P (q : Set ℂ × Finset (Set ℂ)) : Prop :=
    IsOpen q.1 ∧ IsConnected q.1 ∧ IsCompact (closure q.1) ∧ closure q.1 ⊆ G ∧
      (∀ C ∈ q.2, TauCeti.IsJordanCurve C) ∧
      (∀ C ∈ q.2, ∀ D ∈ q.2, C ≠ D → Disjoint C D) ∧
      frontier q.1 = ⋃ C ∈ q.2, C ∧ Disjoint (frontier q.1) N ∧
      (∀ x ∈ sphereComplement q.1, ∃ y ∈ sphereComplement G,
        y ∈ connectedComponentIn (sphereComplement q.1) x)
  have hex (A : Set ℂ) (hAk : IsCompact A) (hAG : A ⊆ G) :
      ∃ q : Set ℂ × Finset (Set ℂ), P q ∧ A ⊆ q.1 := by
    obtain ⟨U, s, hUo, hUc, hUk, hAU, hUG, hJs, hds, hFs, havoid, hreg⟩ :=
      exists_regular_jordan_neighbourhood_of_compact hAk hG hGc hAG hN
    exact ⟨(U, s), ⟨hUo, hUc, hUk, hUG, hJs, hds, hFs, havoid, hreg⟩, hAU⟩
  choose F hFP hAF using hex
  let State := {q : Set ℂ × Finset (Set ℂ) // P q}
  let step (A : Set ℂ) (hAk : IsCompact A) (hAG : A ⊆ G) : State :=
    ⟨F A hAk hAG, hFP A hAk hAG⟩
  have hstep (A : Set ℂ) (hAk : IsCompact A) (hAG : A ⊆ G) :
      A ⊆ (step A hAk hAG).val.1 := hAF A hAk hAG
  let next (n : ℕ) (q : State) : State := step (closure q.val.1 ∪ K (n + 1))
    (q.property.2.2.1.union (hKk (n + 1)))
    (union_subset q.property.2.2.2.1 (hKG (n + 1)))
  let seq : ℕ → State := Nat.rec (step (K 0) (hKk 0) (hKG 0)) next
  let Ω (n : ℕ) := (seq n).val.1
  let b (n : ℕ) := (seq n).val.2
  have hQ (n : ℕ) : P ((seq n).val) := (seq n).property
  have hnest (n : ℕ) : closure (Ω n) ⊆ Ω (n + 1) := by
    change closure (seq n).val.1 ⊆ (next n (seq n)).val.1
    exact subset_union_left.trans (hstep _ _ _)
  have hcontains (n : ℕ) : K n ⊆ Ω n := by
    cases n with
    | zero => exact hstep _ _ _
    | succ n =>
      change K (n + 1) ⊆ (next n (seq n)).val.1
      exact subset_union_right.trans (hstep _ _ _)
  refine ⟨Ω, b, monotone_nat_of_le_succ (fun n => subset_closure.trans (hnest n)), ?_, hnest⟩
  intro n
  obtain ⟨hOo, hOc, hOk, hOG, hJ, hd, hF, havoid, hreg⟩ := hQ n
  exact ⟨hOo, hOc, hOk, hOG, hcontains n, hJ, hd, hF, havoid, hreg⟩

end MCWDClassification
