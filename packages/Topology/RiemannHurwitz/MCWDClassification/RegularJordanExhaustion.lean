module
public import MCWDClassification.RegularJordanExhaustionSelection
public import Mathlib.Topology.Compactness.SigmaCompact

@[expose] public section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set
namespace MCWDClassification

/-- The existing compact covering of an open subtype, expressed as actual
compact subsets of the complex plane. -/
theorem exists_compact_plane_covering {G : Set ℂ} (hG : IsOpen G) :
    ∃ K : ℕ → Set ℂ, (∀ n, IsCompact (K n) ∧ K n ⊆ G) ∧ (⋃ n, K n) = G := by
  let : LocallyCompactSpace G := hG.locallyCompactSpace
  let K (n : ℕ) := (Subtype.val : G → ℂ) '' compactCovering G n
  refine ⟨K, fun n => ⟨(isCompact_compactCovering G n).image continuous_subtype_val,
    fun x hx => by obtain ⟨y, _, rfl⟩ := hx; exact y.property⟩, ?_⟩
  apply Subset.antisymm
  · intro x hx
    obtain ⟨n, y, _, rfl⟩ := mem_iUnion.mp hx
    exact y.property
  · intro x hx
    obtain ⟨n, hn⟩ := exists_mem_compactCovering (⟨x, hx⟩ : G)
    exact mem_iUnion.mpr ⟨n, ⟨x, hx⟩, hn, rfl⟩

/-- An actual regular Jordan exhaustion of a connected open plane domain,
with countable boundary avoidance, and containing any prescribed sequence
of compact sets. The exhaustion and compact cofinality are conclusions. -/
theorem exists_regular_jordan_exhaustion_containing_compacts
    {G N : Set ℂ} (hG : IsOpen G) (hGc : IsConnected G) (hN : N.Countable)
    (B : ℕ → Set ℂ) (hBk : ∀ n, IsCompact (B n)) (hBG : ∀ n, B n ⊆ G) :
    ∃ Ω : ℕ → Set ℂ, ∃ b : ℕ → Finset (Set ℂ), Monotone Ω ∧ (⋃ n, Ω n) = G ∧
      (∀ n, IsOpen (Ω n) ∧ IsConnected (Ω n) ∧ IsCompact (closure (Ω n)) ∧
        closure (Ω n) ⊆ G ∧ B n ⊆ Ω n ∧
        (∀ C ∈ b n, TauCeti.IsJordanCurve C) ∧
        (∀ C ∈ b n, ∀ D ∈ b n, C ≠ D → Disjoint C D) ∧
        frontier (Ω n) = ⋃ C ∈ b n, C ∧ Disjoint (frontier (Ω n)) N ∧
        (∀ x ∈ sphereComplement (Ω n), ∃ y ∈ sphereComplement G,
          y ∈ connectedComponentIn (sphereComplement (Ω n)) x)) ∧
      (∀ n, closure (Ω n) ⊆ Ω (n + 1)) ∧
      ∀ Q : Set ℂ, IsCompact Q → Q ⊆ G → ∃ n, Q ⊆ Ω n := by
  obtain ⟨K, hK, hKG⟩ := exists_compact_plane_covering hG
  obtain ⟨Ω, b, hmono, hdata, hnest⟩ := exists_regular_jordan_sequence_containing_compacts
    hG hGc hN (fun n => K n ∪ B n)
    (fun n => (hK n).1.union (hBk n))
    (fun n => union_subset (hK n).2 (hBG n))
  have hunion : (⋃ n, Ω n) = G := by
    apply Subset.antisymm
    · intro x hx
      obtain ⟨n, hn⟩ := mem_iUnion.mp hx
      exact (hdata n).2.2.2.1 (subset_closure hn)
    · intro x hx
      obtain ⟨n, hn⟩ := mem_iUnion.mp (hKG.symm ▸ hx)
      exact mem_iUnion.mpr ⟨n, (hdata n).2.2.2.2.1 (Or.inl hn)⟩
  refine ⟨Ω, b, hmono, hunion, ?_, hnest, ?_⟩
  · intro n
    obtain ⟨hOo, hOc, hOk, hOG, hKO, hJ, hd, hF, havoid, hreg⟩ := hdata n
    exact ⟨hOo, hOc, hOk, hOG, subset_union_right.trans hKO, hJ, hd, hF, havoid, hreg⟩
  · intro Q hQ hQG
    exact hQ.elim_directed_cover Ω (fun n => (hdata n).1)
      (hQG.trans hunion.symm.subset) hmono.directed_le

end MCWDClassification
