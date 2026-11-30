module
public import MCWDClassification.JordanFrontierHomeomorph

@[expose] public section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function
namespace MCWDClassification

/-- Retain any translation-invariant property of the actual boundary
curves while performing the existing countable-avoidance translation.
The finite curves remain the translated original curves. -/
theorem exists_jordan_neighbourhood_avoiding_countable_preserving_boundary
    (P : Set ℂ → Prop)
    (hPtrans : ∀ C : Set ℂ, P C → ∀ a : ℂ, P ((Homeomorph.addRight a) '' C))
    {K U G N : Set ℂ} (hK : IsCompact K) (hU : IsOpen U)
    (hUc : IsConnected U) (hUK : IsCompact (closure U)) (hKU : K ⊆ U)
    (hG : IsOpen G) (hUG : closure U ⊆ G) (hN : N.Countable)
    (s : Finset (Set ℂ)) (hJ : ∀ C ∈ s, TauCeti.IsJordanCurve C)
    (hdis : ∀ C ∈ s, ∀ D ∈ s, C ≠ D → Disjoint C D)
    (hfront : frontier U = ⋃ C ∈ s, C) (hP : ∀ C ∈ s, P C) :
    ∃ V : Set ℂ, ∃ t : Finset (Set ℂ), IsOpen V ∧ IsConnected V ∧
      IsCompact (closure V) ∧ K ⊆ V ∧ closure V ⊆ G ∧
      (∀ C ∈ t, TauCeti.IsJordanCurve C) ∧
      (∀ C ∈ t, ∀ D ∈ t, C ≠ D → Disjoint C D) ∧
      frontier V = ⋃ C ∈ t, C ∧ Disjoint (frontier V) N ∧
      (∀ C ∈ t, P C) := by
  classical
  obtain ⟨a, _, hseed, hcont, havoid⟩ :=
    exists_small_translation_preserving_compact_seed_and_containment
      hK hU hKU hUK hG hUG hN (by norm_num : (0 : ℝ) < 1)
  let e : ℂ ≃ₜ ℂ := Homeomorph.addRight a
  obtain ⟨t, ht, hJt, hdt, hFt⟩ :=
    exists_finite_jordan_frontier_homeomorph e U s hJ hdis hfront
  have hPt : ∀ C ∈ t, P C := by
    intro C hCt
    rw [ht] at hCt
    obtain ⟨D, hDs, rfl⟩ := Finset.mem_image.mp hCt
    exact hPtrans D (hP D hDs) a
  refine ⟨e '' U, t, e.isOpenMap U hU, hUc.image e e.continuous.continuousOn,
    ?_, hseed, hcont, hJt, hdt, hFt, havoid, hPt⟩
  rw [← e.image_closure]
  exact hUK.image e.continuous

end MCWDClassification
