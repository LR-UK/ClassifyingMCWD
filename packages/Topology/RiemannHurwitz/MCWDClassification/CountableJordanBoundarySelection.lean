module
public import MCWDClassification.CountableBoundaryTranslations
public import MCWDClassification.JordanSeparationBridge

@[expose] public section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function
namespace MCWDClassification

/-- Countable boundary avoidance preserves a genuine finite disjoint
Jordan frontier, connectedness, compact seed and relatively
compact containment. The initial neighbourhood is explicit input; this
lemma does not assume its boundary already avoids the countable set. -/
theorem exists_jordan_neighbourhood_avoiding_countable_of_neighbourhood
    {K U G N : Set ℂ} (hK : IsCompact K) (hU : IsOpen U)
    (hUc : IsConnected U) (hUK : IsCompact (closure U)) (hKU : K ⊆ U)
    (hG : IsOpen G) (hUG : closure U ⊆ G) (hN : N.Countable)
    (s : Finset (Set ℂ)) (hJ : ∀ C ∈ s, TauCeti.IsJordanCurve C)
    (hdis : ∀ C ∈ s, ∀ D ∈ s, C ≠ D → Disjoint C D)
    (hfront : frontier U = ⋃ C ∈ s, C) :
    ∃ V : Set ℂ, ∃ t : Finset (Set ℂ), IsOpen V ∧ IsConnected V ∧
      IsCompact (closure V) ∧ K ⊆ V ∧ closure V ⊆ G ∧
      (∀ C ∈ t, TauCeti.IsJordanCurve C) ∧
      (∀ C ∈ t, ∀ D ∈ t, C ≠ D → Disjoint C D) ∧
      frontier V = ⋃ C ∈ t, C ∧ Disjoint (frontier V) N := by
  classical
  obtain ⟨a, _, hseed, hcont, havoid⟩ :=
    exists_small_translation_preserving_compact_seed_and_containment
      hK hU hKU hUK hG hUG hN (by norm_num : (0 : ℝ) < 1)
  let e : ℂ ≃ₜ ℂ := Homeomorph.addRight a
  let V := e '' U
  let t := s.image (fun C => e '' C)
  have hJt : ∀ C ∈ t, TauCeti.IsJordanCurve C := by
    intro C hCt
    obtain ⟨D, hDs, rfl⟩ := Finset.mem_image.mp hCt
    exact (hJ D hDs).image_homeomorph e
  have hdt : ∀ C ∈ t, ∀ D ∈ t, C ≠ D → Disjoint C D := by
    intro C hCt D hDt hne
    obtain ⟨A, hAs, rfl⟩ := Finset.mem_image.mp hCt
    obtain ⟨B, hBs, rfl⟩ := Finset.mem_image.mp hDt
    apply disjoint_left.mpr
    rintro z ⟨x, hx, rfl⟩ ⟨y, hy, hyx⟩
    have hxy : y = x := e.injective hyx
    subst y
    exact disjoint_left.mp
      (hdis A hAs B hBs (fun heq => hne (congrArg (fun C => e '' C) heq))) hx hy
  have hFt : frontier V = ⋃ C ∈ t, C := by
    change frontier (e '' U) = _
    rw [← e.image_frontier, hfront]
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨C, hCs, hxC⟩ := mem_iUnion₂.mp hx
      exact mem_iUnion₂.mpr ⟨e '' C, Finset.mem_image.mpr ⟨C, hCs, rfl⟩,
        mem_image_of_mem e hxC⟩
    · intro hz
      obtain ⟨C, hCt, hzC⟩ := mem_iUnion₂.mp hz
      obtain ⟨D, hDs, rfl⟩ := Finset.mem_image.mp hCt
      obtain ⟨x, hx, rfl⟩ := hzC
      exact mem_image_of_mem e (mem_iUnion₂.mpr ⟨D, hDs, hx⟩)
  refine ⟨V, t, e.isOpenMap U hU, hUc.image e e.continuous.continuousOn, ?_,
    hseed, hcont, hJt, hdt, hFt, havoid⟩
  change IsCompact (closure (e '' U))
  rw [← e.image_closure]
  exact hUK.image e.continuous

end MCWDClassification
