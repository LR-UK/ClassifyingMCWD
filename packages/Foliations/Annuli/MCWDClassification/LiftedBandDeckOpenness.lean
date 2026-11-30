module
public import MCWDClassification.TranslationRectangleReduction
public import MCWDClassification.LiftedBandCoordinateInjectivity

@[expose] public section
open Set Function
namespace MCWDClassification

/-- An open rectangular seed wider than one deck shift generates its
whole lifted-leaf union by integer deck translates. Consequently the
union is open. Coordinate injectivity identifies the reduced point with
the correct deck translate; no strip homeomorphism is assumed. -/
theorem level_saturation_eq_open_deck_union
    {X : Type*} [TopologicalSpace X]
    (q : X → ℂ) (V : Set X) (hV : IsOpen V)
    (e : ℤ → X ≃ₜ X) (t : ℝ) (ht : t ≠ 0)
    (hshift : ∀ n x, q (e n x) = q x + ((n : ℝ) * t : ℝ))
    (hreturn : ∀ n a, a ∈ V → e n a ∈ levelComponent (fun x => (q x).im) a)
    (hi : InjOn q (⋃ a ∈ V, levelComponent (fun x => (q x).im) a))
    (a b l r : ℝ) (hw : |t| < b - a)
    (himage : q '' V = {z : ℂ | a < z.re ∧ z.re < b ∧ l < z.im ∧ z.im < r}) :
    (⋃ x ∈ V, levelComponent (fun y => (q y).im) x) = (⋃ n, e n '' V) ∧
    IsOpen (⋃ x ∈ V, levelComponent (fun y => (q y).im) x) := by
  have heq : (⋃ x ∈ V, levelComponent (fun y => (q y).im) x) = (⋃ n, e n '' V) := by
    apply Subset.antisymm
    · intro x hx
      obtain ⟨z, hz, hxz⟩ := mem_iUnion₂.mp hx
      have hzi := himage.subset (mem_image_of_mem q hz)
      have hxim : (q x).im = (q z).im := levelComponent_subset (fun y => (q y).im) z hxz
      obtain ⟨n, hna, hnb⟩ := exists_int_shift_mem_open_interval (q x).re a b t ht hw
      let w : ℂ := q x - ((n : ℝ) * t : ℝ)
      have hwrect : w ∈ {z : ℂ | a < z.re ∧ z.re < b ∧ l < z.im ∧ z.im < r} := by
        dsimp [w]
        simp only [sub_zero]
        exact ⟨hna, hnb, hxim ▸ hzi.2.2⟩
      obtain ⟨y, hy, hqy⟩ := himage.superset hwrect
      have hey : e n y ∈ ⋃ z ∈ V, levelComponent (fun x => (q x).im) z :=
        mem_iUnion₂.mpr ⟨y, hy, hreturn n y hy⟩
      have hqx : q (e n y) = q x := by
        rw [hshift, hqy]
        exact sub_add_cancel _ _
      have he : e n y = x := hi hey (mem_iUnion₂.mpr ⟨z, hz, hxz⟩) hqx
      exact mem_iUnion.mpr ⟨n, y, hy, he⟩
    · intro x hx
      obtain ⟨n, y, hy, rfl⟩ := mem_iUnion.mp hx
      exact mem_iUnion₂.mpr ⟨y, hy, hreturn n y hy⟩
  refine ⟨heq, ?_⟩
  rw [heq]
  exact isOpen_iUnion (fun n => (e n).isOpenMap V hV)

end MCWDClassification
