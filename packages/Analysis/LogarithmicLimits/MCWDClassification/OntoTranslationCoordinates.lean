module
public import MCWDClassification.DescendedHarmonicRange

@[expose] public section
open Set Function AreaDeficit.Surfaces
open scoped Manifold
noncomputable section
namespace MCWDClassification

/-- The analytic inverse in the conjugacy supplies surjectivity of the same
holomorphic coordinate used for descent and orbit identification. -/
theorem exists_onto_holomorphic_translation_coordinate (H : ClosedSubgroup DiscAut)
    (Ω : Set ℂ) (h : ConformallyConjugateToTranslations H Ω) :
    ∃ φ : C(unitDisc, ℂ), MDifferentiable 𝓘(ℂ) 𝓘(ℂ) φ ∧
      Injective φ ∧ range φ = Ω ∧
      (∀ γ : H, ∃ t : ℝ, ∀ x, φ (γ.val.val x) = φ x + (t : ℂ)) ∧
      (∀ t : ℝ, ∃ γ : H, ∀ x, φ (γ.val.val x) = φ x + (t : ℂ)) := by
  obtain ⟨φ, ψ, hφ, hψ, hmφ, hmψ, hl, hr, ht, hfull⟩ := h
  let c : C(unitDisc, ℂ) := ⟨fun z => φ z,
    hφ.continuousOn.comp_continuous continuous_subtype_val (fun z => z.property)⟩
  refine ⟨c, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    exact (hφ x x.property).differentiableAt.mdifferentiableAt.comp x
      (mdifferentiable_subtype_val unitDisc x)
  · intro a b hab
    apply Subtype.ext
    have he := congrArg ψ hab
    change ψ (φ a) = ψ (φ b) at he
    simpa only [hl a a.property, hl b b.property] using he
  · ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact hmφ x.property
    · intro hy
      exact ⟨⟨ψ y, hmψ hy⟩, hr y hy⟩
  · intro γ
    exact ht γ.val γ.property
  · intro t
    obtain ⟨γ, hγ, htγ⟩ := hfull t
    exact ⟨⟨γ, hγ⟩, htγ⟩

/-- One common positive scaling normalizes the union of all strip ranges.
This does not assert that any individual function has range (0,1). -/
theorem iUnion_range_div_height (X : ℕ → Type*) (u : ∀ n, X n → ℝ)
    (height : ℝ) (hh : 0 < height)
    (hu : (⋃ n, range (u n)) = Ioo 0 height) :
    (⋃ n, range (fun x => u n x / height)) = Ioo (0 : ℝ) 1 := by
  ext y
  constructor
  · intro hy
    obtain ⟨n, x, rfl⟩ := mem_iUnion.mp hy
    have hx : u n x ∈ Ioo 0 height := hu ▸ mem_iUnion.mpr ⟨n, mem_range_self x⟩
    exact ⟨div_pos hx.1 hh, (div_lt_one hh).mpr hx.2⟩
  · intro hy
    have hx : y * height ∈ Ioo 0 height :=
      ⟨mul_pos hy.1 hh, by nlinarith [hy.2]⟩
    obtain ⟨n, x, he⟩ := mem_iUnion.mp (hu.symm ▸ hx)
    exact mem_iUnion.mpr ⟨n, x, by dsimp only; rw [he]; exact mul_div_cancel_right₀ y (ne_of_gt hh)⟩

end MCWDClassification

