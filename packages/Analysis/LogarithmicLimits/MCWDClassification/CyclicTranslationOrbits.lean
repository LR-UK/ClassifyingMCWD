module
public import MCWDClassification.TranslationParameters
public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic

@[expose] public section
open Set Metric Function
noncomputable section
namespace MCWDClassification
open AreaDeficit.Surfaces

/-- Integer powers of a group element multiply its translation parameter. -/
theorem translationParameter_zpow (H : ClosedSubgroup DiscAut) (φ : ℂ → ℂ)
    (ht : ∀ γ ∈ H, ∃ t : ℝ, ∀ z : unitDisc,
      φ (γ.val z : ℂ) = φ (z : ℂ) + (t : ℂ)) (γ : H) (n : ℤ) :
    translationParameter φ (γ ^ n).val = n • translationParameter φ γ.val := by
  have h := congrArg Multiplicative.toAdd (map_zpow (translationParameterHom H φ ht) γ n)
  simpa [translationParameterHom, toAdd_zpow] using h

/-- A faithful translation coordinate assigns a nonzero parameter to a
nonidentity element. -/
theorem translationParameter_ne_zero (H : ClosedSubgroup DiscAut) (φ : ℂ → ℂ)
    (hinj : Set.InjOn φ (ball (0 : ℂ) 1))
    (ht : ∀ γ ∈ H, ∃ t : ℝ, ∀ z : unitDisc,
      φ (γ.val z : ℂ) = φ (z : ℂ) + (t : ℂ)) (γ : H) (hγ : γ ≠ 1) :
    translationParameter φ γ.val ≠ 0 := by
  intro hz
  apply hγ
  apply translationParameterHom_injective H φ hinj ht
  apply Multiplicative.toAdd.injective
  change translationParameter φ γ.val = translationParameter φ 1
  rw [hz]
  simp [translationParameter]

/-- For a cyclic translation group, orbit equivalence is precisely equality
of coordinates modulo integer multiples of the generator's real parameter.
This is the concrete quotient relation used after line 796. -/
theorem cyclic_translation_orbit_iff (H : ClosedSubgroup DiscAut) (φ : ℂ → ℂ)
    (hinj : Set.InjOn φ (ball (0 : ℂ) 1))
    (ht : ∀ γ ∈ H, ∃ t : ℝ, ∀ z : unitDisc,
      φ (γ.val z : ℂ) = φ (z : ℂ) + (t : ℂ))
    (γ : H) (hgen : ∀ δ : H, ∃ n : ℤ, δ = γ ^ n) (a b : unitDisc) :
    (∃ δ : H, δ.val.val a = b) ↔
      ∃ n : ℤ, φ (b : ℂ) = φ (a : ℂ) + ((n • translationParameter φ γ.val : ℝ) : ℂ) := by
  constructor
  · rintro ⟨δ, hδ⟩
    obtain ⟨n, rfl⟩ := hgen δ
    refine ⟨n, ?_⟩
    have hs := translationParameter_spec φ (γ ^ n).val (ht _ (γ ^ n).property) a
    rw [hδ, translationParameter_zpow H φ ht γ n] at hs
    exact hs
  · rintro ⟨n, hn⟩
    refine ⟨γ ^ n, Subtype.ext ?_⟩
    apply hinj ((γ ^ n).val.val a).property b.property
    rw [translationParameter_spec φ (γ ^ n).val (ht _ (γ ^ n).property) a,
      translationParameter_zpow H φ ht γ n, hn]

/-- Nontrivial cyclicity supplies a nonzero translation period and identifies
all orbits by integer multiples of that period. -/
theorem exists_nonzero_translation_period (H : ClosedSubgroup DiscAut)
    [IsCyclic H] [Nontrivial H] (φ : ℂ → ℂ)
    (hinj : Set.InjOn φ (ball (0 : ℂ) 1))
    (ht : ∀ γ ∈ H, ∃ t : ℝ, ∀ z : unitDisc,
      φ (γ.val z : ℂ) = φ (z : ℂ) + (t : ℂ)) :
    ∃ t : ℝ, t ≠ 0 ∧ ∀ a b : unitDisc,
      ((∃ δ : H, δ.val.val a = b) ↔
        ∃ n : ℤ, φ (b : ℂ) = φ (a : ℂ) + ((n • t : ℝ) : ℂ)) := by
  obtain ⟨γ, hγ⟩ := IsCyclic.exists_generator (α := H)
  have hgen : ∀ δ : H, ∃ n : ℤ, δ = γ ^ n := by
    intro δ
    obtain ⟨n, hn⟩ := hγ δ
    exact ⟨n, hn.symm⟩
  have hne : γ ≠ 1 := by
    intro he
    obtain ⟨δ, hδ⟩ := exists_ne (1 : H)
    obtain ⟨n, hn⟩ := hgen δ
    exact hδ (by simpa only [he, one_zpow] using hn)
  exact ⟨translationParameter φ γ.val, translationParameter_ne_zero H φ hinj ht γ hne,
    cyclic_translation_orbit_iff H φ hinj ht γ hgen⟩

end MCWDClassification
