module
public import MCWDClassification.RealLiftExtension

@[expose] public section
open Set Function
open scoped Topology unitInterval
namespace MCWDClassification

/-- Choose lifts on successive finite intervals, agreeing on every earlier
interval. This provides the compatible data for a ray lift. -/
theorem exists_compatible_ray_lifts
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : X → Y)
    (hl : ∀ (β : C(I, Y)) (a : X), β 0 = f a →
      ∃ δ : C(I, X), f ∘ δ = β ∧ δ 0 = a)
    (γ : C(ℝ, Y)) (a : X) (ha : γ 0 = f a) :
    ∃ Γ : ℕ → C(ℝ, X), (∀ n, Γ n 0 = a) ∧
      (∀ (n : ℕ) t, t ∈ Icc (0 : ℝ) (n : ℝ) → f (Γ n t) = γ t) ∧
      ∀ (n : ℕ) t, t ≤ (n : ℝ) → Γ (n + 1) t = Γ n t := by
  classical
  let Stage (n : ℕ) := {Γ : C(ℝ, X) // Γ 0 = a ∧
    ∀ t ∈ Icc (0 : ℝ) n, f (Γ t) = γ t}
  have hstep (n : ℕ) (G : Stage n) :
      ∃ H : Stage (n + 1), ∀ t ≤ (n : ℝ), H.val t = G.val t := by
    obtain ⟨Δ, hΔold, hΔnew⟩ := extend_real_lift_one_unit f hl γ n G.val
      (G.property.2 n ⟨Nat.cast_nonneg n, le_rfl⟩).symm
    have hzero : Δ 0 = a := (hΔold 0 (Nat.cast_nonneg n)).trans G.property.1
    have hfull : ∀ t ∈ Icc (0 : ℝ) (n + 1 : ℕ), f (Δ t) = γ t := by
      intro t ht
      by_cases htn : t ≤ (n : ℝ)
      · rw [hΔold t htn]
        exact G.property.2 t ⟨ht.1, htn⟩
      · apply hΔnew t
        exact ⟨le_of_not_ge htn, by simpa only [Nat.cast_add, Nat.cast_one] using ht.2⟩
    exact ⟨⟨Δ, hzero, hfull⟩, hΔold⟩
  choose next hnext using hstep
  let initial : Stage 0 := ⟨⟨fun _ => a, continuous_const⟩, rfl, by
    intro t ht
    have ht0 : t = 0 := le_antisymm (by simpa using ht.2) ht.1
    subst t
    exact ha.symm⟩
  let L : (n : ℕ) → Stage n := fun n => Nat.rec initial (fun n G => next n G) n
  refine ⟨fun n => (L n).val, fun n => (L n).property.1,
    fun n => (L n).property.2, ?_⟩
  intro n t ht
  exact hnext n (L n) t ht

end MCWDClassification
