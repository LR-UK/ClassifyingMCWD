module
public import MCWDClassification.IntervalCurveLifting
public import Mathlib.Topology.Order.ProjIcc

@[expose] public section
open Set Function
open scoped Topology unitInterval Manifold
namespace MCWDClassification

/-- Transfer unit-interval lifting to a translated real interval, extending
constantly outside that interval. -/
theorem exists_real_unit_segment_lift
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : X → Y)
    (hl : ∀ (β : C(I, Y)) (a : X), β 0 = f a →
      ∃ δ : C(I, X), f ∘ δ = β ∧ δ 0 = a)
    (γ : C(ℝ, Y)) (b : ℝ) (a : X) (ha : γ b = f a) :
    ∃ δ : C(ℝ, X), δ b = a ∧ ∀ t ∈ Icc b (b + 1), f (δ t) = γ t := by
  let β : C(I, Y) := ⟨fun s => γ (b + s), γ.continuous.comp (by fun_prop)⟩
  obtain ⟨η, hη, hη0⟩ := hl β a (by simpa [β] using ha)
  let r : ℝ → I := fun t => projIcc 0 1 zero_le_one (t - b)
  have hr : Continuous r := continuous_projIcc.comp (by fun_prop)
  have hrb : r b = 0 := by
    apply Subtype.ext
    simp [r]
  refine ⟨⟨η ∘ r, η.continuous.comp hr⟩, ?_, ?_⟩
  · change η (r b) = a
    rw [hrb, hη0]
  · intro t ht
    have htr : t - b ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hrt : (r t : ℝ) = t - b := by
      simp only [r, projIcc_of_mem zero_le_one htr]
    change f (η (r t)) = γ t
    rw [show f (η (r t)) = β (r t) from congrFun hη (r t)]
    change γ (b + (r t : ℝ)) = γ t
    rw [hrt]
    congr 1
    ring

/-- Append one unit segment while preserving the entire previously defined
left-hand part of a continuous lift. -/
theorem extend_real_lift_one_unit
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : X → Y)
    (hl : ∀ (β : C(I, Y)) (a : X), β 0 = f a →
      ∃ δ : C(I, X), f ∘ δ = β ∧ δ 0 = a)
    (γ : C(ℝ, Y)) (b : ℝ) (Γ : C(ℝ, X)) (hb : γ b = f (Γ b)) :
    ∃ Δ : C(ℝ, X), (∀ t ≤ b, Δ t = Γ t) ∧
      ∀ t ∈ Icc b (b + 1), f (Δ t) = γ t := by
  classical
  obtain ⟨δ, hδ0, hδ⟩ := exists_real_unit_segment_lift f hl γ b (Γ b) hb
  let Δ : C(ℝ, X) := ⟨fun t => if t ≤ b then Γ t else δ t,
    Γ.continuous.if_le δ.continuous continuous_id continuous_const (by
      intro t ht
      change t = b at ht
      subst t
      exact hδ0.symm)⟩
  refine ⟨Δ, ?_, ?_⟩
  · intro t ht
    exact ite_eq_left ht
  · intro t ht
    change f (if t ≤ b then Γ t else δ t) = γ t
    split_ifs with h
    · have htb : t = b := le_antisymm h ht.1
      subst t
      exact hb.symm
    · exact hδ t ht

end MCWDClassification
