module
/-
The generator-sign argument adapts the algebraic part of
DifferentialGeometry/Topology/Homology/SphereGenerator.lean:38–54,
qinz1yang/differential-geometry at bafefb7ce5ce7e40417641d67e6e95727b7bba1f.
It uses Mathlib's integer-unit theorem and applies to any additive group.
Original source and Apache-2.0 provenance are recorded alongside the port.
-/
public import Mathlib.Algebra.Group.Int.Units
public import Mathlib.Topology.Connected.Basic

@[expose] public section
set_option autoImplicit false
open Set Function
namespace MCWDClassification

/-- Two integral generators of the same additive group differ by a sign. -/
theorem eq_or_eq_neg_of_bijective_zsmul
    {A : Type*} [AddCommGroup A] {c g : A}
    (hc : Bijective (fun k : ℤ => k • c))
    (hg : Bijective (fun k : ℤ => k • g)) : c = g ∨ c = -g := by
  obtain ⟨a,ha⟩ := hc.surjective g
  obtain ⟨b,hb⟩ := hg.surjective c
  change a • c = g at ha
  change b • g = c at hb
  have hmul : b * a = (1 : ℤ) := hc.injective (by
    rw [mul_zsmul,ha,hb,one_zsmul])
  rcases Int.eq_one_or_neg_one_of_mul_eq_one hmul with h | h
  · left
    rw [← hb,h,one_zsmul]
  · right
    rw [← hb,h,neg_one_zsmul]

/-- An integral generator cannot equal its negative. -/
theorem ne_neg_of_bijective_zsmul
    {A : Type*} [AddCommGroup A] {g : A}
    (hg : Bijective (fun k : ℤ => k • g)) : g ≠ -g := by
  intro h
  have heq : (1 : ℤ) = -1 := hg.injective (by
    simpa only [one_zsmul,neg_one_zsmul] using h)
  exact (by decide : (1 : ℤ) ≠ -1) heq

/-- Negating an integral generator retains the generator property. -/
theorem bijective_zsmul_neg_of_bijective_zsmul
    {A : Type*} [AddCommGroup A] {g : A}
    (hg : Bijective (fun k : ℤ => k • g)) :
    Bijective (fun k : ℤ => k • (-g)) := by
  constructor
  · intro a b h
    exact hg.injective (neg_injective (by simpa only [zsmul_neg] using h))
  · intro y
    obtain ⟨k,hk⟩ := hg.surjective (-y)
    change k • g = -y at hk
    exact ⟨k, by simp only [zsmul_neg,hk,neg_neg]⟩

/-- The comparison of two generator families has one sign on a
preconnected set once agreement and negative-agreement are open.
The openness is supplied separately by local homology realization. -/
theorem single_sign_of_open_generator_agreement
    {X : Type*} [TopologicalSpace X]
    (G : X → Type*) [∀ x, AddCommGroup (G x)]
    (μ ν : ∀ x, G x) (U : Set X) (hU : IsPreconnected U)
    (hμ : ∀ x ∈ U, Bijective (fun k : ℤ => k • μ x))
    (hν : ∀ x ∈ U, Bijective (fun k : ℤ => k • ν x))
    (hE : IsOpen {x | x ∈ U ∧ μ x = ν x})
    (hN : IsOpen {x | x ∈ U ∧ μ x = -ν x}) :
    (∀ x ∈ U, μ x = ν x) ∨ (∀ x ∈ U, μ x = -ν x) := by
  classical
  by_cases he : ∀ x ∈ U, μ x = ν x
  · exact Or.inl he
  right
  push Not at he
  obtain ⟨x,hx,hxne⟩ := he
  have hxN : μ x = -ν x :=
    (eq_or_eq_neg_of_bijective_zsmul (hμ x hx) (hν x hx)).resolve_left hxne
  intro y hy
  by_contra hyne
  have hyE : μ y = ν y :=
    (eq_or_eq_neg_of_bijective_zsmul (hμ y hy) (hν y hy)).resolve_right hyne
  have hcover : U ⊆ {x | x ∈ U ∧ μ x = ν x} ∪ {x | x ∈ U ∧ μ x = -ν x} := by
    intro z hz
    exact (eq_or_eq_neg_of_bijective_zsmul (hμ z hz) (hν z hz)).imp
      (fun h => ⟨hz,h⟩) (fun h => ⟨hz,h⟩)
  obtain ⟨z,hz,hzE,hzN⟩ := hU _ _ hE hN hcover
    ⟨y,hy,hy,hyE⟩ ⟨x,hx,hx,hxN⟩
  exact ne_neg_of_bijective_zsmul (hν z hz) (hzE.2.symm.trans hzN.2)

end MCWDClassification
#print axioms MCWDClassification.eq_or_eq_neg_of_bijective_zsmul
#print axioms MCWDClassification.ne_neg_of_bijective_zsmul
#print axioms MCWDClassification.bijective_zsmul_neg_of_bijective_zsmul
#print axioms MCWDClassification.single_sign_of_open_generator_agreement
