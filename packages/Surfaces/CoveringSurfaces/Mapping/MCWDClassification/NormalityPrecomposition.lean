module
public import ComplexDynamics.Normality
public import Mathlib.Topology.ContinuousOn

@[expose] public section
open Set Function Filter
open scoped Topology
noncomputable section
namespace MCWDClassification

/-- Local normality pulls back through a continuous map of its domains.
This uses the existing locally uniform precomposition theorem directly. -/
theorem normalSequenceOn_precomp
    {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [UniformSpace Z]
    (p : X → Y) {U : Set X} {V : Set Y} (hp : ContinuousOn p U)
    (hm : MapsTo p U V) (F : ℕ → Y → Z)
    (h : ComplexDynamics.IsNormalSequenceOn F V) :
    ComplexDynamics.IsNormalSequenceOn (fun n x => F n (p x)) U := by
  let q : U → V := fun x => ⟨p x, hm x.property⟩
  have hq : Continuous q :=
    (continuousOn_iff_continuous_domRestrict.mp hp).subtype_mk _
  intro φ hφ
  obtain ⟨ψ, hψ, g, hg⟩ := h φ hφ
  exact ⟨ψ, hψ, g ∘ q, hg.comp q hq⟩

/-- Adding a finite initial map does not change normality of a sequence.
The explicitly shifted subsequence avoids making any continuity claim
about the initial term. -/
theorem normalSequenceOn_of_succ
    {X Y : Type*} [TopologicalSpace X] [UniformSpace Y]
    (F : ℕ → X → Y) (U : Set X)
    (h : ComplexDynamics.IsNormalSequenceOn (fun n => F (n + 1)) U) :
    ComplexDynamics.IsNormalSequenceOn F U := by
  intro φ hφ
  let φ' : ℕ → ℕ := fun n => φ (n + 1) - 1
  have hφ' : StrictMono φ' := by
    intro a b hab
    have hlt : φ (a + 1) < φ (b + 1) := hφ (Nat.add_lt_add_right hab 1)
    have hpos : a + 1 ≤ φ (a + 1) := hφ.id_le (a + 1)
    change φ (a + 1) - 1 < φ (b + 1) - 1
    omega
  obtain ⟨ψ, hψ, g, hg⟩ := h φ' hφ'
  refine ⟨fun n => ψ n + 1, fun a b hab => Nat.add_lt_add_right (hψ hab) 1, g, ?_⟩
  have he (n : ℕ) : φ (ψ n + 1) - 1 + 1 = φ (ψ n + 1) := by
    have hh : ψ n + 1 ≤ φ (ψ n + 1) := hφ.id_le (ψ n + 1)
    omega
  simpa only [φ', he] using hg

end MCWDClassification
