module
public import MCWDClassification.ProperLeafCoveringFibres
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.GroupTheory.OrderOfElement

@[expose] public section
open Set Function
noncomputable section
namespace MCWDClassification
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A loop acts as a permutation on a finite covering fibre. Some positive
number of repetitions returns every lifted starting point to itself. -/
theorem finite_covering_loop_return
    (p : X → Y) (hc : IsCoveringMap p) (y : Y)
    (hf : (p ⁻¹' {y}).Finite) (γ : FundamentalGroup Y y) :
    ∃ n : ℕ, 0 < n ∧ ∀ a : p ⁻¹' {y}, hc.monodromy (γ ^ n) a = a := by
  let : Finite (p ⁻¹' {y}) := hf.to_subtype
  obtain ⟨n, hn, hp⟩ := (isOfFinOrder_of_finite (hc.monodromyPerm y γ)).exists_pow_eq_one
  have heq : hc.monodromyPerm y (γ ^ n) = 1 := by rw [map_pow, hp]
  refine ⟨n, hn, ?_⟩
  intro a
  change hc.monodromyPerm y (γ ^ n) a = a
  rw [heq]
  rfl

/--Source: source/MCWD.pdf.                    
                                                                           
                                                                       -/
theorem proper_covering_loop_return
    (p : X → Y) (hc : IsCoveringMap p) (hp : IsProperMap p)
    (y : Y) (γ : FundamentalGroup Y y) :
    ∃ n : ℕ, 0 < n ∧ ∀ a : p ⁻¹' {y}, hc.monodromy (γ ^ n) a = a :=
  finite_covering_loop_return p hc y
    (finite_fibres_of_proper_localHomeomorph p hp hc.isLocalHomeomorph y) γ

end MCWDClassification
